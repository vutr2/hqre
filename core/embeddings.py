"""Local embedding backends for the research knowledge base (no paid APIs).

* ``fastembed:<model>`` — ONNX transformer run locally (default:
  sentence-transformers/paraphrase-multilingual-MiniLM-L12-v2, 384-d). Chosen because the
  dossiers are Vietnamese while queries are often English: on the real dossiers it scored
  hit@3 = 11/12 (MRR 0.74) on cross-lingual queries vs 7/12 for hashing and 4/12 for
  model2vec potion-multilingual.
* ``hashing`` — deterministic character n-gram feature hashing with NumPy; needs no model
  download. Used as an explicit fallback and in tests.

Only the model weights are downloaded (once, into ``cache_dir``); text never leaves the machine.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

import numpy as np


class EmbeddingError(RuntimeError):
    pass


class HashingEmbedder:
    """Character 3/4/5-gram feature hashing, log-scaled, L2-normalised."""

    def __init__(self, dim: int = 2048):
        self.dim = dim
        self.name = f"hashing-ngram-v1-{dim}"

    def embed(self, texts: list[str]) -> np.ndarray:
        out = np.zeros((len(texts), self.dim), dtype=np.float32)
        for i, t in enumerate(texts):
            t = " " + re.sub(r"\s+", " ", t.lower()) + " "
            for n in (3, 4, 5):
                for j in range(len(t) - n + 1):
                    h = int.from_bytes(hashlib.blake2b(t[j:j + n].encode("utf-8"), digest_size=4).digest(), "little")
                    out[i, h % self.dim] += 1.0
            out[i] = np.log1p(out[i])
        return _normalise(out)


class FastEmbedEmbedder:
    def __init__(self, model: str, cache_dir: str | Path | None = None, batch_size: int = 32):
        try:
            from fastembed import TextEmbedding
        except ImportError as exc:                     # pragma: no cover - environment dependent
            raise EmbeddingError("fastembed is not installed (pip install fastembed)") from exc
        try:
            self._model = TextEmbedding(model, cache_dir=str(cache_dir) if cache_dir else None)
        except Exception as exc:                       # download / ONNX problems
            raise EmbeddingError(f"cannot load embedding model {model}: {exc}") from exc
        self.model = model
        self.batch_size = batch_size
        self.name = f"fastembed:{model}"
        self.dim = int(self.embed(["dimension probe"]).shape[1])

    def embed(self, texts: list[str]) -> np.ndarray:
        if not texts:
            return np.zeros((0, getattr(self, "dim", 0)), dtype=np.float32)
        vecs = np.array(list(self._model.embed(texts, batch_size=self.batch_size)), dtype=np.float32)
        return _normalise(vecs)


class SentenceTransformerEmbedder:
    """Local PyTorch model through sentence-transformers (default: BAAI/bge-m3, 1024-d,
    up to 8192 input tokens). Runs on Apple-GPU (MPS) in fp16 when available. With
    `local_files_only` the weights come from the Hugging Face cache and nothing is downloaded."""

    def __init__(self, model: str, local_files_only: bool = True, max_seq_length: int = 1024,
                 batch_size: int = 16, device: str = "auto"):
        import os
        if local_files_only:
            os.environ.setdefault("HF_HUB_OFFLINE", "1")
        os.environ.setdefault("HF_HUB_DISABLE_PROGRESS_BARS", "1")
        os.environ.setdefault("TRANSFORMERS_VERBOSITY", "error")
        os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
        try:
            import torch
            from sentence_transformers import SentenceTransformer
        except ImportError as exc:                     # pragma: no cover - environment dependent
            raise EmbeddingError("sentence-transformers / torch not installed") from exc
        dev = ("mps" if torch.backends.mps.is_available() else "cpu") if device == "auto" else device
        kwargs = {"torch_dtype": torch.float16} if dev == "mps" else {}
        try:
            self._model = SentenceTransformer(model, device=dev, local_files_only=local_files_only,
                                              model_kwargs=kwargs)
        except Exception as exc:
            raise EmbeddingError(f"cannot load {model} (local_files_only={local_files_only}): {exc}") from exc
        self._model.max_seq_length = max_seq_length
        self.batch_size = batch_size
        self.device = dev
        self.revision = _hf_revision(model)
        self.name = f"sentence-transformers:{model}@{self.revision[:12] if self.revision else 'unknown'}"
        try:
            from transformers.utils import logging as hf_logging
            hf_logging.set_verbosity_error()
            hf_logging.disable_progress_bar()
        except Exception:
            pass
        getdim = getattr(self._model, "get_embedding_dimension", None) or \
            getattr(self._model, "get_sentence_embedding_dimension")
        self.dim = int(getdim() or self.embed(["probe"]).shape[1])

    def embed(self, texts: list[str]) -> np.ndarray:
        if not texts:
            return np.zeros((0, self.dim), dtype=np.float32)
        vecs = self._model.encode(texts, batch_size=self.batch_size, normalize_embeddings=True,
                                  show_progress_bar=False, convert_to_numpy=True)
        return np.asarray(vecs, dtype=np.float32)


def _hf_revision(model: str) -> str | None:
    """Snapshot commit of a cached Hugging Face model (bound into the embedding model name)."""
    try:
        from huggingface_hub.constants import HF_HUB_CACHE
        ref = Path(HF_HUB_CACHE) / f"models--{model.replace('/', '--')}" / "refs" / "main"
        return ref.read_text().strip() if ref.is_file() else None
    except Exception:
        return None


def configured_name(cfg: dict) -> str:
    """Name the configured embedder WILL have, without loading the model (used to check the
    embedding cache cheaply; if a fallback is used the real name differs and is re-checked)."""
    backend = cfg.get("backend", "sentence_transformers")
    if backend == "hashing":
        return f"hashing-ngram-v1-{cfg.get('hashing_dim', 2048)}"
    if backend == "fastembed":
        return f"fastembed:{cfg.get('fastembed_model', cfg.get('model'))}"
    model = cfg.get("model", "BAAI/bge-m3")
    rev = _hf_revision(model)
    return f"sentence-transformers:{model}@{rev[:12] if rev else 'unknown'}"


def _normalise(m: np.ndarray) -> np.ndarray:
    return m / (np.linalg.norm(m, axis=1, keepdims=True) + 1e-12)


def make_embedder(cfg: dict, root: Path) -> tuple[object, str | None]:
    """Build the configured embedder. Returns (embedder, warning). Fallbacks (MiniLM via
    fastembed, then hashing) are used only if `allow_fallback` is true, and are reported."""
    backend = cfg.get("backend", "sentence_transformers")
    if backend == "hashing":
        return HashingEmbedder(cfg.get("hashing_dim", 2048)), None
    errors = []
    if backend == "sentence_transformers":
        try:
            return SentenceTransformerEmbedder(cfg.get("model", "BAAI/bge-m3"),
                                               local_files_only=cfg.get("local_files_only", True),
                                               max_seq_length=cfg.get("max_seq_length", 1024),
                                               batch_size=cfg.get("batch_size", 16)), None
        except EmbeddingError as exc:
            if not cfg.get("allow_fallback", True):
                raise
            errors.append(str(exc))
    if backend in ("fastembed", "sentence_transformers"):
        cache = cfg.get("cache_dir", "state/models")
        cache_path = Path(cache) if Path(cache).is_absolute() else root / cache
        try:
            model = cfg.get("fastembed_model", "sentence-transformers/paraphrase-multilingual-MiniLM-L12-v2")
            emb = FastEmbedEmbedder(model, cache_path)
            return emb, (f"embedding fallback to {emb.name}: {errors[0]}" if errors else None)
        except EmbeddingError as exc:
            if not cfg.get("allow_fallback", True):
                raise
            errors.append(str(exc))
        return HashingEmbedder(cfg.get("hashing_dim", 2048)), "embedding fallback to hashing: " + " | ".join(errors)
    raise EmbeddingError(f"unknown embedding backend {backend!r}")
