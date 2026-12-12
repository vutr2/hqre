"""Structured JSON protocol exchanged between the researcher (Codex),
the reviewer (Claude) and the Lean verifier.

All agent outputs are validated against the schemas below before they are
stored or forwarded. The schemas are written in the strict subset accepted by
both `codex exec --output-schema` and `claude -p --json-schema` (every property
required, `additionalProperties: false`, nullable fields use a type union).
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from typing import Any

PROTOCOL_VERSION = "hqre/1"

VERDICTS = ("VALID", "GAP", "FALSE", "CIRCULAR")

LEMMA_STATUSES = (
    "CONJECTURE",
    "UNDER_REVIEW",
    "GAP_FOUND",
    "REJECTED",
    "INFORMALLY_PROVED",
    "FORMALIZATION_PENDING",
    "FORMALLY_VERIFIED",
)

ASSUMPTION_KINDS = (
    "established_identity",
    "classical_theorem",
    "target_equivalent_criterion",
    "conditional_hypothesis",
    "unproved_conjecture",
)

CLASSIFICATIONS = (
    "supporting_lemma",
    "established_identity",
    "classical_theorem",
    "new_lemma",
    "conditional_result",
    "reformulation_of_target",
    "obstruction_report",
)


def _nullable(t: str) -> dict:
    return {"type": [t, "null"]}


PROPOSAL_SCHEMA: dict = {
    "type": "object",
    "additionalProperties": False,
    "required": [
        "obligation_id", "lemma_id", "title", "statement", "assumptions", "proof",
        "classification", "depends_on", "numerical_evidence", "lean",
        "response_to_objections", "obstruction", "confidence", "context_requests",
    ],
    "properties": {
        "obligation_id": {"type": "string"},
        "lemma_id": _nullable("string"),
        "title": {"type": "string"},
        "statement": {"type": "string"},
        "assumptions": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["text", "kind"],
                "properties": {
                    "text": {"type": "string"},
                    "kind": {"type": "string", "enum": list(ASSUMPTION_KINDS)},
                },
            },
        },
        "proof": {"type": "string"},
        "classification": {"type": "string", "enum": list(CLASSIFICATIONS)},
        "depends_on": {"type": "array", "items": {"type": "string"}},
        "numerical_evidence": {"type": "string"},
        "lean": {
            "type": "object",
            "additionalProperties": False,
            "required": ["code", "theorem_names"],
            "properties": {
                "code": _nullable("string"),
                "theorem_names": {"type": "array", "items": {"type": "string"}},
            },
        },
        "response_to_objections": {"type": "string"},
        "obstruction": _nullable("string"),
        "confidence": {"type": "string", "enum": ["low", "medium", "high"]},
        "context_requests": {"type": "array", "items": {"type": "string"}},
    },
}

REVIEW_SCHEMA: dict = {
    "type": "object",
    "additionalProperties": False,
    "required": [
        "verdict", "summary", "objections", "counterexamples", "hidden_assumptions",
        "convergence_audit", "circularity_analysis", "reformulates_target",
        "suggested_repairs", "alternative_argument", "lean_audit", "context_requests",
    ],
    "properties": {
        "verdict": {"type": "string", "enum": list(VERDICTS)},
        "summary": {"type": "string"},
        "objections": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["location", "issue", "severity"],
                "properties": {
                    "location": {"type": "string"},
                    "issue": {"type": "string"},
                    "severity": {"type": "string", "enum": ["fatal", "major", "minor"]},
                },
            },
        },
        "counterexamples": {"type": "array", "items": {"type": "string"}},
        "hidden_assumptions": {"type": "array", "items": {"type": "string"}},
        "convergence_audit": {"type": "string"},
        "circularity_analysis": {"type": "string"},
        "reformulates_target": {"type": "boolean"},
        "suggested_repairs": {"type": "array", "items": {"type": "string"}},
        "alternative_argument": _nullable("string"),
        "lean_audit": _nullable("string"),
        "context_requests": {"type": "array", "items": {"type": "string"}},
    },
}


class ProtocolError(ValueError):
    """Raised when an agent response is not a valid protocol message."""


_TYPE_MAP = {
    "object": dict,
    "array": list,
    "string": str,
    "boolean": bool,
    "null": type(None),
    "integer": int,
    "number": (int, float),
}


def _check_type(value: Any, t: str) -> bool:
    if t in ("integer", "number") and isinstance(value, bool):
        return False
    return isinstance(value, _TYPE_MAP[t])


def validate(value: Any, schema: dict, path: str = "$") -> None:
    """Validate `value` against the strict JSON-schema subset used here."""
    types = schema.get("type")
    if types is not None:
        tlist = types if isinstance(types, list) else [types]
        if not any(_check_type(value, t) for t in tlist):
            raise ProtocolError(f"{path}: expected {tlist}, got {type(value).__name__}")
    if "enum" in schema and value not in schema["enum"]:
        raise ProtocolError(f"{path}: {value!r} not in {schema['enum']}")
    if isinstance(value, str):
        if "maxLength" in schema and len(value) > schema["maxLength"]:
            raise ProtocolError(f"{path}: string longer than {schema['maxLength']}")
        if "pattern" in schema and not re.search(schema["pattern"], value):
            raise ProtocolError(f"{path}: {value[:80]!r} does not match {schema['pattern']}")
    if isinstance(value, (int, float)) and not isinstance(value, bool) and "minimum" in schema \
            and value < schema["minimum"]:
        raise ProtocolError(f"{path}: {value} < {schema['minimum']}")
    if isinstance(value, list) and "maxItems" in schema and len(value) > schema["maxItems"]:
        raise ProtocolError(f"{path}: more than {schema['maxItems']} items")
    if isinstance(value, dict):
        props = schema.get("properties", {})
        for key in schema.get("required", []):
            if key not in value:
                raise ProtocolError(f"{path}: missing required field {key!r}")
        if schema.get("additionalProperties") is False:
            extra = set(value) - set(props)
            if extra:
                raise ProtocolError(f"{path}: unexpected fields {sorted(extra)}")
        for key, sub in props.items():
            if key in value:
                validate(value[key], sub, f"{path}.{key}")
    if isinstance(value, list) and "items" in schema:
        for i, item in enumerate(value):
            validate(item, schema["items"], f"{path}[{i}]")


_FENCE = re.compile(r"```(?:json)?\s*(\{.*\})\s*```", re.DOTALL)


def extract_json_object(text: str) -> dict:
    """Parse a JSON object from agent text (raw JSON or a single fenced block)."""
    if not isinstance(text, str) or not text.strip():
        raise ProtocolError("empty agent response")
    s = text.strip()
    try:
        obj = json.loads(s)
    except json.JSONDecodeError:
        m = _FENCE.search(s)
        if not m:
            start, end = s.find("{"), s.rfind("}")
            if start < 0 or end <= start:
                raise ProtocolError("agent response contains no JSON object")
            candidate = s[start:end + 1]
        else:
            candidate = m.group(1)
        try:
            obj = json.loads(candidate)
        except json.JSONDecodeError as exc:
            raise ProtocolError(f"malformed JSON from agent: {exc}") from exc
    if not isinstance(obj, dict):
        raise ProtocolError("agent response is not a JSON object")
    return obj


def parse_proposal(text_or_obj: str | dict) -> dict:
    obj = text_or_obj if isinstance(text_or_obj, dict) else extract_json_object(text_or_obj)
    validate(obj, PROPOSAL_SCHEMA)
    return obj


def parse_review(text_or_obj: str | dict) -> dict:
    obj = text_or_obj if isinstance(text_or_obj, dict) else extract_json_object(text_or_obj)
    validate(obj, REVIEW_SCHEMA)
    return obj


@dataclass
class Envelope:
    """Message envelope stored in SQLite and forwarded between agents."""
    type: str          # proposal | review | revision | verification | obstruction
    sender: str        # researcher | reviewer | verifier | orchestrator
    session_id: str
    round: int
    payload: dict

    def to_json(self) -> str:
        return json.dumps({
            "protocol": PROTOCOL_VERSION, "type": self.type, "sender": self.sender,
            "session_id": self.session_id, "round": self.round, "payload": self.payload,
        }, ensure_ascii=False)


def write_schema_files(directory) -> dict:
    """Write the schemas to disk for the CLIs; returns {name: path}."""
    from pathlib import Path
    d = Path(directory)
    d.mkdir(parents=True, exist_ok=True)
    out = {}
    for name, schema in (("proposal", PROPOSAL_SCHEMA), ("review", REVIEW_SCHEMA)):
        p = d / f"{name}.schema.json"
        p.write_text(json.dumps(schema, indent=2))
        out[name] = p
    return out
