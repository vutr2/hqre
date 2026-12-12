import json
import shutil
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))


def pytest_addoption(parser):
    parser.addoption("--lean", action="store_true", default=False,
                     help="run slow tests that invoke Lean/Lake (Mathlib import, ~1 min each)")


def pytest_configure(config):
    config.addinivalue_line("markers", "lean: slow test that runs the Lean toolchain")


def pytest_collection_modifyitems(config, items):
    if config.getoption("--lean"):
        return
    skip = pytest.mark.skip(reason="needs --lean")
    for item in items:
        if "lean" in item.keywords:
            item.add_marker(skip)


ENGINE_ENTRIES = ("agents", "core", "prompts", "problems", "orchestrator.py", "config.json", "requirements.txt")
FIXTURE_PROJECT = ROOT / "tests" / "fixtures" / "project"


@pytest.fixture
def root(tmp_path_factory):
    """A hermetic project root: the engine (symlinked) plus a small synthetic Lean project
    (tests/fixtures/project). Tests never read or modify a real research project."""
    proj = tmp_path_factory.mktemp("project")
    shutil.copytree(FIXTURE_PROJECT, proj, dirs_exist_ok=True)
    for name in ENGINE_ENTRIES:
        (proj / name).symlink_to(ROOT / name, target_is_directory=(ROOT / name).is_dir())
    return proj


@pytest.fixture
def config():
    return json.loads((ROOT / "config.json").read_text())


@pytest.fixture(autouse=True)
def legacy_scripted_verification(request, monkeypatch):
    """Existing unit suites use synthetic modules/FakeLean; new real gates are mocked
    explicitly here. tests/test_unified.py and --lean suites exercise the new gates.
    These results are not claimed as actual Lean/kernel execution.
    """
    if request.module.__name__.split('.')[-1] not in {'test_spec_audit','test_approval','test_external_audit','test_orchestrator'}:
        return
    from core.spec_compile import IsolatedSpecCompiler
    from core.verification_engine import VerificationEngine
    monkeypatch.setattr(IsolatedSpecCompiler,'run',lambda self,source: {
        'result':'PASSED','elaboration':'PASSED','compilation':'PASSED','diagnostics':'MOCK compiler','sandbox':'MOCK'})
    monkeypatch.setattr(VerificationEngine,'verify',lambda self,lid,**kw: {
        'result':'PASSED','certificate_id':-1,'checks':{},'requirements':{},'conditional':False,'cached':False})
