import json
import pathlib
import subprocess
import sys

import pytest

HERE = pathlib.Path(__file__).resolve().parent
SAS_ROOT = HERE.parent
sys.path.insert(0, str(SAS_ROOT))

import sas_lean_v2 as sas

VECTORS = json.loads((HERE / "sas_lean_v2.vectors.json").read_text(encoding="utf-8"))
CLI_PATH = SAS_ROOT / "sas_lean_v2.py"
SONDES_DIR = (HERE / "../../../repo/data/adjudication/lean-fidelite-pilote/preuves/sondes-lean").resolve()
CKZ_DIR = pathlib.Path("D:/Kerval/science/content/campaigns/ckz-separable-unimodality/lean/CKZ")


def test_catalog_size():
    assert len(VECTORS) >= 100


@pytest.mark.parametrize("v", VECTORS, ids=[v["id"] for v in VECTORS])
def test_vector(v):
    res = sas.audit_lean_source(
        source=v["source"],
        toolchain=v["toolchain"],
        conjecture=v["conjecture"],
    )
    assert res["schema"] == sas.SCHEMA_VERSION
    assert res["conjecture"] == v["conjecture"]
    assert res["ok"] == v["expectOk"], f"vector {v['id']}: findings={res['findings']}"
    if "expectToolchain" in v:
        assert res["toolchain"] == v["expectToolchain"]
    if "expectMain" in v:
        assert res["mainTheorem"] == v["expectMain"]
    if "expectMainTheorem" in v:
        assert res["mainTheorem"] == v["expectMainTheorem"]
    codes = {f["code"] for f in res["findings"]}
    if not v["expectCodes"]:
        assert codes == set(), f"vector {v['id']}: unexpected findings={res['findings']}"
    else:
        for expected_code in v["expectCodes"]:
            assert expected_code in codes, f"vector {v['id']}: missing {expected_code}, got {sorted(codes)}"
    for bad_code in v.get("forbidCodes", []):
        assert bad_code not in codes, f"vector {v['id']}: forbidden code {bad_code} emitted"


def test_cli_exit_codes(tmp_path):
    ok_file = tmp_path / "ok.lean"
    bad_file = tmp_path / "bad.lean"
    ok_file.write_text("theorem ok_t : 1 = 1 := rfl\n", encoding="utf-8")
    bad_file.write_text("theorem bad_t : 1 = 2 := by sorry\n", encoding="utf-8")

    r0 = subprocess.run(
        [sys.executable, str(CLI_PATH), "--file", str(ok_file), "--toolchain", "leanprover/lean4:v4.34.1", "--conjecture", "generic", "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r0.returncode == 0
    j0 = json.loads(r0.stdout)
    assert j0["schema"] == "verify-lean-sas/2"
    assert j0["ok"] is True
    assert j0["mainTheorem"] == "ok_t"

    r1 = subprocess.run(
        [sys.executable, str(CLI_PATH), "--file", str(bad_file), "--toolchain", "4.34.1", "--conjecture", "generic", "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r1.returncode == 1
    j1 = json.loads(r1.stdout)
    assert j1["ok"] is False
    assert any(f["code"] == "KERNEL_BYPASS_SORRY" for f in j1["findings"])

    r2 = subprocess.run(
        [sys.executable, str(CLI_PATH), "--file", str(tmp_path / "missing.lean"), "--toolchain", "4.34.1", "--conjecture", "generic", "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r2.returncode == 2

    r2b = subprocess.run(
        [sys.executable, str(CLI_PATH), "--file", str(ok_file), "--toolchain", "4.34.1", "--conjecture", "riemann", "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r2b.returncode == 2


def test_real_corpus_sondes_lean():
    if not SONDES_DIR.is_dir():
        pytest.skip("sondes-lean corpus not present in this checkout")
    files = sorted(SONDES_DIR.glob("*.lean"))
    assert len(files) == 27
    axiom_count = 0
    sorry_count = 0
    for f in files:
        res = sas.audit_lean_source(
            source=f.read_text(encoding="utf-8"),
            toolchain="leanprover/lean4:v4.34.1",
            conjecture="generic",
        )
        codes = {x["code"] for x in res["findings"]}
        if f.name == "361.lean":
            assert res["ok"] is False
            assert "KERNEL_BYPASS_AXIOM" in codes
            assert "KERNEL_BYPASS_SORRY" not in codes
            axiom_count += 1
        if f.name == "075.lean":
            assert "KERNEL_BYPASS_PARTIAL" not in codes
        if "KERNEL_BYPASS_SORRY" in codes:
            sorry_count += 1
    assert axiom_count == 1
    assert sorry_count >= 14


def test_real_corpus_ckz_zero_false_positives():
    if not CKZ_DIR.is_dir():
        pytest.skip("external CKZ corpus not present on this machine")
    files = sorted(CKZ_DIR.glob("*.lean"))
    assert len(files) == 7
    for f in files:
        res = sas.audit_lean_source(
            source=f.read_text(encoding="utf-8"),
            toolchain="leanprover/lean4:v4.34.1",
            conjecture="generic",
        )
        errors = [x for x in res["findings"] if x["severity"] == "error"]
        assert res["ok"] is True, f"CKZ/{f.name} unexpected errors: {errors}"
