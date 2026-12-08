import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { SCHEMA_VERSION, auditLeanSource } from "../sas_lean_v2.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const SAS_ROOT = path.resolve(HERE, "..");
const CLI_PATH = path.join(SAS_ROOT, "sas_lean_v2.mjs");
const VECTORS = JSON.parse(fs.readFileSync(path.join(HERE, "sas_lean_v2.vectors.json"), "utf8"));

const SONDES_DIR = path.resolve(
  HERE,
  "../../../repo/data/adjudication/lean-fidelite-pilote/preuves/sondes-lean",
);
const CKZ_DIR = "D:/Kerval/science/content/campaigns/ckz-separable-unimodality/lean/CKZ";

test("sas_lean_v2 catalog has >= 100 regression vectors", () => {
  assert.ok(VECTORS.length >= 100, `expected >= 100 vectors, got ${VECTORS.length}`);
});

for (const v of VECTORS) {
  test(`sas_lean_v2 vector:${v.id}`, () => {
    const res = auditLeanSource({
      source: v.source,
      toolchain: v.toolchain,
      conjecture: v.conjecture,
    });
    assert.equal(res.schema, SCHEMA_VERSION);
    assert.equal(res.conjecture, v.conjecture);
    assert.equal(res.ok, v.expectOk, `vector ${v.id}: got findings ${JSON.stringify(res.findings)}`);
    if ("expectToolchain" in v) {
      assert.equal(res.toolchain, v.expectToolchain);
    }
    if ("expectMain" in v) {
      assert.equal(res.mainTheorem, v.expectMain);
    }
    if ("expectMainTheorem" in v) {
      assert.equal(res.mainTheorem, v.expectMainTheorem);
    }
    const codes = new Set(res.findings.map((f) => f.code));
    if (v.expectCodes.length === 0) {
      assert.deepEqual([...codes], [], `vector ${v.id}: unexpected findings ${JSON.stringify(res.findings)}`);
    } else {
      for (const expectedCode of v.expectCodes) {
        assert.ok(
          codes.has(expectedCode),
          `vector ${v.id}: missing code ${expectedCode}; got ${JSON.stringify([...codes])}`,
        );
      }
    }
    if (Array.isArray(v.forbidCodes)) {
      for (const badCode of v.forbidCodes) {
        assert.ok(!codes.has(badCode), `vector ${v.id}: forbidden code ${badCode} emitted`);
      }
    }
  });
}

test("sas_lean_v2 CLI contract exit codes 0, 1, 2 and strict JSON output", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "sas-lean-v2-"));
  try {
    const okFile = path.join(tmpDir, "ok.lean");
    const badFile = path.join(tmpDir, "bad.lean");
    fs.writeFileSync(okFile, "theorem ok_t : 1 = 1 := rfl\n", "utf8");
    fs.writeFileSync(badFile, "theorem bad_t : 1 = 2 := by sorry\n", "utf8");

    const out0 = execFileSync(
      process.execPath,
      [CLI_PATH, "--file", okFile, "--toolchain", "leanprover/lean4:v4.34.1", "--conjecture", "generic", "--json"],
      { encoding: "utf8" },
    );
    const j0 = JSON.parse(out0);
    assert.equal(j0.schema, "verify-lean-sas/2");
    assert.equal(j0.ok, true);
    assert.equal(j0.mainTheorem, "ok_t");

    let rc1 = 0;
    let out1 = "";
    try {
      execFileSync(
        process.execPath,
        [CLI_PATH, "--file", badFile, "--toolchain", "4.34.1", "--conjecture", "generic", "--json"],
        { encoding: "utf8" },
      );
    } catch (err) {
      rc1 = err.status;
      out1 = err.stdout;
    }
    assert.equal(rc1, 1);
    const j1 = JSON.parse(out1);
    assert.equal(j1.ok, false);
    assert.ok(j1.findings.some((f) => f.code === "KERNEL_BYPASS_SORRY"));

    let rc2 = 0;
    try {
      execFileSync(
        process.execPath,
        [CLI_PATH, "--file", path.join(tmpDir, "nope.lean"), "--toolchain", "4.34.1", "--conjecture", "generic", "--json"],
        { encoding: "utf8", stdio: ["pipe", "pipe", "pipe"] },
      );
    } catch (err) {
      rc2 = err.status;
    }
    assert.equal(rc2, 2);

    let rc2b = 0;
    try {
      execFileSync(
        process.execPath,
        [CLI_PATH, "--file", okFile, "--toolchain", "4.34.1", "--conjecture", "riemann", "--json"],
        { encoding: "utf8", stdio: ["pipe", "pipe", "pipe"] },
      );
    } catch (err) {
      rc2b = err.status;
    }
    assert.equal(rc2b, 2);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("sas_lean_v2 real corpus sondes-lean: 27 probes audited accurately", (t) => {
  if (!fs.existsSync(SONDES_DIR)) {
    t.skip("sondes-lean corpus not present in this checkout");
    return;
  }
  const files = fs.readdirSync(SONDES_DIR).filter((f) => f.endsWith(".lean")).sort();
  assert.equal(files.length, 27);
  let axiomCount = 0;
  let sorryCount = 0;
  for (const name of files) {
    const src = fs.readFileSync(path.join(SONDES_DIR, name), "utf8");
    const res = auditLeanSource({ source: src, toolchain: "leanprover/lean4:v4.34.1", conjecture: "generic" });
    const codes = new Set(res.findings.map((f) => f.code));
    if (name === "361.lean") {
      assert.equal(res.ok, false);
      assert.ok(codes.has("KERNEL_BYPASS_AXIOM"));
      assert.ok(!codes.has("KERNEL_BYPASS_SORRY"));
      axiomCount += 1;
    }
    if (name === "075.lean") {
      assert.ok(!codes.has("KERNEL_BYPASS_PARTIAL"));
    }
    if (codes.has("KERNEL_BYPASS_SORRY")) sorryCount += 1;
  }
  assert.equal(axiomCount, 1);
  assert.ok(sorryCount >= 14);
});

test("sas_lean_v2 real corpus CKZ: 7/7 clean proofs pass with zero error false positives", (t) => {
  if (!fs.existsSync(CKZ_DIR)) {
    t.skip("external CKZ corpus not present on this machine");
    return;
  }
  const files = fs.readdirSync(CKZ_DIR).filter((f) => f.endsWith(".lean")).sort();
  assert.equal(files.length, 7);
  for (const name of files) {
    const src = fs.readFileSync(path.join(CKZ_DIR, name), "utf8");
    const res = auditLeanSource({ source: src, toolchain: "leanprover/lean4:v4.34.1", conjecture: "generic" });
    assert.equal(
      res.ok,
      true,
      `CKZ/${name} unexpectedly failed: ${JSON.stringify(res.findings.filter((f) => f.severity === "error"))}`,
    );
  }
});
