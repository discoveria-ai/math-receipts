import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { auditLeanSource, SCHEMA_VERSION } from "./sas_lean_v2.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(HERE, "..");

function parseSemver(versionStr) {
  const m = String(versionStr ?? "").trim().match(/^v?(\d+)\.(\d+)\.(\d+)$/);
  if (!m) return null;
  return { major: Number(m[1]), minor: Number(m[2]), patch: Number(m[3]) };
}

function compareSemver(a, b) {
  if (a.major !== b.major) return a.major - b.major;
  if (a.minor !== b.minor) return a.minor - b.minor;
  return a.patch - b.patch;
}

function inferConjectureFromPath(filePath) {
  const normalized = filePath.replace(/\\/g, "/");
  if (/(?:^|\/)collatz(?:\/|_|-|\.)/i.test(normalized)) return "collatz";
  if (/(?:^|\/)twin[_-]?primes?(?:\/|_|-|\.)/i.test(normalized)) return "twin_primes";
  return null;
}

function findToolchainUpwards(startDir) {
  let cur = path.resolve(startDir);
  const rootLimit = path.parse(cur).root;
  while (true) {
    const candidate = path.join(cur, "lean-toolchain");
    if (fs.existsSync(candidate) && fs.statSync(candidate).isFile()) {
      return fs.readFileSync(candidate, "utf8");
    }
    if (cur === REPO_ROOT || cur === rootLimit) break;
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return "";
}

function resolveToolchainArg(toolchainArg, filePath) {
  if (toolchainArg === null || toolchainArg === undefined) {
    return findToolchainUpwards(path.dirname(path.resolve(filePath)));
  }
  const trimmed = String(toolchainArg).trim();
  if (trimmed === "") return "";
  if (trimmed.startsWith("leanprover/") || /^v?\d+\.\d+\.\d+/.test(trimmed)) {
    return trimmed;
  }
  const resolved = path.resolve(trimmed);
  if (fs.existsSync(resolved) && fs.statSync(resolved).isFile()) {
    return fs.readFileSync(resolved, "utf8");
  }
  return "";
}

function collectLeanFiles(dirPath) {
  const results = [];
  const entries = fs.readdirSync(dirPath, { withFileTypes: true });
  entries.sort((a, b) => a.name.localeCompare(b.name));
  for (const entry of entries) {
    const full = path.join(dirPath, entry.name);
    if (entry.isDirectory()) results.push(...collectLeanFiles(full));
    else if (entry.isFile() && entry.name.endsWith(".lean")) results.push(full);
  }
  return results;
}

function parseCliArgs(argv) {
  let toolchain = null;
  let conjecture = null;
  let checkDir = null;
  let minVersion = null;
  let allowEmpty = false;
  const files = [];

  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--toolchain" || arg === "-t") {
      if (i + 1 >= argv.length) return { error: "MISSING_TOOLCHAIN_VALUE" };
      toolchain = argv[++i];
    } else if (arg === "--conjecture" || arg === "-c") {
      if (i + 1 >= argv.length) return { error: "MISSING_CONJECTURE_VALUE" };
      conjecture = argv[++i];
    } else if (arg === "--check-dir") {
      if (i + 1 >= argv.length) return { error: "MISSING_CHECK_DIR_VALUE" };
      checkDir = argv[++i];
    } else if (arg === "--min-version") {
      if (i + 1 >= argv.length) return { error: "MISSING_MIN_VERSION_VALUE" };
      minVersion = argv[++i];
    } else if (arg === "--allow-empty") {
      allowEmpty = true;
    } else if (arg === "--") {
      files.push(...argv.slice(i + 1));
      break;
    } else if (arg.startsWith("-")) {
      return { error: `UNKNOWN_FLAG:${arg}` };
    } else {
      files.push(arg);
    }
  }

  return { toolchain, conjecture, checkDir, minVersion, allowEmpty, files };
}

function auditSingleFile(filePath, { toolchainArg, conjectureArg, minVer }) {
  const absFile = path.resolve(filePath);
  let source = "";
  if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
    return {
      schema: SCHEMA_VERSION,
      ok: false,
      file: filePath,
      conjecture: conjectureArg ?? null,
      toolchain: null,
      mainTheorem: null,
      findings: [
        {
          code: "LEAN_FILE_NOT_FOUND",
          severity: "error",
          line: 1,
          detail: `Fichier Lean introuvable : ${filePath}.`,
        },
      ],
    };
  }

  source = fs.readFileSync(absFile, "utf8");
  const toolchainStr = resolveToolchainArg(toolchainArg, absFile);
  const conjecture = conjectureArg ?? inferConjectureFromPath(absFile) ?? "generic";

  const report = auditLeanSource({
    toolchain: toolchainStr,
    source,
    conjecture,
  });

  if (minVer && report.toolchain) {
    const parsed = parseSemver(report.toolchain);
    if (parsed && compareSemver(parsed, minVer) < 0) {
      const alreadyTooOld = report.findings.some((f) => f.code === "TOOLCHAIN_TOO_OLD");
      if (!alreadyTooOld) {
        report.findings.unshift({
          code: "TOOLCHAIN_TOO_OLD",
          severity: "error",
          line: 1,
          detail: `Version Lean ${report.toolchain} inferieure au minimum exige (>= ${minVer.major}.${minVer.minor}.${minVer.patch}).`,
        });
        report.ok = false;
      }
    }
  }

  return { ...report, file: filePath };
}

function main() {
  const parsed = parseCliArgs(process.argv.slice(2));
  if (parsed.error) {
    console.log(
      JSON.stringify(
        {
          schema: "discoveria.sas-lean-cli/1",
          ok: false,
          findings: [{ code: "CLI_INVALID_ARGS", severity: "error", line: 1, detail: parsed.error }],
        },
        null,
        2,
      ),
    );
    process.exit(1);
  }

  let minVer = null;
  if (parsed.minVersion !== null) {
    minVer = parseSemver(parsed.minVersion);
    if (!minVer) {
      console.log(
        JSON.stringify(
          {
            schema: "discoveria.sas-lean-cli/1",
            ok: false,
            findings: [
              {
                code: "CLI_INVALID_MIN_VERSION",
                severity: "error",
                line: 1,
                detail: `Semver --min-version invalide : ${parsed.minVersion}.`,
              },
            ],
          },
          null,
          2,
        ),
      );
      process.exit(1);
    }
  }

  const targetFiles = [...parsed.files];
  if (parsed.checkDir !== null) {
    const absDir = path.resolve(parsed.checkDir);
    if (!fs.existsSync(absDir) || !fs.statSync(absDir).isDirectory()) {
      console.log(
        JSON.stringify(
          {
            schema: "discoveria.sas-lean-cli/1",
            ok: false,
            findings: [
              {
                code: "CHECK_DIR_NOT_FOUND",
                severity: "error",
                line: 1,
                detail: `Repertoire --check-dir introuvable : ${parsed.checkDir}.`,
              },
            ],
          },
          null,
          2,
        ),
      );
      process.exit(1);
    }
    targetFiles.push(...collectLeanFiles(absDir));
  }

  if (targetFiles.length === 0) {
    if (parsed.checkDir !== null && parsed.allowEmpty) {
      console.log(
        JSON.stringify(
          {
            schema: "discoveria.sas-lean-cli/1",
            ok: true,
            checked: 0,
            passed: 0,
            failed: 0,
            results: [],
          },
          null,
          2,
        ),
      );
      process.exit(0);
    }
    console.log(
      JSON.stringify(
        {
          schema: "discoveria.sas-lean-cli/1",
          ok: false,
          findings: [
            {
              code: "CLI_NO_FILES",
              severity: "error",
              line: 1,
              detail: "Aucun fichier .lean fourni. Usage : node sas-lean/cli.mjs [--toolchain <path-or-str>] [--conjecture <collatz|twin_primes|generic>] [--min-version <x.y.z>] [--check-dir <dir>] <file.lean...>",
            },
          ],
        },
        null,
        2,
      ),
    );
    process.exit(1);
  }

  const results = targetFiles.map((f) =>
    auditSingleFile(f, {
      toolchainArg: parsed.toolchain,
      conjectureArg: parsed.conjecture,
      minVer,
    }),
  );

  if (results.length === 1 && parsed.checkDir === null) {
    const single = results[0];
    console.log(JSON.stringify(single, null, 2));
    process.exit(single.ok ? 0 : 1);
  }

  const passed = results.filter((r) => r.ok).length;
  const failed = results.length - passed;
  const batch = {
    schema: "discoveria.sas-lean-cli/1",
    ok: failed === 0,
    checked: results.length,
    passed,
    failed,
    results,
  };
  console.log(JSON.stringify(batch, null, 2));
  process.exit(batch.ok ? 0 : 1);
}

main();
