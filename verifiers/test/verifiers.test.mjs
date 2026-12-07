import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';

import {
  modPow,
  sha256Sync,
  fiatShamirChallenge,
  fiatShamirChallengeSync,
  verifyGerbiczPietrzakProof,
  verifyGerbiczPietrzakProofSync,
} from '../gerbicz_pietrzak.mjs';
import { verifyLratTrace } from '../lrat_collatz.mjs';
import { verifyStage2Artifact, STAGE2_KINDS } from '../index.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const VERIFIERS_DIR = path.resolve(HERE, '..');

function repeatedSquare(x, steps, mod) {
  let cur = x % mod;
  for (let i = 0; i < steps; i++) {
    cur = (cur * cur) % mod;
  }
  return cur;
}

function buildTestGerbiczPietrzakProof({ k, n, N, a = 3n, blockSize = 32 }) {
  const x0 = modPow(a, k, N);
  const checkpoints = [x0];
  let cur = x0;
  for (let t = 1; t <= n; t++) {
    cur = (cur * cur) % N;
    if (t % blockSize === 0) checkpoints.push(cur);
  }
  const y = cur;
  const fullBlocks = Math.floor(n / blockSize);
  const tailSteps = n - fullBlocks * blockSize;
  const tailAnchor = checkpoints[fullBlocks];

  const nHex = N.toString(16);
  const mus = [];
  let xi = x0;
  let yi = y;
  let ti = n;
  while (ti > 1) {
    let xBase = xi;
    let tWork = ti;
    if (tWork % 2 === 1) {
      xBase = (xBase * xBase) % N;
      tWork -= 1;
    }
    const h = tWork / 2;
    const mu = repeatedSquare(xBase, h, N);
    mus.push(mu);
    const r = fiatShamirChallengeSync(nHex, xi, yi, ti, mu);
    xi = (modPow(xBase, r, N) * mu) % N;
    yi = (modPow(mu, r, N) * yi) % N;
    ti = h;
  }

  return { a, k, n, N, x0, y, tailAnchor, tailSteps, mus };
}

function buildTestCollatzLratProblem(targetProofClauses = 120) {
  const k = 16;
  const modMask = (1 << k) - 1;
  const halfBit = 1 << (k - 1);
  const cnfClauses = [];
  const proofSteps = [];
  let nextVar = 1;
  let nextClauseId = 1;
  const rootNegClauseIds = [];
  const rootVars = [];

  function descends(odds, steps) {
    return steps > 0 && 3n ** BigInt(odds) < (1n << BigInt(steps));
  }

  function addSubtree(rStart, maxInternalBudget) {
    let r = rStart & modMask;
    let steps = 0;
    let odds = 0;
    while (steps < 12 && !descends(odds, steps)) {
      const isOdd = (r & 1) === 1;
      r = isOdd ? ((3 * r + 1) >> 1) & modMask : (r >> 1) & modMask;
      if (isOdd) odds++;
      steps++;
    }
    if (!descends(odds, steps)) return null;

    const rootVar = nextVar++;
    const nodes = [];
    function buildNode(depth, curRes, curOdds) {
      const v = curRes === rStart && depth === 0 ? rootVar : nextVar++;
      if (descends(curOdds, depth)) {
        const leafId = nextClauseId++;
        cnfClauses.push({ id: leafId, lits: Int32Array.of(-v) });
        return { v, leafId, internal: false };
      }
      const isOdd = (curRes & 1) === 1;
      const nextOdds = curOdds + (isOdd ? 1 : 0);
      const r0 = isOdd ? ((3 * curRes + 1) >> 1) & modMask : (curRes >> 1) & modMask;
      const r1 = (r0 + halfBit) & modMask;
      if (nodes.length + 3 <= maxInternalBudget && depth < 4) {
        const left = buildNode(depth + 1, r0, nextOdds);
        const right = buildNode(depth + 1, r1, nextOdds);
        const transId = nextClauseId++;
        cnfClauses.push({ id: transId, lits: Int32Array.of(-v, left.v, right.v) });
        const node = { v, transId, children: [left, right], internal: true };
        nodes.push(node);
        return node;
      }
      const child = buildNode(depth + 1, r0, nextOdds);
      const transId = nextClauseId++;
      cnfClauses.push({ id: transId, lits: Int32Array.of(-v, child.v) });
      const node = { v, transId, children: [child], internal: true };
      nodes.push(node);
      return node;
    }
    const rootNode = buildNode(0, rStart & modMask, 0);
    return rootNode.internal ? { rootNode, nodes } : null;
  }

  let derivedCount = 0;
  const targetInternal = targetProofClauses - 1;
  let seed = 1;
  while (derivedCount < targetInternal) {
    const remaining = targetInternal - derivedCount;
    const rCand = (seed * 2 + 1) & modMask;
    seed++;
    if (rCand === 0) continue;

    const savedVar = nextVar;
    const savedId = nextClauseId;
    const savedLen = cnfClauses.length;
    const sub = addSubtree(rCand, remaining);
    if (!sub || sub.nodes.length > remaining) {
      nextVar = savedVar;
      nextClauseId = savedId;
      cnfClauses.length = savedLen;
      if (remaining === 1) {
        const v0 = nextVar++;
        const v1 = nextVar++;
        const cLeaf = nextClauseId++;
        cnfClauses.push({ id: cLeaf, lits: Int32Array.of(-v1) });
        const cTrans = nextClauseId++;
        cnfClauses.push({ id: cTrans, lits: Int32Array.of(-v0, v1) });
        const derivedId = nextClauseId++;
        proofSteps.push({
          type: 'add',
          id: derivedId,
          lits: Int32Array.of(-v0),
          hints: Int32Array.of(cLeaf, cTrans),
        });
        proofSteps.push({ type: 'del', ids: Int32Array.of(cTrans, cLeaf) });
        rootVars.push(v0);
        rootNegClauseIds.push(derivedId);
        derivedCount += 1;
      }
      continue;
    }

    const negIdMap = new Map();
    const toDelete = [];
    for (const node of sub.nodes) {
      const hints = [];
      toDelete.push(node.transId);
      for (const ch of node.children) {
        const chNegId = ch.internal ? negIdMap.get(ch.v) : ch.leafId;
        hints.push(chNegId);
        toDelete.push(chNegId);
      }
      hints.push(node.transId);
      const derivedId = nextClauseId++;
      proofSteps.push({
        type: 'add',
        id: derivedId,
        lits: Int32Array.of(-node.v),
        hints: Int32Array.from(hints),
      });
      negIdMap.set(node.v, derivedId);
      derivedCount++;
    }
    if (toDelete.length > 0) {
      proofSteps.push({ type: 'del', ids: Int32Array.from(toDelete) });
    }
    rootVars.push(sub.rootNode.v);
    rootNegClauseIds.push(negIdMap.get(sub.rootNode.v));
  }

  const assumptionId = nextClauseId++;
  cnfClauses.push({ id: assumptionId, lits: Int32Array.from(rootVars) });
  const emptyId = nextClauseId++;
  proofSteps.push({
    type: 'add',
    id: emptyId,
    lits: new Int32Array(0),
    hints: Int32Array.from([...rootNegClauseIds, assumptionId]),
  });

  return { numVars: nextVar - 1, cnfClauses, proofSteps };
}

test('Compatibilite navigateur et taille < 10 Ko pour lrat_collatz.mjs', () => {
  for (const rel of ['gerbicz_pietrzak.mjs', 'lrat_collatz.mjs', 'index.mjs']) {
    const src = fs.readFileSync(path.join(VERIFIERS_DIR, rel), 'utf8');
    assert.equal(/from\s+['"]node:/.test(src), false, `${rel} ne doit pas importer node:*`);
    assert.equal(/require\s*\(/.test(src), false, `${rel} doit etre pur ESM`);
  }
  const lratBytes = fs.statSync(path.join(VERIFIERS_DIR, 'lrat_collatz.mjs')).size;
  assert.ok(lratBytes < 10 * 1024, `lrat_collatz.mjs (${lratBytes} o) doit etre < 10 Ko`);
});

test('Gerbicz-Pietrzak: concordance exacte SHA-256 pure-JS, WebCrypto et node:crypto', async () => {
  const vectors = ['', 'abc', 'a'.repeat(55), 'a'.repeat(56), 'a'.repeat(64), 'discoveria.gerbicz-pietrzak.v1|ff|3|9|5|2a'];
  for (const text of vectors) {
    const bytes = new TextEncoder().encode(text);
    const expectedHex = createHash('sha256').update(bytes).digest('hex');
    const actualHex = Buffer.from(sha256Sync(bytes)).toString('hex');
    assert.equal(actualHex, expectedHex, `Ecart SHA-256 sur vecteur len=${text.length}`);
  }

  const rAsync = await fiatShamirChallenge('deadbeef', 123456n, 789012n, 257, 424242n);
  const rSync = fiatShamirChallengeSync('deadbeef', 123456n, 789012n, 257, 424242n);
  assert.equal(rAsync, rSync);
  assert.ok(rAsync >= 1n && rAsync < (1n << 128n));
});

test('Gerbicz-Pietrzak: polarite 2 points (valide vs 1 bit altere) et entree JSON hex/dec', async () => {
  const n = 257;
  const k = 93n;
  const N = k * (1n << BigInt(n)) + 1n;
  const proof = buildTestGerbiczPietrzakProof({ k, n, N, a: 3n, blockSize: 32 });

  const asyncValid = await verifyGerbiczPietrzakProof(proof);
  assert.equal(asyncValid.valid, true);
  assert.equal(asyncValid.reason, 'OK');
  assert.equal(asyncValid.rounds, 8);

  const syncValid = verifyGerbiczPietrzakProofSync(proof);
  assert.deepEqual(syncValid, asyncValid);

  // JSON-serialized hex/decimal strings without tailAnchor
  const jsonLikeProof = {
    a: '3',
    k: k.toString(10),
    n,
    N: `0x${N.toString(16)}`,
    x0: `0x${proof.x0.toString(16)}`,
    y: proof.y.toString(10),
    mus: proof.mus.map((m) => `0x${m.toString(16)}`),
  };
  assert.equal((await verifyGerbiczPietrzakProof(jsonLikeProof)).valid, true);

  // Edge case n = 1 (0 rounds)
  const proofN1 = buildTestGerbiczPietrzakProof({ k: 3n, n: 1, N: 19n, a: 3n, blockSize: 1 });
  assert.equal(proofN1.mus.length, 0);
  assert.equal((await verifyGerbiczPietrzakProof(proofN1)).valid, true);

  // 1-bit alterations rejected
  const tamperedY = await verifyGerbiczPietrzakProof({ ...proof, y: proof.y ^ 1n });
  assert.equal(tamperedY.valid, false);
  assert.equal(tamperedY.reason, 'GERBICZ_TAIL_MISMATCH');

  const tamperedYPietrzak = await verifyGerbiczPietrzakProof({
    ...proof,
    y: proof.y ^ 1n,
    tailAnchor: undefined,
    tailSteps: undefined,
  });
  assert.equal(tamperedYPietrzak.valid, false);
  assert.equal(tamperedYPietrzak.reason, 'FINAL_SQUARING_MISMATCH');

  const tamperedX0 = await verifyGerbiczPietrzakProof({ ...proof, x0: proof.x0 ^ 1n });
  assert.equal(tamperedX0.valid, false);
  assert.equal(tamperedX0.reason, 'INITIAL_BASE_MISMATCH');

  const alteredMus = proof.mus.slice();
  alteredMus[3] ^= 1n;
  const tamperedMu = await verifyGerbiczPietrzakProof({ ...proof, mus: alteredMus });
  assert.equal(tamperedMu.valid, false);
  assert.equal(tamperedMu.reason, 'FINAL_SQUARING_MISMATCH');

  const tamperedTail = await verifyGerbiczPietrzakProof({ ...proof, tailAnchor: proof.tailAnchor ^ 1n });
  assert.equal(tamperedTail.valid, false);
  assert.equal(tamperedTail.reason, 'GERBICZ_TAIL_MISMATCH');
});

test('Gerbicz-Pietrzak: rejet fail-loud des entrees cassees et schemas invalides', async () => {
  const proof = buildTestGerbiczPietrzakProof({ k: 15n, n: 17, N: 15n * (1n << 17n) + 1n, a: 3n, blockSize: 8 });

  const cases = [
    [null, 'INVALID_PROOF_OBJECT'],
    [[], 'INVALID_PROOF_OBJECT'],
    [{ ...proof, N: 3n }, 'INVALID_MODULUS'],
    [{ ...proof, N: 'not_a_number' }, 'INVALID_MODULUS'],
    [{ ...proof, a: 0n }, 'INVALID_BASE'],
    [{ ...proof, k: -1n }, 'INVALID_K'],
    [{ ...proof, n: 0 }, 'INVALID_EXPONENT_N'],
    [{ ...proof, n: 1.5 }, 'INVALID_EXPONENT_N'],
    [{ ...proof, x0: 0n }, 'RESIDUE_OUT_OF_RANGE'],
    [{ ...proof, y: proof.N }, 'RESIDUE_OUT_OF_RANGE'],
    [{ ...proof, mus: 'bad' }, 'INVALID_MUS_ARRAY'],
    [{ ...proof, mus: ['xyz'] }, 'MU_OUT_OF_RANGE'],
    [{ ...proof, mus: proof.mus.slice(0, -1) }, 'PROOF_TOO_SHORT'],
    [{ ...proof, mus: [...proof.mus, 2n] }, 'PROOF_LENGTH_MISMATCH'],
    [{ ...proof, tailAnchor: undefined, tailSteps: 1 }, 'TAIL_ANCHOR_MISSING'],
    [{ ...proof, tailSteps: proof.n + 1 }, 'INVALID_TAIL_STEPS'],
    [{ ...proof, tailAnchor: 0n }, 'TAIL_ANCHOR_OUT_OF_RANGE'],
  ];

  for (const [badProof, expectedReason] of cases) {
    const res = await verifyGerbiczPietrzakProof(badProof);
    assert.equal(res.valid, false, `Attendu rejet ${expectedReason}`);
    assert.equal(res.reason, expectedReason);
  }
});

test('LRAT Collatz: polarite 2 points sur trace reelle et rejets fail-loud', () => {
  const problem = buildTestCollatzLratProblem(150);
  const validRes = verifyLratTrace(problem);
  assert.equal(validRes.valid, true);
  assert.equal(validRes.reason, 'OK');
  assert.equal(validRes.addedClauses, 150);

  // 1-literal alteration in a derived branch clause
  const targetIdx = problem.proofSteps.findIndex((s) => s.type === 'add' && s.lits.length > 0 && s.hints.length >= 3);
  assert.ok(targetIdx !== -1);
  const origStep = problem.proofSteps[targetIdx];

  const badLitSteps = problem.proofSteps.slice();
  const badLits = Int32Array.from(origStep.lits);
  badLits[0] = -badLits[0];
  badLitSteps[targetIdx] = { ...origStep, lits: badLits };
  const litRes = verifyLratTrace({ ...problem, proofSteps: badLitSteps });
  assert.equal(litRes.valid, false);
  assert.equal(litRes.reason, 'RUP_NO_CONFLICT');

  // 1-hint index reorder on 3-literal branch clause
  const badHintSteps = problem.proofSteps.slice();
  const badHints = Int32Array.from(origStep.hints);
  [badHints[0], badHints[badHints.length - 1]] = [badHints[badHints.length - 1], badHints[0]];
  badHintSteps[targetIdx] = { ...origStep, hints: badHints };
  const hintRes = verifyLratTrace({ ...problem, proofSteps: badHintSteps });
  assert.equal(hintRes.valid, false);
  assert.equal(hintRes.reason, 'HINT_NOT_UNIT');

  // Malformed and broken inputs
  const baseValid = {
    numVars: 2,
    cnfClauses: [
      { id: 1, lits: [1] },
      { id: 2, lits: [-1, 2] },
      { id: 3, lits: [-2] },
    ],
    proofSteps: [
      { type: 'add', id: 4, lits: [], hints: [1, 2, 3] },
    ],
  };
  assert.equal(verifyLratTrace(baseValid).valid, true);

  const malformedCases = [
    [null, 'INVALID_PROBLEM_OBJECT'],
    [[], 'INVALID_PROBLEM_OBJECT'],
    [{ ...baseValid, numVars: 0 }, 'INVALID_NUM_VARS'],
    [{ ...baseValid, numVars: 1e9 }, 'INVALID_NUM_VARS'],
    [{ ...baseValid, cnfClauses: 'bad' }, 'INVALID_CNF_CLAUSES'],
    [{ ...baseValid, proofSteps: null }, 'INVALID_PROOF_STEPS'],
    [{ ...baseValid, cnfClauses: [{ id: 1, lits: [0] }] }, 'LITERAL_OUT_OF_RANGE'],
    [{ ...baseValid, cnfClauses: [{ id: 1, lits: [3] }] }, 'LITERAL_OUT_OF_RANGE'],
    [{ ...baseValid, cnfClauses: [{ id: 1, lits: [1.5] }] }, 'LITERAL_OUT_OF_RANGE'],
    [{ ...baseValid, cnfClauses: [{ id: 9_000_000, lits: [1] }] }, 'CLAUSE_ID_OUT_OF_RANGE'],
    [{ ...baseValid, cnfClauses: [{ id: 1, lits: [1] }, { id: 1, lits: [-1] }] }, 'INVALID_OR_DUPLICATE_CNF_ID'],
    [{ ...baseValid, proofSteps: [{ type: 'noop' }] }, 'UNKNOWN_STEP_TYPE'],
    [{ ...baseValid, proofSteps: [{ type: 'add', id: 4, lits: [], hints: 'bad' }] }, 'INVALID_STEP_HINTS'],
    [{ ...baseValid, proofSteps: [{ type: 'add', id: 4, lits: [9], hints: [1] }] }, 'LITERAL_OUT_OF_RANGE'],
    [{ ...baseValid, proofSteps: [{ type: 'del', ids: [99] }] }, 'DELETE_MISSING_CLAUSE'],
    [{ ...baseValid, proofSteps: [{ type: 'add', id: 4, lits: [], hints: [1, 2, 3, 1] }] }, 'TRAILING_HINTS_AFTER_CONFLICT'],
    [{ ...baseValid, proofSteps: [{ type: 'add', id: 4, lits: [2], hints: [1, 2] }] }, 'EMPTY_CLAUSE_NOT_DERIVED'],
  ];

  for (const [badProblem, expectedReason] of malformedCases) {
    const res = verifyLratTrace(badProblem);
    assert.equal(res.valid, false, `Attendu rejet ${expectedReason}`);
    assert.equal(res.reason, expectedReason);
  }
});

test('verifyStage2Artifact: dispatch unifie Gerbicz-Pietrzak + LRAT Collatz et rejets', async () => {
  const gpProof = buildTestGerbiczPietrzakProof({ k: 9n, n: 33, N: 9n * (1n << 33n) + 1n, a: 3n, blockSize: 16 });
  const gpRes = await verifyStage2Artifact({
    kind: STAGE2_KINDS.GERBICZ_PIETRZAK,
    payload: gpProof,
  });
  assert.equal(gpRes.valid, true);
  assert.equal(gpRes.kind, 'gerbicz_pietrzak');
  assert.equal(gpRes.reason, 'OK');

  const lratProblem = buildTestCollatzLratProblem(40);
  const lratRes = await verifyStage2Artifact({
    schema: 'discoveria.lrat-collatz/1',
    trace: lratProblem,
  });
  assert.equal(lratRes.valid, true);
  assert.equal(lratRes.kind, 'lrat_collatz');
  assert.equal(lratRes.reason, 'OK');

  // Tampered dispatched artifacts (flip bit 1 so y=1n stays in (0, N))
  const badGp = await verifyStage2Artifact({
    kind: 'gerbicz_pietrzak',
    proof: { ...gpProof, y: gpProof.y ^ 2n },
  });
  assert.equal(badGp.valid, false);
  assert.equal(badGp.kind, 'gerbicz_pietrzak');
  assert.equal(badGp.reason, 'GERBICZ_TAIL_MISMATCH');

  const badKind = await verifyStage2Artifact({ kind: 'unknown_verifier', payload: {} });
  assert.equal(badKind.valid, false);
  assert.equal(badKind.reason, 'UNKNOWN_STAGE2_KIND');

  const badObj = await verifyStage2Artifact(null);
  assert.equal(badObj.valid, false);
  assert.equal(badObj.reason, 'INVALID_ARTIFACT_OBJECT');
});
