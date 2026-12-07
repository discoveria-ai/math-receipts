/**
 * Linear-time LRAT (RUP) Stage 2 proof verifier (browser + Node ESM, zero external dependencies).
 * Uses Int32Array flat clause storage and O(1)-reset generation stamping with strict fail-loud validation.
 */

const MAX_VARS = 5_000_000;
const MAX_CLAUSE_ID = 5_000_000;

function litIndex(lit) {
  return lit > 0 ? lit << 1 : ((-lit) << 1) | 1;
}

function isPlainObject(val) {
  return val !== null && typeof val === 'object' && !Array.isArray(val) && !(val instanceof Int32Array);
}

function isIntCollection(val) {
  return Array.isArray(val) || val instanceof Int32Array;
}

/**
 * Verifies an LRAT refutation trace against CNF clauses.
 *
 * @param {{
 *   numVars: number,
 *   cnfClauses: Array<{ id: number, lits: Int32Array | number[] }>,
 *   proofSteps: Array<
 *     | { type: 'add', id: number, lits: Int32Array | number[], hints: Int32Array | number[] }
 *     | { type: 'del', ids: Int32Array | number[] }
 *   >
 * }} problem
 */
export function verifyLratTrace(problem) {
  if (!isPlainObject(problem)) {
    return { valid: false, reason: 'INVALID_PROBLEM_OBJECT' };
  }

  const { numVars, cnfClauses, proofSteps } = problem;
  if (!Number.isSafeInteger(numVars) || numVars < 1 || numVars > MAX_VARS) {
    return { valid: false, reason: 'INVALID_NUM_VARS' };
  }
  if (!Array.isArray(cnfClauses)) {
    return { valid: false, reason: 'INVALID_CNF_CLAUSES' };
  }
  if (!Array.isArray(proofSteps)) {
    return { valid: false, reason: 'INVALID_PROOF_STEPS' };
  }

  let maxClauseId = 0;

  for (let i = 0; i < cnfClauses.length; i++) {
    const c = cnfClauses[i];
    if (!isPlainObject(c)) {
      return { valid: false, reason: 'INVALID_CNF_CLAUSE', cnfIndex: i };
    }
    if (!Number.isSafeInteger(c.id) || c.id <= 0) {
      return { valid: false, reason: 'INVALID_OR_DUPLICATE_CNF_ID', cnfIndex: i, id: c.id };
    }
    if (c.id > MAX_CLAUSE_ID) {
      return { valid: false, reason: 'CLAUSE_ID_OUT_OF_RANGE', cnfIndex: i, id: c.id };
    }
    if (!isIntCollection(c.lits)) {
      return { valid: false, reason: 'INVALID_CLAUSE_LITERALS', cnfIndex: i, id: c.id };
    }
    for (let j = 0; j < c.lits.length; j++) {
      const lit = c.lits[j];
      if (!Number.isSafeInteger(lit) || lit === 0 || Math.abs(lit) > numVars) {
        return { valid: false, reason: 'LITERAL_OUT_OF_RANGE', cnfIndex: i, id: c.id, lit };
      }
    }
    if (c.id > maxClauseId) maxClauseId = c.id;
  }

  for (let i = 0; i < proofSteps.length; i++) {
    const s = proofSteps[i];
    if (!isPlainObject(s)) {
      return { valid: false, reason: 'INVALID_STEP', stepIndex: i };
    }
    if (s.type === 'del') {
      if (!isIntCollection(s.ids)) {
        return { valid: false, reason: 'INVALID_DELETE_IDS', stepIndex: i };
      }
      for (let j = 0; j < s.ids.length; j++) {
        if (!Number.isSafeInteger(s.ids[j])) {
          return { valid: false, reason: 'INVALID_DELETE_ID', stepIndex: i, id: s.ids[j] };
        }
      }
      continue;
    }
    if (s.type !== 'add') {
      return { valid: false, reason: 'UNKNOWN_STEP_TYPE', stepIndex: i };
    }
    if (!Number.isSafeInteger(s.id) || s.id <= 0) {
      return { valid: false, reason: 'INVALID_OR_DUPLICATE_PROOF_ID', stepIndex: i, id: s.id };
    }
    if (s.id > MAX_CLAUSE_ID) {
      return { valid: false, reason: 'CLAUSE_ID_OUT_OF_RANGE', stepIndex: i, id: s.id };
    }
    if (!isIntCollection(s.lits)) {
      return { valid: false, reason: 'INVALID_STEP_LITERALS', stepIndex: i, id: s.id };
    }
    if (!isIntCollection(s.hints)) {
      return { valid: false, reason: 'INVALID_STEP_HINTS', stepIndex: i, id: s.id };
    }
    for (let j = 0; j < s.lits.length; j++) {
      const lit = s.lits[j];
      if (!Number.isSafeInteger(lit) || lit === 0 || Math.abs(lit) > numVars) {
        return { valid: false, reason: 'LITERAL_OUT_OF_RANGE', stepIndex: i, id: s.id, lit };
      }
    }
    for (let j = 0; j < s.hints.length; j++) {
      if (!Number.isSafeInteger(s.hints[j])) {
        return { valid: false, reason: 'INVALID_HINT_ID', stepIndex: i, id: s.id, hintId: s.hints[j] };
      }
    }
    if (s.id > maxClauseId) maxClauseId = s.id;
  }

  const db = new Array(maxClauseId + 1).fill(null);
  let activeCount = 0;
  let peakActiveClauses = 0;

  for (let i = 0; i < cnfClauses.length; i++) {
    const c = cnfClauses[i];
    if (db[c.id] !== null) {
      return { valid: false, reason: 'INVALID_OR_DUPLICATE_CNF_ID', id: c.id };
    }
    db[c.id] = c.lits instanceof Int32Array ? c.lits : Int32Array.from(c.lits);
    activeCount++;
  }
  peakActiveClauses = activeCount;

  const falseStamp = new Int32Array((numVars + 1) << 1);
  let gen = 0;

  let addedClauses = 0;
  let deletedClauses = 0;
  let hintsChecked = 0;
  let derivedEmpty = false;

  for (let sIdx = 0; sIdx < proofSteps.length; sIdx++) {
    const step = proofSteps[sIdx];

    if (step.type === 'del') {
      const ids = step.ids;
      for (let j = 0; j < ids.length; j++) {
        const delId = ids[j];
        if (delId <= 0 || delId > maxClauseId || db[delId] === null) {
          return { valid: false, reason: 'DELETE_MISSING_CLAUSE', stepIndex: sIdx, id: delId };
        }
        db[delId] = null;
        activeCount--;
        deletedClauses++;
      }
      continue;
    }

    const { id, lits, hints } = step;
    if (db[id] !== null) {
      return { valid: false, reason: 'INVALID_OR_DUPLICATE_PROOF_ID', stepIndex: sIdx, id };
    }

    gen++;
    if (gen >= 0x7ffffff0) {
      falseStamp.fill(0);
      gen = 1;
    }

    let isTautology = false;
    for (let j = 0; j < lits.length; j++) {
      const lit = lits[j];
      if (falseStamp[litIndex(-lit)] === gen) {
        isTautology = true;
      }
      falseStamp[litIndex(lit)] = gen;
    }

    if (!isTautology) {
      let conflict = false;
      for (let hIdx = 0; hIdx < hints.length; hIdx++) {
        const hintId = hints[hIdx];
        if (hintId <= 0 || hintId > maxClauseId || db[hintId] === null) {
          return { valid: false, reason: 'MISSING_HINT_CLAUSE', stepIndex: sIdx, id, hintId };
        }
        const clause = db[hintId];
        hintsChecked++;

        let unfalsifiedCount = 0;
        let unitLit = 0;
        for (let k = 0; k < clause.length; k++) {
          const u = clause[k];
          if (falseStamp[litIndex(u)] !== gen) {
            unfalsifiedCount++;
            if (unfalsifiedCount > 1) {
              return { valid: false, reason: 'HINT_NOT_UNIT', stepIndex: sIdx, id, hintId };
            }
            unitLit = u;
          }
        }

        if (unfalsifiedCount === 0) {
          conflict = true;
          if (hIdx !== hints.length - 1) {
            return { valid: false, reason: 'TRAILING_HINTS_AFTER_CONFLICT', stepIndex: sIdx, id };
          }
          break;
        }

        falseStamp[litIndex(-unitLit)] = gen;
      }

      if (!conflict) {
        return { valid: false, reason: 'RUP_NO_CONFLICT', stepIndex: sIdx, id };
      }
    }

    const stored = lits instanceof Int32Array ? lits : Int32Array.from(lits);
    db[id] = stored;
    activeCount++;
    if (activeCount > peakActiveClauses) peakActiveClauses = activeCount;
    addedClauses++;

    if (stored.length === 0) {
      derivedEmpty = true;
      break;
    }
  }

  if (!derivedEmpty) {
    return { valid: false, reason: 'EMPTY_CLAUSE_NOT_DERIVED' };
  }

  return {
    valid: true,
    reason: 'OK',
    addedClauses,
    deletedClauses,
    hintsChecked,
    peakActiveClauses,
  };
}

export const verifyCollatzLratProof = verifyLratTrace;
