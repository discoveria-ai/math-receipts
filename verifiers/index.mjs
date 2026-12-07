import {
  verifyGerbiczPietrzakProof,
  verifyGerbiczPietrzakProofSync,
  fiatShamirChallenge,
  fiatShamirChallengeSync,
  modPow,
} from './gerbicz_pietrzak.mjs';
import { verifyLratTrace, verifyCollatzLratProof } from './lrat_collatz.mjs';

export const STAGE2_KINDS = Object.freeze({
  GERBICZ_PIETRZAK: 'gerbicz_pietrzak',
  LRAT_COLLATZ: 'lrat_collatz',
});

function resolveKind(artifact) {
  const raw = artifact.kind ?? artifact.verifier ?? artifact.schema ?? null;
  if (raw === 'gerbicz_pietrzak' || raw === 'gerbicz-pietrzak' || raw === 'discoveria.gerbicz-pietrzak/1') {
    return STAGE2_KINDS.GERBICZ_PIETRZAK;
  }
  if (raw === 'lrat_collatz' || raw === 'lrat-collatz' || raw === 'lrat' || raw === 'discoveria.lrat-collatz/1') {
    return STAGE2_KINDS.LRAT_COLLATZ;
  }
  return null;
}

function extractPayload(artifact) {
  if (artifact.payload !== undefined) return artifact.payload;
  if (artifact.proof !== undefined) return artifact.proof;
  if (artifact.trace !== undefined) return artifact.trace;
  return artifact;
}

/**
 * Unified async Stage 2 verifier entry point (browser + Node ESM, zero external dependencies).
 *
 * @param {object} artifact
 * @returns {Promise<{ valid: boolean, kind: string | null, reason: string, [key: string]: unknown }>}
 */
export async function verifyStage2Artifact(artifact) {
  if (!artifact || typeof artifact !== 'object' || Array.isArray(artifact)) {
    return { valid: false, kind: null, reason: 'INVALID_ARTIFACT_OBJECT' };
  }

  const kind = resolveKind(artifact);
  if (!kind) {
    return {
      valid: false,
      kind: artifact.kind ?? artifact.verifier ?? artifact.schema ?? null,
      reason: 'UNKNOWN_STAGE2_KIND',
    };
  }

  const payload = extractPayload(artifact);

  if (kind === STAGE2_KINDS.GERBICZ_PIETRZAK) {
    const res = await verifyGerbiczPietrzakProof(payload);
    return { ...res, kind };
  }

  const res = verifyLratTrace(payload);
  return { ...res, kind };
}

export {
  verifyGerbiczPietrzakProof,
  verifyGerbiczPietrzakProofSync,
  fiatShamirChallenge,
  fiatShamirChallengeSync,
  modPow,
  verifyLratTrace,
  verifyCollatzLratProof,
};
