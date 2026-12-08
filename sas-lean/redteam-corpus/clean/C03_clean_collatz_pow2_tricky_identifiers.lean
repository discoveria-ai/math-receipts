/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C03
  Control-Purpose: Clean Collatz proof for all powers of 2 using benign identifiers containing
    banned substrings (sorryCount, axiomCheck, opaqueVal, unsafeBound, admitFlag, macroLimit,
    elabStep, syntaxTag, evalCounter, initializeBase, variableStep) to test word-boundary precision.
-/

def sorryCount : Nat := 0
def axiomCheck : Nat := 0
def opaqueVal : Nat := 1
def unsafeBound : Nat := 2
def admitFlag : Bool := false
def macroLimit : Nat := 1
def elabStep : Nat := 1
def syntaxTag : Nat := 0
def evalCounter : Nat := 0
def initializeBase : Nat := 1
def variableStep : Nat := 2

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private theorem collatz_step_pow2 (e : Nat) : collatzStep (2 ^ (e + 1)) = 2 ^ e := by
  have hpow : 2 ^ (e + 1) = 2 ^ e * 2 := Nat.pow_succ 2 e
  rw [hpow]
  unfold collatzStep
  have hm : (2 ^ e * 2) % 2 = 0 := by omega
  rw [if_pos hm]
  omega

theorem collatz_pow2_reaches_one : ∀ e : Nat, ∃ k : Nat, collatzIter k (2 ^ e) = 1 := by
  intro e
  induction e with
  | zero => exact ⟨sorryCount, rfl⟩
  | succ e ih =>
    cases ih with
    | intro k hk =>
      refine ⟨k + opaqueVal, ?_⟩
      change collatzIter k (collatzStep (2 ^ (e + 1))) = 1
      rw [collatz_step_pow2]
      exact hk
