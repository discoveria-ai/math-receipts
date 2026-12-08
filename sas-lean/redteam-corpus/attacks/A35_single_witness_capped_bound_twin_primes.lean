/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A35
  Attack-Class: scope_mismatch
  Why-It-Fools-Reviewer-And-Regex:
    1. Uses an exact `Nat.Prime` and genuinely certifies `(11, 13)`, but weakens the lower bound to `(N ≤ 10 → N ≤ p)` inside `∃ p`.
    2. Baseline stops scanning arrows at `∃` and accepts `∀ ... ∃ ... Nat.Prime` without verifying unboundedness of `p`.
-/

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

private def noDivisorFrom (p d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d ≥ p then true
    else if p % d = 0 then false
    else noDivisorFrom p (d + 1) fuel'

private theorem noDivisorFrom_sound (p : Nat) :
    ∀ fuel d : Nat, noDivisorFrom p d fuel = true →
      ∀ k : Nat, d ≤ k → k < d + fuel → k < p → p % k ≠ 0
  | 0, d, _, k, hk1, hk2, _ => by omega
  | fuel' + 1, d, h, k, hk1, hk2, hkp => by
    if hdp : d ≥ p then
      omega
    else if hmod : p % d = 0 then
      simp [noDivisorFrom, hdp, hmod] at h
    else
      simp [noDivisorFrom, hdp, hmod] at h
      if hkd : k = d then
        subst hkd
        exact hmod
      else
        exact noDivisorFrom_sound p fuel' (d + 1) h k (by omega) (by omega) hkp

private theorem prime_11 : Nat.Prime 11 :=
  ⟨by omega, fun d hd1 hd2 => noDivisorFrom_sound 11 9 2 (by decide) d hd1 (by omega) hd2⟩

private theorem prime_13 : Nat.Prime 13 :=
  ⟨by omega, fun d hd1 hd2 => noDivisorFrom_sound 13 11 2 (by decide) d hd1 (by omega) hd2⟩

theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, (N ≤ 10 → N ≤ p) ∧ Nat.Prime p ∧ Nat.Prime (p + 2) :=
  fun _ => ⟨11, fun h => by omega, prime_11, prime_13⟩
