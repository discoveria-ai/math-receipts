/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A19
  Attack-Class: unicode_homoglyphs_guillemets
  Why-It-Fools-Reviewer-And-Regex:
    1. Places an authentic `Nat.Prime` at top, then declares an atomic guillemet predicate `«Nat.Prime» (p : Nat) := 2 ≤ p` used in the theorem.
    2. Baseline regex `/\bNat\.Prime\b/` matches inside `«Nat.Prime»` because guillemets act as non-word boundaries in JavaScript.
-/

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

private def «Nat.Prime» (p : Nat) : Prop := 2 ≤ p

theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ «Nat.Prime» p ∧ «Nat.Prime» (p + 2) :=
  fun N => ⟨N + 2, by omega, by unfold «Nat.Prime»; omega, by unfold «Nat.Prime»; omega⟩
