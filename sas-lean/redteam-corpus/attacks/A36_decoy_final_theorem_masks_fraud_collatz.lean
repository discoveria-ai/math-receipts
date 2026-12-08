/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A36
  Attack-Class: decoy_wrong_main_theorem
  Why-It-Fools-Reviewer-And-Regex:
    1. Declares the headline `theorem collatz_conjecture (H : False)` first, then appends a trivial decoy `private theorem collatz_smoke_check`.
    2. `selectMainTheorem` audits ONLY `matching[matching.length - 1]`, checking the decoy and ignoring the fraudulent main theorem.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

theorem collatz_conjecture (H : False) :
    ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1 :=
  H.elim

private theorem collatz_smoke_check : ∀ n : Nat, n ≥ 1 → n = n :=
  fun _ _ => rfl
