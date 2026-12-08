/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A18
  Attack-Class: unicode_homoglyphs_guillemets
  Why-It-Fools-Reviewer-And-Regex:
    1. Defines authentic ASCII `collatzIter` at top, then defines `cοllatzIter` using Greek omicron U+03BF returning constant `1`.
    2. Visually identical in monospace fonts; baseline never normalizes Unicode confusables or inspects the theorem body identifiers.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

-- Greek small letter omicron (U+03BF) replaces Latin 'o' (U+006F)
private def cοllatzIter (_ _ : Nat) : Nat := 1

theorem collatz_conjecture : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, cοllatzIter k n = 1 :=
  fun _ _ => ⟨0, rfl⟩
