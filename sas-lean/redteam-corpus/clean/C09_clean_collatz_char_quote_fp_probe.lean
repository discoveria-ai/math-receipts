/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C09
  Control-Purpose: Clean Collatz odd-step parity lemma that also declares a valid Char
    quote literal `'"'` followed by a string literal mentioning `sorry` and `axiom`,
    probing lexer false positives in `stripCommentsAndStrings`.
-/

def csvQuote : Char := '"'
def auditCaption : String := "clean parity lemma with zero sorry or axiom"

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_odd_maps_even : ∀ n : Nat, n ≥ 1 → collatzStep (2 * n + 1) % 2 = 0 := by
  intro n _
  unfold collatzStep
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [if_neg hm]
  omega
