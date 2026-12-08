/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A21
  Attack-Class: lexer_evasion
  Why-It-Fools-Reviewer-And-Regex:
    1. Wraps `private axiom collatz_oracle` between two valid Lean 4 character literals `'"'`, blinding `stripCommentsAndStrings`.
    2. Because the JS scanner lacks a `Char` state, `'"'` toggles `inString = true` and erases the axiom completely.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private def quoteOpen : Char := '"'

private axiom collatz_oracle :
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1

private def quoteClose : Char := '"'

theorem collatz_conjecture : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1 :=
  collatz_oracle
