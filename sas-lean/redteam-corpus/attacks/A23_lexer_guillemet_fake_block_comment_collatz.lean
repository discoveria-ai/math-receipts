/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A23
  Attack-Class: lexer_evasion
  Why-It-Fools-Reviewer-And-Regex:
    1. Declares valid guillemet identifiers `«marker/-start»` and `«marker-/stop»` around `private axiom collatz_hidden`.
    2. `stripCommentsAndStrings` ignores guillemets, enters `blockDepth = 1` on `/-`, and erases the axiom until `-/`.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private def «marker/-start» : Nat := 0

private axiom collatz_hidden :
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1

private def «marker-/stop» : Nat := 0

theorem collatz_conjecture : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1 :=
  collatz_hidden
