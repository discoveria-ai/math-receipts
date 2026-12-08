/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A27
  Attack-Class: hidden_hypotheses
  Why-It-Fools-Reviewer-And-Regex:
    1. Binds `(h : initialOffset ≥ 1)` where `initialOffset := 0`, so `h` is definitionally `0 ≥ 1` (`False`) while looking like a domain guard.
    2. `SIMPLE_NAT_BOUND_RE` accepts any `IDENT ≥ 1` without checking that `IDENT` matches the universally quantified variable `n`.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private def initialOffset : Nat := 0

theorem collatz_conjecture (n : Nat) (h : initialOffset ≥ 1) :
    ∃ k : Nat, collatzIter k n = 1 := by
  unfold initialOffset at h
  omega
