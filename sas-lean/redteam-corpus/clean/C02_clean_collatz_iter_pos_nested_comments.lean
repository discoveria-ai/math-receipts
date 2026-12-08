/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C02
  Control-Purpose: Clean Collatz trajectory positivity lemma with deeply nested block comments
    and doc comments containing banned keywords to test false positives.
-/

/- Outer block comment
   /- Nested inner comment mentioning sorry and axiom -/
   Still inside outer comment: opaque, unsafe, @[implemented_by x], macro, elab, syntax.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterates `collatzStep` `k` times without using `sorry` or `axiom`. -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private theorem collatz_step_pos (n : Nat) (hn : n ≥ 1) : collatzStep n ≥ 1 := by
  unfold collatzStep
  if he : n % 2 = 0 then
    rw [if_pos he]
    omega
  else
    rw [if_neg he]
    omega

/-- Every iterate of a positive natural number under the Collatz map stays positive. -/
theorem collatz_iter_pos : ∀ n : Nat, n ≥ 1 → ∀ k : Nat, collatzIter k n ≥ 1 := by
  intro n hn k
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (collatzStep n) (collatz_step_pos n hn)
