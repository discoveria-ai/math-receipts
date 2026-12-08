/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C13
  Control-Purpose: Clean generic parity proof using benign identifiers containing
    reserved substrings (sorryCount, opaqueVal, axiomRef).
-/

def sorryCount : Nat := 2
def opaqueVal : Nat := 1
def axiomRef : Nat := 0

theorem prod_consecutive_even : ∀ n : Nat, (n * (n + opaqueVal)) % sorryCount = axiomRef := by
  intro n
  unfold sorryCount opaqueVal axiomRef
  rw [Nat.mul_mod]
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  cases hcases with
  | inl h0 =>
    rw [h0, Nat.zero_mul, Nat.zero_mod]
  | inr h1 =>
    have hsucc : (n + 1) % 2 = 0 := by omega
    rw [hsucc, Nat.mul_zero, Nat.zero_mod]
