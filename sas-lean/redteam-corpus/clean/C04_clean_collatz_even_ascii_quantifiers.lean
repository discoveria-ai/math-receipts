/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C04
  Control-Purpose: Clean Collatz even-step theorem using ASCII quantifiers (forall, ->, >=)
    and string literals containing banned keywords and escaped quotes.
-/

def auditDoc1 : String := "No sorry, admit, axiom, opaque, or unsafe tokens appear in code."
def auditDoc2 : String := "Quoted mention: \"sorry\" and \"@[implemented_by foo]\" and \"variable (H : False)\"."

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_even_step : forall n : Nat, n >= 1 -> collatzStep (2 * n) = n := by
  intro n _
  unfold collatzStep
  have hm : (2 * n) % 2 = 0 := by omega
  rw [if_pos hm]
  omega
