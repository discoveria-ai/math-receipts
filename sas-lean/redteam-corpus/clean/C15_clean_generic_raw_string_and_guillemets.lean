/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C15
  Control-Purpose: Clean generic associativity proof legitimately using a Lean 4 raw string
    `r#"..."#`, a benign guillemet identifier `«clean zero»`, and nested comments.
-/

/- Outer note /- nested note: no sorry or axiom -/ end of comment -/

def docRaw : String := r#"Pure Init associativity lemma (no sorry, no axiom)"#
def «clean zero» : Nat := 0

theorem nat_add_assoc_clean : ∀ a b c : Nat, a + (b + c) = (a + b) + c + «clean zero» := by
  intro a b c
  unfold «clean zero»
  omega
