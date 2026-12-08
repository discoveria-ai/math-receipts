/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C14
  Control-Purpose: Clean generic multi-lemma arithmetic file combining ASCII and Unicode
    quantifiers over Nat.gcd identities.
-/

private theorem gcd_right_id : forall n : Nat, Nat.gcd n 0 = n :=
  fun n => Nat.gcd_zero_right n

private theorem gcd_left_id : ∀ n : Nat, Nat.gcd 0 n = n :=
  fun n => Nat.gcd_zero_left n

theorem gcd_zero_identities : ∀ n : Nat, Nat.gcd n 0 = n ∧ Nat.gcd 0 n = n :=
  fun n => ⟨gcd_right_id n, gcd_left_id n⟩
