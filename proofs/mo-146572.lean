import OMAStatements.S_mo_146572

theorem OMA.solution : type_of% @OMA.S_mo_146572.main := by
  intro n a hn ha
  rcases Nat.lt_or_ge a 2 with h | h
  · have h1 : a = 1 := by omega
    subst h1
    simp
  · have h2 : 2 ≤ a ^ n :=
      le_trans h (Nat.le_self_pow hn.ne' a)
    have : NeZero (a ^ n - 1) := ⟨by omega⟩
    have hc1 : Nat.Coprime (a ^ n - 1) (a ^ n) := by
      have h0 : Nat.Coprime (a ^ n - 1) (a ^ n - 1 + 1) := by simp
      have e : a ^ n - 1 + 1 = a ^ n := by omega
      rwa [e] at h0
    have hcop : Nat.Coprime a (a ^ n - 1) :=
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self a hn.ne') hc1).symm
    have hord : orderOf (ZMod.unitOfCoprime a hcop) = n := by
      rw [orderOf_eq_iff hn]
      refine ⟨?_, ?_⟩
      · ext
        simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
        have e : a ^ n = (a ^ n - 1) + 1 := by omega
        have : ((a ^ n : ℕ) : ZMod (a ^ n - 1)) = 1 := by
          rw [e]; push_cast; simp
        exact_mod_cast this
      · intro k hk hk0 hu
        have hv := congrArg Units.val hu
        simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
        have hv' : ((a ^ k : ℕ) : ZMod (a ^ n - 1)) = ((1 : ℕ) : ZMod (a ^ n - 1)) := by
          exact_mod_cast hv
        rw [ZMod.natCast_eq_natCast_iff] at hv'
        have hlt : a ^ k < a ^ n := Nat.pow_lt_pow_right h hk
        have hk1 : 2 ≤ a ^ k := le_trans h (Nat.le_self_pow hk0.ne' a)
        have hd : a ^ n - 1 ∣ a ^ k - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hv'.symm
        have := Nat.le_of_dvd (by omega) hd
        omega
    have hdvd := orderOf_dvd_card (x := ZMod.unitOfCoprime a hcop)
    rw [ZMod.card_units_eq_totient, hord] at hdvd
    exact hdvd
