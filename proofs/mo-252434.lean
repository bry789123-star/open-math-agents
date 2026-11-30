import OMAStatements.S_mo_252434

theorem OMA.solution : type_of% @OMA.S_mo_252434.main := by
  intro A _ _ _ _ a b h
  have hab : a * b - b * a = 1 := sub_eq_zero.mp h
  have key : ∀ n : ℕ, a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℂ) + 1) • b ^ n := by
    intro n
    induction n with
    | zero => simp [hab]
    | succ n ih =>
      have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a =
          (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
        rw [pow_succ b (n + 1)]
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
      rw [e, ih, hab, smul_mul_assoc, ← pow_succ, mul_one]
      push_cast
      module
  have hn : ∀ n : ℕ, ((n : ℝ) + 1) * ‖b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by
    intro n
    have h1 : ‖((n : ℂ) + 1) • b ^ n‖ = ((n : ℝ) + 1) * ‖b ^ n‖ := by
      rw [norm_smul]
      congr 1
      have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]
      push_cast
      rfl
    rw [← h1, ← key n]
    have t1 : ‖a * b ^ (n + 1)‖ ≤ ‖a‖ * (‖b‖ * ‖b ^ n‖) := by
      rw [pow_succ']
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    have t2 : ‖b ^ (n + 1) * a‖ ≤ (‖b ^ n‖ * ‖b‖) * ‖a‖ := by
      rw [pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have t3 := norm_sub_le (a * b ^ (n + 1)) (b ^ (n + 1) * a)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have hzero : b ^ N = 0 := by
    rw [← norm_eq_zero]
    have h0 := norm_nonneg (b ^ N)
    have h1 := hn N
    by_contra hne
    have hpos : 0 < ‖b ^ N‖ := lt_of_le_of_ne h0 (Ne.symm hne)
    nlinarith
  have hdesc : ∀ n : ℕ, b ^ (n + 1) = 0 → b ^ n = 0 := by
    intro n hb
    have h1 := key n
    rw [hb, mul_zero, zero_mul, sub_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · exact absurd h2 (Nat.cast_add_one_ne_zero n)
    · exact h2
  have hall : ∀ n : ℕ, b ^ n = 0 → b ^ 0 = 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hb => ih (hdesc n hb)
  have h10 : (1 : A) = 0 := by
    have := hall N hzero
    rwa [pow_zero] at this
  exact one_ne_zero h10
