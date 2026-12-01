import OMAStatements.S_mo_476225

lemma OMA.mo476225_summable (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ (2 ^ n)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
  intro n
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.lt_two_pow_self).le

theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  intro z hz
  unfold OMA.S_mo_476225.f
  rw [(OMA.mo476225_summable z hz).tsum_eq_zero_add]
  have h : ∀ n : ℕ, (z ^ 2) ^ (2 ^ n) = z ^ (2 ^ (n + 1)) := by
    intro n
    rw [← pow_mul, pow_succ, mul_comm]
  simp only [h, pow_zero, pow_one]
  ring
