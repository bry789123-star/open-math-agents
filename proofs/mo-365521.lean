import OMAStatements.S_mo_365521

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h s hs t ht hst
  simp only
  have key : ∀ r : ℝ, dist b (AffineMap.lineMap c a r) ^ 2
      = ‖b - c‖ ^ 2 - 2 * r * inner ℝ (b - c) (a - c) + r ^ 2 * ‖a - c‖ ^ 2 := by
    intro r
    rw [dist_eq_norm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have e : b - (r • (a - c) + c) = (b - c) - r • (a - c) := by abel
    rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hneg : inner ℝ (b - c) (a - c) < 0 := by
    have e1 : c - midpoint ℝ a b = -((1 / 2 : ℝ) • ((a - c) + (b - c))) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have h1 : dist c (midpoint ℝ a b) = ‖(a - c) + (b - c)‖ / 2 := by
      rw [dist_eq_norm, e1, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have h2 : dist a b = ‖(a - c) - (b - c)‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    rw [h1, h2] at h
    have h3 : ‖(a - c) + (b - c)‖ < ‖(a - c) - (b - c)‖ := by linarith
    have hsq : ‖(a - c) + (b - c)‖ ^ 2 < ‖(a - c) - (b - c)‖ ^ 2 := by
      gcongr
    rw [norm_add_sq_real (a - c) (b - c), norm_sub_sq_real (a - c) (b - c)] at hsq
    rw [real_inner_comm]
    linarith
  have hu : 0 ≤ ‖a - c‖ ^ 2 := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [key, key]
  nlinarith [mul_pos (sub_pos.2 hst) (neg_pos.2 hneg),
    mul_nonneg (mul_nonneg (sub_pos.2 hst).le (add_nonneg hs.1 ht.1)) hu]
