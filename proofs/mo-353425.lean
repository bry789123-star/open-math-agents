import OMAStatements.S_mo_353425

theorem OMA.aux353425 (n : ℕ) (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h : Module.finrank ℝ Y < Module.finrank ℝ X) :
    1 < Metric.hausdorffEDist
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
  have h1 : X ⊓ Yᗮ ≠ ⊥ := by
    intro hbot
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq X Yᗮ
    have e2 := Submodule.finrank_add_finrank_orthogonal Y
    have e3 := Submodule.finrank_le (X ⊔ Yᗮ)
    rw [hbot, finrank_bot] at e1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  rw [Submodule.mem_inf] at hv
  obtain ⟨hvX, hvY⟩ := hv
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hxX : (‖v‖⁻¹ : ℝ) • v ∈ X := X.smul_mem _ hvX
  have hxY : (‖v‖⁻¹ : ℝ) • v ∈ Yᗮ := Yᗮ.smul_mem _ hvY
  have hxn : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
  have hxs : (‖v‖⁻¹ : ℝ) • v ∈
      (X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1 :=
    ⟨hxX, by rw [mem_sphere_zero_iff_norm]; exact hxn⟩
  have key : ENNReal.ofReal (5 / 4) ≤ Metric.infEDist ((‖v‖⁻¹ : ℝ) • v)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
    rw [Metric.le_infEDist]
    rintro y ⟨hyY, hys⟩
    have hyn : ‖y‖ = 1 := by rw [mem_sphere_zero_iff_norm] at hys; exact hys
    have hin : inner ℝ y ((‖v‖⁻¹ : ℝ) • v) = 0 :=
      (Submodule.mem_orthogonal Y _).mp hxY y hyY
    have hin' : inner ℝ ((‖v‖⁻¹ : ℝ) • v) y = 0 := by
      rw [real_inner_comm]; exact hin
    have hsq := norm_sub_sq_real ((‖v‖⁻¹ : ℝ) • v) y
    rw [hin', hxn, hyn] at hsq
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [norm_nonneg ((‖v‖⁻¹ : ℝ) • v - y)]
  have hlt : (1 : ENNReal) < ENNReal.ofReal (5 / 4) := by
    rw [ENNReal.one_lt_ofReal]; norm_num
  exact lt_of_lt_of_le hlt (le_trans key (Metric.infEDist_le_hausdorffEDist_of_mem hxs))

theorem OMA.solution : type_of% @OMA.S_mo_353425.main := by
  intro n X Y hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [Metric.hausdorffEDist_comm]
    exact OMA.aux353425 n Y X h
  · exact OMA.aux353425 n X Y h
