import OMAStatements.S_mo_341474

namespace OMA.P_mo_341474

open InnerProductGeometry

lemma acute_of_inner_pos {x y : EuclideanSpace ℝ (Fin 2)} (h : 0 < inner ℝ x y) :
    angle x y < Real.pi / 2 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  unfold angle
  rw [Real.arccos_lt_pi_div_two]
  apply div_pos h
  have := norm_pos_iff.2 hx
  have := norm_pos_iff.2 hy
  positivity

lemma obtuse_of_inner_neg {x y : EuclideanSpace ℝ (Fin 2)} (h : inner ℝ x y < 0) :
    Real.pi / 2 < angle x y := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  unfold angle
  rw [← not_le, Real.arccos_le_pi_div_two, not_le]
  apply div_neg_of_neg_of_pos h
  have := norm_pos_iff.2 hx
  have := norm_pos_iff.2 hy
  positivity

end OMA.P_mo_341474

open InnerProductGeometry OMA.P_mo_341474

theorem OMA.solution : type_of% @OMA.S_mo_341474.main := by
  intro A B C hAC hBC hang
  set M := midpoint ℝ A B with hMdef
  set u := A - C with hu
  set v := B - C with hv
  have huv : inner ℝ u v = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang
  have hu0 : u ≠ 0 := sub_ne_zero.2 hAC
  have hv0 : v ≠ 0 := sub_ne_zero.2 hBC
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hMA : M - A = (1 / 2 : ℝ) • (v - u) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hMC : M - C = (1 / 2 : ℝ) • (u + v) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hMB : M - B = (1 / 2 : ℝ) • (u - v) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hAM : A - M = (1 / 2 : ℝ) • (u - v) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hBM : B - M = (1 / 2 : ℝ) • (v - u) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hCM : C - M = (-(1 / 2 : ℝ)) • (u + v) := by
    simp only [hMdef, hu, hv, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hCA : C - A = (-1 : ℝ) • u := by simp only [hu]; module
  have hCB : C - B = (-1 : ℝ) • v := by simp only [hv]; module
  have nu := norm_pos_iff.2 hu0
  have nv := norm_pos_iff.2 hv0
  have su : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have sv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  -- the six angles as angles between vectors
  have aMAC : EuclideanGeometry.angle M A C = angle ((1 / 2 : ℝ) • (v - u)) ((-1 : ℝ) • u) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hMA, hCA]
  have aAMC : EuclideanGeometry.angle A M C =
      angle ((1 / 2 : ℝ) • (u - v)) ((-(1 / 2 : ℝ)) • (u + v)) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hAM, hCM]
  have aACM : EuclideanGeometry.angle A C M = angle u ((1 / 2 : ℝ) • (u + v)) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hMC]; rfl
  have aMBC : EuclideanGeometry.angle M B C = angle ((1 / 2 : ℝ) • (u - v)) ((-1 : ℝ) • v) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hMB, hCB]
  have aBMC : EuclideanGeometry.angle B M C =
      angle ((1 / 2 : ℝ) • (v - u)) ((-(1 / 2 : ℝ)) • (u + v)) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hBM, hCM]
  have aBCM : EuclideanGeometry.angle B C M = angle v ((1 / 2 : ℝ) • (u + v)) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, hMC]; rfl
  -- inner products
  have iMAC : inner ℝ ((1 / 2 : ℝ) • (v - u)) ((-1 : ℝ) • u) = ‖u‖ ^ 2 / 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, hvu, su]; ring
  have iAMC : inner ℝ ((1 / 2 : ℝ) • (u - v)) ((-(1 / 2 : ℝ)) • (u + v)) =
      (‖v‖ ^ 2 - ‖u‖ ^ 2) / 4 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      huv, hvu, su, sv]; ring
  have iACM : inner ℝ u ((1 / 2 : ℝ) • (u + v)) = ‖u‖ ^ 2 / 2 := by
    simp only [real_inner_smul_right, inner_add_right, huv, su]; ring
  have iMBC : inner ℝ ((1 / 2 : ℝ) • (u - v)) ((-1 : ℝ) • v) = ‖v‖ ^ 2 / 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, huv, sv]; ring
  have iBMC : inner ℝ ((1 / 2 : ℝ) • (v - u)) ((-(1 / 2 : ℝ)) • (u + v)) =
      (‖u‖ ^ 2 - ‖v‖ ^ 2) / 4 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      huv, hvu, su, sv]; ring
  have iBCM : inner ℝ v ((1 / 2 : ℝ) • (u + v)) = ‖v‖ ^ 2 / 2 := by
    simp only [real_inner_smul_right, inner_add_right, hvu, sv]; ring
  -- equal lengths
  have hpyth : ‖u - v‖ = ‖u + v‖ := by
    have h1 : ‖u - v‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, huv]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hpyth' : ‖v - u‖ = ‖u + v‖ := by rw [norm_sub_rev]; exact hpyth
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, hMA, hMC, norm_smul, norm_smul, hpyth']
  · rw [dist_eq_norm, dist_eq_norm, hMB, hMC, norm_smul, norm_smul, hpyth]
  · intro hne
    have hne' : ‖u‖ ≠ ‖v‖ := by
      intro h
      apply hne
      rw [dist_eq_norm, dist_eq_norm, hCA, hCB, norm_smul, norm_smul, h]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · left
      have hsq : ‖u‖ ^ 2 < ‖v‖ ^ 2 := by nlinarith
      refine ⟨⟨?_, ?_, ?_⟩, Or.inr (Or.inl ?_)⟩
      · rw [aMAC]; apply acute_of_inner_pos; rw [iMAC]; positivity
      · rw [aAMC]; apply acute_of_inner_pos; rw [iAMC]; linarith
      · rw [aACM]; apply acute_of_inner_pos; rw [iACM]; positivity
      · rw [aBMC]; apply obtuse_of_inner_neg; rw [iBMC]; linarith
    · right
      have hsq : ‖v‖ ^ 2 < ‖u‖ ^ 2 := by nlinarith
      refine ⟨Or.inr (Or.inl ?_), ⟨?_, ?_, ?_⟩⟩
      · rw [aAMC]; apply obtuse_of_inner_neg; rw [iAMC]; linarith
      · rw [aMBC]; apply acute_of_inner_pos; rw [iMBC]; positivity
      · rw [aBMC]; apply acute_of_inner_pos; rw [iBMC]; linarith
      · rw [aBCM]; apply acute_of_inner_pos; rw [iBCM]; positivity
