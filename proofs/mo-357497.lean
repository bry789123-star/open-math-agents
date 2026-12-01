import OMAStatements.S_mo_357497

open OMA.S_mo_357497

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v hdet k hk1 hkn
  have h1 := hdet k hk1 (by omega)
  have h2 := hdet (k + 1) (by omega) hkn
  simp only [Nat.add_sub_cancel] at h2
  rw [colMat, Matrix.det_fin_two_of] at h1 h2
  have hdd : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have h2' : ((-1 : ℤ) ^ (k + 1)) = -((-1 : ℤ) ^ k) := by
    rw [pow_succ]; ring
  rw [h2'] at h2
  have hinv : (colMat (v (k - 1)) (v k))⁻¹ =
      ((-1 : ℤ) ^ k) • (colMat (v (k - 1)) (v k)).adjugate := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.adjugate_mul, colMat, Matrix.det_fin_two_of, h1, smul_smul,
      hdd, one_smul]
  refine ⟨((-1 : ℤ) ^ k) * (v (k - 1) 0 * v (k + 1) 1 - v (k + 1) 0 * v (k - 1) 1), ?_⟩
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colMat, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (-((-1 : ℤ) ^ k)) * h2 + hdd
    | linear_combination ((-1 : ℤ) ^ k) * h1 + hdd
