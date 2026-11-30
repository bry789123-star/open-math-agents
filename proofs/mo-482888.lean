import OMAStatements.S_mo_482888

open Polynomial

theorem OMA.res21 (A B D b c : ℂ) :
    resultant (C A * X ^ 2 + C B * X + C D) (C b * X + C c) 2 1
      = A * c ^ 2 - B * b * c + D * b ^ 2 := by
  rw [resultant, Matrix.det_fin_three]
  simp [sylvester, Fin.addCases, coeff_X, coeff_C, coeff_X_pow]
  ring

theorem OMA.L1 (a : ℂ) :
    C 5 * (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
      = C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1))
        + (C 5 * X ^ 4 + C (10 * a) * X) * X := by
  simp only [map_mul, map_neg, map_ofNat, map_one, map_zero]
  ring

theorem OMA.L2 (a : ℂ) :
    C 9 * (C 5 * X ^ 4 + C (10 * a) * X : ℂ[X])
      = (C (90 * a) * X + C 5)
        + (C 3 * X ^ 2 + C 0 * X + C (-1)) * (C 15 * X ^ 2 + C 5) := by
  simp only [map_mul, map_neg, map_ofNat, map_one, map_zero]
  ring

theorem OMA.d1 (a : ℂ) : (C 5 * X ^ 4 + C (10 * a) * X : ℂ[X]).natDegree ≤ 4 := by
  compute_degree

theorem OMA.d2 (a : ℂ) :
    (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X]).natDegree ≤ 2 := by
  compute_degree

theorem OMA.d3 : (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X]).natDegree ≤ 2 := by
  compute_degree

theorem OMA.d4 (a : ℂ) : (C (90 * a) * X + C 5 : ℂ[X]).natDegree ≤ 1 := by
  compute_degree

theorem OMA.d6 : (C 15 * X ^ 2 + C 5 : ℂ[X]).natDegree + 2 ≤ 4 := by
  have h : (C 15 * X ^ 2 + C 5 : ℂ[X]).natDegree ≤ 2 := by compute_degree
  omega

theorem OMA.c1 (a : ℂ) : (C 5 * X ^ 4 + C (10 * a) * X : ℂ[X]).coeff 4 = 5 := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem OMA.c2 : (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X]).coeff 2 = 3 := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem OMA.hF (a : ℂ) : (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]).natDegree = 5 := by
  compute_degree!

theorem OMA.hlc (a : ℂ) : (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]).leadingCoeff = 1 := by
  rw [leadingCoeff, OMA.hF]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

theorem OMA.hder (a : ℂ) :
    derivative (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
      = C 5 * X ^ 4 + C (10 * a) * X := by
  simp only [derivative_sub, derivative_add, derivative_mul,
    derivative_X_pow, derivative_C, map_mul, map_ofNat, Nat.cast_ofNat]
  norm_num
  ring

theorem OMA.discr_eq (a : ℂ) :
    discr (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
      = resultant (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
          (C 5 * X ^ 4 + C (10 * a) * X) 5 4 := by
  have hdeg : 0 < (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [OMA.hF]; norm_num)
  have h := resultant_deriv hdeg
  rw [OMA.hF, OMA.hlc, OMA.hder] at h
  rw [h]
  generalize discr (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]) = d
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_482888.main := by
  intro a
  rw [OMA.discr_eq]
  have E1 : resultant (C 5 * (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]))
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4
      = 5 ^ 4 * resultant (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4 := resultant_C_mul_left _ _ _ _ _
  have E2 : resultant (C 5 * (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X]))
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4
      = resultant (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4 := by
    rw [OMA.L1 a]
    exact resultant_add_mul_left _ _ _ _ _ (by simp) (OMA.d1 a)
  have E3 : resultant (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4
      = 5 ^ 3 * resultant (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 :=
    (resultant_add_left_deg (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 3 (OMA.d2 a)).trans
      (by
        rw [OMA.c1]
        generalize resultant (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
          (C 5 * X ^ 4 + C (10 * a) * X) 2 4 = r
        norm_num)
  have E4 : resultant (C (5 * a) * (C 3 * X ^ 2 + C 0 * X + C (-1)) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4
      = (5 * a) ^ 4 * resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 := resultant_C_mul_left _ _ _ _ _
  have E5 : resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 9 * (C 5 * X ^ 4 + C (10 * a) * X)) 2 4
      = 9 ^ 2 * resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 := resultant_C_mul_right _ _ _ _ _
  have E6 : resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 9 * (C 5 * X ^ 4 + C (10 * a) * X)) 2 4
      = resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X]) (C (90 * a) * X + C 5) 2 4 := by
    rw [OMA.L2 a]
    exact resultant_add_mul_right _ _ _ _ _ OMA.d6 OMA.d3
  have E7 : resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X]) (C (90 * a) * X + C 5) 2 4
      = 3 ^ 3 * resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C (90 * a) * X + C 5) 2 1 :=
    (resultant_add_right_deg (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
      (C (90 * a) * X + C 5) 2 1 3 (OMA.d4 a)).trans (by rw [OMA.c2])
  have E8 : resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X]) (C (90 * a) * X + C 5) 2 1
      = 75 - 8100 * a ^ 2 := by
    rw [OMA.res21]
    ring
  have h1 : 5 ^ 4 * resultant (X ^ 5 + C (5 * a) * X ^ 2 - C a : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 5 4
      = 5 ^ 3 * ((5 * a) ^ 4 * resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4) := by
    rw [← E1, E2, E3, E4]
  have h2 : 9 ^ 2 * resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 = 3 ^ 3 * (75 - 8100 * a ^ 2) := by
    rw [← E5, E6, E7, E8]
  have h3 : resultant (C 3 * X ^ 2 + C 0 * X + C (-1) : ℂ[X])
        (C 5 * X ^ 4 + C (10 * a) * X) 2 4 = 25 * (1 - 108 * a ^ 2) := by
    linear_combination (1 / 81 : ℂ) * h2
  linear_combination (1 / 625 : ℂ) * h1 + (125 * a ^ 4) * h3
