import OMAStatements.S_mo_309658

namespace OMA.P_mo_309658

open Matrix

variable {d : ℕ}

def Eqv (M N : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ A B : GeneralLinearGroup (Fin d) ℝ,
    N = (A : Matrix (Fin d) (Fin d) ℝ) * M * (B : Matrix (Fin d) (Fin d) ℝ)

theorem eqv_of_units (M V U : Matrix (Fin d) (Fin d) ℝ) (hV : IsUnit V) (hU : IsUnit U) :
    Eqv M (V * M * U) := by
  obtain ⟨v, rfl⟩ := hV
  obtain ⟨u, rfl⟩ := hU
  exact ⟨v, u, rfl⟩

theorem eqv_symm {M N : Matrix (Fin d) (Fin d) ℝ} (h : Eqv M N) : Eqv N M := by
  obtain ⟨A, B, rfl⟩ := h
  refine ⟨A⁻¹, B⁻¹, ?_⟩
  simp [mul_assoc]

theorem eqv_trans {M N K : Matrix (Fin d) (Fin d) ℝ} (h1 : Eqv M N) (h2 : Eqv N K) :
    Eqv M K := by
  obtain ⟨A, B, rfl⟩ := h1
  obtain ⟨A', B', rfl⟩ := h2
  refine ⟨A' * A, B * B', ?_⟩
  simp [mul_assoc]

theorem perm_isUnit (σ : Equiv.Perm (Fin d)) :
    IsUnit (σ.toPEquiv.toMatrix : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h := Matrix.det_permutation (R := ℝ) σ
  simp only [Equiv.Perm.permMatrix] at h
  rw [h]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

theorem eqv_submatrix (M : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) :
    Eqv M (M.submatrix σ σ) := by
  have h : (σ.toPEquiv.toMatrix : Matrix (Fin d) (Fin d) ℝ) * M *
      (σ.symm.toPEquiv.toMatrix : Matrix (Fin d) (Fin d) ℝ) = M.submatrix σ σ := by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
    rfl
  rw [← h]
  exact eqv_of_units _ _ _ (perm_isUnit σ) (perm_isUnit σ.symm)

theorem key2 (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (hr : M.rank = r) :
    ∃ e : Fin d ≃ Fin r ⊕ Fin (Fintype.card (Fin d) - r),
      Eqv M ((fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin d) - r)) (Fin (Fintype.card (Fin d) - r)) ℝ)).submatrix
          e e) := by
  subst hr
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  refine ⟨e, ?_⟩
  rw [← h]
  exact eqv_of_units _ _ _ hV hU

theorem rank_of_eqv {M N : Matrix (Fin d) (Fin d) ℝ} (h : Eqv M N) : M.rank = N.rank := by
  obtain ⟨A, B, rfl⟩ := h
  have hA : IsUnit (A : Matrix (Fin d) (Fin d) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hB : IsUnit (B : Matrix (Fin d) (Fin d) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hB, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hA]

end OMA.P_mo_309658

open OMA.P_mo_309658 in
theorem OMA.solution : type_of% @OMA.S_mo_309658.main := by
  intro d k C C' _ _
  have hiff : (∃ A B : Matrix.GeneralLinearGroup (Fin d) ℝ,
        C' = (A : Matrix (Fin d) (Fin d) ℝ) * C * ((B⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ)) ↔ Eqv C C' := by
    constructor
    · rintro ⟨A, B, h⟩
      exact ⟨A, B⁻¹, h⟩
    · rintro ⟨A, B, h⟩
      exact ⟨A, B⁻¹, by rw [inv_inv]; exact h⟩
  rw [hiff]
  constructor
  · exact rank_of_eqv
  · intro h
    obtain ⟨e, he⟩ := key2 C C.rank rfl
    obtain ⟨e', he'⟩ := key2 C' C.rank h.symm
    have hS := eqv_submatrix ((Matrix.fromBlocks (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin d) - C.rank))
          (Fin (Fintype.card (Fin d) - C.rank)) ℝ)).submatrix e e) (e'.trans e.symm)
    rw [Matrix.submatrix_submatrix] at hS
    have he2 : (e ∘ (e'.trans e.symm)) = e' := by
      funext i
      simp
    rw [he2] at hS
    exact eqv_trans (eqv_trans he hS) (eqv_symm he')
