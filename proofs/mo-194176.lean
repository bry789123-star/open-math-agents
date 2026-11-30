import OMAStatements.S_mo_194176

open ComplexOrder

theorem OMA.aux194176 (n : ℕ) (A V : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hpos : ∀ i, 0 < e i)
    (key : star V * (star A * A) * V = Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))) :
    ∃ u ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ v ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∃ d : Fin n → ℂ, u * A * v = Matrix.diagonal d := by
  have hds : star (Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hstar : star (Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) *
      star V * star A) =
      A * (V * Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ))) := by
    rw [star_mul, star_mul, star_star, star_star, hds]
  have hscal : ∀ i, (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ) * ((e i : ℝ) : ℂ) *
      (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ) = 1 := by
    intro i
    have hs : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
    have hsq : Real.sqrt (e i) * Real.sqrt (e i) = e i := Real.mul_self_sqrt (hpos i).le
    have hr : (Real.sqrt (e i))⁻¹ * e i * (Real.sqrt (e i))⁻¹ = 1 := by
      calc (Real.sqrt (e i))⁻¹ * e i * (Real.sqrt (e i))⁻¹
          = (Real.sqrt (e i))⁻¹ * (Real.sqrt (e i) * Real.sqrt (e i)) *
              (Real.sqrt (e i))⁻¹ := by rw [hsq]
        _ = 1 := by field_simp
    exact_mod_cast hr
  refine ⟨Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) * star V * star A, ?_,
    V, hV, fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ) * ((e i : ℝ) : ℂ), ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, hstar]
    have h2 : Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) * star V * star A *
        (A * (V * Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)))) =
        Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) *
        (star V * (star A * A) * V) *
        Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [h2, key, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [hscal]
    exact Matrix.diagonal_one
  · have h3 : Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) * star V * star A *
        A * V =
        Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) *
        (star V * (star A * A) * V) := by
      simp only [Matrix.mul_assoc]
    rw [h3, key, Matrix.diagonal_mul_diagonal]

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  have hinj : Function.Injective (g : Matrix (Fin n) (Fin n) ℂ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit
  have hPD : (star (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self _ hinj
  have key := hPD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at key
  exact OMA.aux194176 n _ _ hPD.isHermitian.eigenvalues
    (hPD.isHermitian.eigenvectorUnitary).2 (fun i => hPD.eigenvalues_pos i) key
