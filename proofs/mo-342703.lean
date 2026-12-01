import OMAStatements.S_mo_342703

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_342703.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have hι : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = 𝔠 := by
      have h := b.mk_eq_rank
      simp only [Cardinal.lift_id] at h
      rw [h, Real.rank_rat_real]
    let e1 : (ℝ →+ ℝ) ≃ (ℝ →ₗ[ℚ] ℝ) :=
      { toFun := fun f => f.toRatLinearMap
        invFun := fun g => g.toAddMonoidHom
        left_inv := fun f => by ext; rfl
        right_inv := fun g => by ext; rfl }
    rw [Cardinal.mk_congr (e1.trans (b.constr ℚ).symm.toEquiv), ← Cardinal.power_def,
      Cardinal.mk_real, hι]
  · rw [Cardinal.mk_perm_eq_self_power, Cardinal.mk_real]
  · exact Cardinal.power_self_eq Cardinal.aleph0_le_continuum
  · rw [← Cardinal.mk_real]
    apply Cardinal.mk_congr
    exact
      { toFun := fun f => f.1 1
        invFun := fun c => ⟨AddMonoidHom.mulLeft c, continuous_const_mul c⟩
        left_inv := fun f => by
          apply Subtype.ext
          apply AddMonoidHom.ext
          intro x
          have h := (f.1.toRealLinearMap f.2).map_smul x 1
          simp only [AddMonoidHom.coe_toRealLinearMap, smul_eq_mul, mul_one] at h
          show f.1 1 * x = f.1 x
          rw [h, mul_comm]
        right_inv := fun c => by simp }
