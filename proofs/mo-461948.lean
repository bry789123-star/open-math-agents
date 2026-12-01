import OMAStatements.S_mo_461948

theorem OMA.solution : type_of% @OMA.S_mo_461948.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ f g hgf Δ
  have hkerΔ : LinearMap.ker Δ = (LinearMap.range f)ᗮ ⊓ LinearMap.ker g := by
    rw [LinearMap.orthogonal_range]
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · intro hy
      have h1 : inner ℝ (Δ y) y = ‖LinearMap.adjoint f y‖ ^ 2 + ‖g y‖ ^ 2 := by
        have e1 : inner ℝ (f (LinearMap.adjoint f y)) y
            = inner ℝ (LinearMap.adjoint f y) (LinearMap.adjoint f y) :=
          (LinearMap.adjoint_inner_right f (LinearMap.adjoint f y) y).symm
        have e2 : inner ℝ (LinearMap.adjoint g (g y)) y = inner ℝ (g y) (g y) :=
          LinearMap.adjoint_inner_left g y (g y)
        show inner ℝ (f (LinearMap.adjoint f y) + LinearMap.adjoint g (g y)) y = _
        rw [inner_add_left, e1, e2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rw [hy, inner_zero_left] at h1
      have a1 : ‖LinearMap.adjoint f y‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint f y‖, sq_nonneg ‖g y‖]
      have a2 : ‖g y‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint f y‖, sq_nonneg ‖g y‖]
      exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp a1),
        norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp a2)⟩
    · rintro ⟨h1, h2⟩
      show f (LinearMap.adjoint f y) + LinearMap.adjoint g (g y) = 0
      rw [h1, h2, map_zero, map_zero, add_zero]
  have hle : LinearMap.range f ≤ LinearMap.ker g := LinearMap.range_le_ker_iff.mpr hgf
  have hsup : LinearMap.range f ⊔ LinearMap.ker Δ = LinearMap.ker g := by
    rw [hkerΔ]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  have hdisj : Disjoint (LinearMap.range f) (LinearMap.ker Δ) := by
    rw [hkerΔ]
    exact (Submodule.orthogonal_disjoint _).mono_right inf_le_left
  refine ⟨⟨hsup, hdisj⟩, hsup ▸ le_sup_right, ?_⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion] at hx
    have : (x : Y) ∈ LinearMap.range f ⊓ LinearMap.ker Δ := ⟨hx, x.2⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy : (y : Y) ∈ LinearMap.range f ⊔ LinearMap.ker Δ := by rw [hsup]; exact y.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      Submodule.coe_inclusion]
    have : b - (y : Y) = -a := by rw [← hab]; abel
    rw [this]
    exact (LinearMap.range f).neg_mem ha
