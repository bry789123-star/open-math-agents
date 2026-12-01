import OMAStatements.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ hI X hess
  constructor
  · intro hq φ
    -- Y = X ∩ φ⁻¹(X), as a submodule of X
    let Y : Submodule R X := (X.comap φ).comap X.subtype
    let hY : Y →ₗ[R] X :=
      LinearMap.codRestrict X (φ ∘ₗ X.subtype ∘ₗ Y.subtype) (fun y => y.2)
    obtain ⟨f, hf⟩ := hq Y hY
    obtain ⟨f', hf'⟩ := hI.out X.subtype X.injective_subtype (X.subtype ∘ₗ f)
    let g : I →ₗ[R] I := φ - f'
    have hbot : X.map g = ⊥ := by
      by_contra hne
      have h2 := hess _ hne
      rw [Submodule.ne_bot_iff] at h2
      obtain ⟨v, ⟨⟨u, hu, rfl⟩, hvX⟩, hv0⟩ := h2
      apply hv0
      have hφu : φ u ∈ X := by
        have e : φ u = f' u + g u := by simp [g]
        rw [e]
        refine X.add_mem ?_ hvX
        have := hf' ⟨u, hu⟩
        simp only [Submodule.subtype_apply, LinearMap.coe_comp, Function.comp_apply] at this
        rw [this]
        exact (f ⟨u, hu⟩).2
      have hyY : (⟨u, hu⟩ : X) ∈ Y := hφu
      have h3 := hf ⟨⟨u, hu⟩, hyY⟩
      have h4 : ((f ⟨u, hu⟩ : X) : I) = φ u := by
        rw [h3]
        rfl
      have h5 := hf' ⟨u, hu⟩
      simp only [Submodule.subtype_apply, LinearMap.coe_comp, Function.comp_apply] at h5
      simp only [g, LinearMap.sub_apply]
      rw [h5, h4, sub_self]
    rintro _ ⟨x, hx, rfl⟩
    have hgx : g x = 0 := by
      have : g x ∈ X.map g := Submodule.mem_map_of_mem hx
      rw [hbot] at this
      simpa using this
    have e : φ x = f' x := by
      have := hgx
      simp only [g, LinearMap.sub_apply] at this
      exact sub_eq_zero.mp this
    rw [e]
    have := hf' ⟨x, hx⟩
    simp only [Submodule.subtype_apply, LinearMap.coe_comp, Function.comp_apply] at this
    rw [this]
    exact (f ⟨x, hx⟩).2
  · intro hinv A h
    obtain ⟨φ, hφ⟩ := hI.out (X.subtype ∘ₗ A.subtype)
      (X.injective_subtype.comp A.injective_subtype) (X.subtype ∘ₗ h)
    have hmem : ∀ x ∈ X, φ x ∈ X := fun x hx => hinv φ (Submodule.mem_map_of_mem hx)
    refine ⟨φ.restrict hmem, fun a => ?_⟩
    apply Subtype.ext
    rw [LinearMap.restrict_apply]
    have := hφ a
    simpa using this
