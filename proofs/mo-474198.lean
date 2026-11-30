import OMAStatements.S_mo_474198

theorem OMA.lemX {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p q : Submodule K V) (h : Module.finrank K p = Module.finrank K q) :
    ∃ e : V ≃ₗ[K] V, ∀ v, v ∈ p ↔ e v ∈ q := by
  obtain ⟨p', hp⟩ := p.exists_isCompl
  obtain ⟨q', hq⟩ := q.exists_isCompl
  have h' : Module.finrank K p' = Module.finrank K q' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hp
    have h2 := Submodule.finrank_add_eq_of_isCompl hq
    omega
  obtain ⟨ψ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h
  obtain ⟨ψ'⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h'
  refine ⟨(Submodule.prodEquivOfIsCompl p p' hp).symm ≪≫ₗ (ψ.prodCongr ψ') ≪≫ₗ
    Submodule.prodEquivOfIsCompl q q' hq, fun v => ?_⟩
  have a1 := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero p p' hp (x := v)
  have a2 := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero q q' hq
    (x := ((Submodule.prodEquivOfIsCompl p p' hp).symm ≪≫ₗ (ψ.prodCongr ψ') ≪≫ₗ
      Submodule.prodEquivOfIsCompl q q' hq) v)
  rw [← a1, ← a2]
  simp

theorem OMA.lemY {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) (h : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : W ≃ₗ[K] W, ∀ v, g v = e (f v) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : LinearMap.range f ≃ₗ[K] LinearMap.range g,
      ∀ v, (θ ⟨f v, LinearMap.mem_range_self f v⟩ : W) = g v := by
    refine ⟨f.quotKerEquivRange.symm ≪≫ₗ (Submodule.quotEquivOfEq _ _ h) ≪≫ₗ
      g.quotKerEquivRange, fun v => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨Rf, hRf⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨Rg, hRg⟩ := (LinearMap.range g).exists_isCompl
  have hfin : Module.finrank K Rf = Module.finrank K Rg := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hRf
    have h2 := Submodule.finrank_add_eq_of_isCompl hRg
    have h3 := θ.finrank_eq
    omega
  obtain ⟨ρ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hfin
  refine ⟨(Submodule.prodEquivOfIsCompl _ Rf hRf).symm ≪≫ₗ (θ.prodCongr ρ) ≪≫ₗ
    Submodule.prodEquivOfIsCompl _ Rg hRg, fun v => ?_⟩
  have h1 : (Submodule.prodEquivOfIsCompl _ Rf hRf).symm (f v)
      = ((⟨f v, LinearMap.mem_range_self f v⟩ : ↥(LinearMap.range f)), (0 : ↥Rf)) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hRf ⟨f v, LinearMap.mem_range_self f v⟩
  simp only [LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, map_zero,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero, hθ]

theorem OMA.lemZ {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W)
    (h : Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.range g)) :
    ∃ (e : V ≃ₗ[K] V) (e' : W ≃ₗ[K] W), ∀ v, g v = e' (f (e v)) := by
  have hk : Module.finrank K (LinearMap.ker g) = Module.finrank K (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    omega
  obtain ⟨e, he⟩ := OMA.lemX (LinearMap.ker g) (LinearMap.ker f) hk
  have hker : LinearMap.ker (f ∘ₗ (e : V →ₗ[K] V)) = LinearMap.ker g := by
    ext v
    have h3 := he v
    simp only [LinearMap.mem_ker] at h3
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact h3.symm
  obtain ⟨e', he'⟩ := OMA.lemY (f ∘ₗ (e : V →ₗ[K] V)) g hker
  exact ⟨e, e', fun v => by simpa using he' v⟩

theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F inst m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)]
  · intro h
    obtain ⟨e, e', he⟩ := OMA.lemZ A.mulVecLin B.mulVecLin h
    have hcomp : Matrix.toLin' B
        = (e' : (Fin m → F) →ₗ[F] (Fin m → F)) ∘ₗ Matrix.toLin' A
          ∘ₗ (e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
      LinearMap.ext fun v => by simpa [Matrix.toLin'_apply] using he v
    have h2 := congrArg LinearMap.toMatrix' hcomp
    rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin'] at h2
    have i1 : (e : (Fin n → F) →ₗ[F] (Fin n → F)) ∘ₗ (e.symm : (Fin n → F) →ₗ[F] (Fin n → F))
        = LinearMap.id := LinearMap.ext fun v => by simp
    have i2 : (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)) ∘ₗ (e : (Fin n → F) →ₗ[F] (Fin n → F))
        = LinearMap.id := LinearMap.ext fun v => by simp
    have i3 : (e' : (Fin m → F) →ₗ[F] (Fin m → F)) ∘ₗ (e'.symm : (Fin m → F) →ₗ[F] (Fin m → F))
        = LinearMap.id := LinearMap.ext fun v => by simp
    have i4 : (e'.symm : (Fin m → F) →ₗ[F] (Fin m → F)) ∘ₗ (e' : (Fin m → F) →ₗ[F] (Fin m → F))
        = LinearMap.id := LinearMap.ext fun v => by simp
    have j1 := congrArg LinearMap.toMatrix' i1
    have j2 := congrArg LinearMap.toMatrix' i2
    have j3 := congrArg LinearMap.toMatrix' i3
    have j4 := congrArg LinearMap.toMatrix' i4
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at j1 j2 j3 j4
    refine ⟨⟨_, _, j4, j3⟩, ⟨_, _, j1, j2⟩, ?_⟩
    rw [h2, Matrix.mul_assoc]
    rfl
