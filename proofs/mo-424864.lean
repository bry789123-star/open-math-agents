import OMAStatements.S_mo_424864

theorem OMA.aux_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (i j : Fin n) :
    (σ.permMatrix ℂ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  rw [show σ.permMatrix ℂ = σ.toPEquiv.toMatrix from rfl, PEquiv.toMatrix_toPEquiv_mul]
  by_cases h : σ i = j
  · simp [h]
  · simp [h]

theorem OMA.aux_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (d e : Fin n → ℂ) :
    (σ.permMatrix ℂ * Matrix.diagonal d) * (τ.permMatrix ℂ * Matrix.diagonal e)
      = (τ * σ).permMatrix ℂ * Matrix.diagonal (fun j => d (τ.symm j) * e j) := by
  ext i j
  have hL : ((σ.permMatrix ℂ * Matrix.diagonal d) * (τ.permMatrix ℂ * Matrix.diagonal e)) i j
      = ∑ k, (σ.permMatrix ℂ * Matrix.diagonal d) i k
          * (τ.permMatrix ℂ * Matrix.diagonal e) k j := Matrix.mul_apply
  rw [hL]
  simp only [OMA.aux_entry]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = j
    · subst h
      simp
    · simp [h]
  · intro k _ hk
    have hk' : ¬ σ i = k := fun h => hk h.symm
    simp [hk']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem OMA.aux_star {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    star (σ.permMatrix ℂ * Matrix.diagonal d)
      = (σ⁻¹).permMatrix ℂ * Matrix.diagonal (fun j => star (d (σ j))) := by
  ext i j
  rw [Matrix.star_apply, OMA.aux_entry, OMA.aux_entry]
  by_cases h : σ j = i
  · subst h
    simp
  · have h' : ¬ σ⁻¹ i = j := by
      intro h2
      apply h
      rw [← h2]
      simp
    rw [if_neg h, if_neg h', star_zero]

theorem OMA.aux_unit {m : ℕ} (hm : 1 ≤ m) (z : ℂ) (hz : z ^ m = 1) : z * star z = 1 := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have h2 := Complex.mul_conj' z
  rw [h1] at h2
  simpa using h2

theorem OMA.aux_card {n : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (hmem : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, U ∈ H ↔ (U : Matrix (Fin n) (Fin n) ℂ) ∈ S)
    (hunit : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Nat.card H = S.ncard := by
  have h1 : (Subtype.val '' (H : Set (Matrix.unitaryGroup (Fin n) ℂ))) = S := by
    ext U
    constructor
    · rintro ⟨V, hV, rfl⟩
      exact (hmem V).1 hV
    · intro hU
      exact ⟨⟨U, hunit U hU⟩, (hmem _).2 hU, rfl⟩
  rw [← h1, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Nat.card_coe_set_eq (H : Set (Matrix.unitaryGroup (Fin n) ℂ))

theorem OMA.solution : type_of% @OMA.S_mo_424864.main := by
  intro m n hm hn
  classical
  have hm0 : m ≠ 0 := by omega
  have hM : ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ OMA.S_mo_424864.M m n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
        (∀ i, d i ^ m = 1) ∧ U = σ.permMatrix ℂ * Matrix.diagonal d := fun U => Iff.rfl
  -- every element of `M m n` is unitary
  have hunit : ∀ U ∈ OMA.S_mo_424864.M m n, U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    intro U hU
    obtain ⟨σ, d, hd, rfl⟩ := (hM U).1 hU
    rw [Matrix.mem_unitaryGroup_iff, OMA.aux_star, OMA.aux_mul]
    have hfun : (fun j => d ((σ⁻¹).symm j) * star (d (σ j))) = fun _ => (1 : ℂ) := by
      funext j
      exact OMA.aux_unit hm (d (σ j)) (hd (σ j))
    show (σ⁻¹ * σ).permMatrix ℂ
      * Matrix.diagonal (fun j => d ((σ⁻¹).symm j) * star (d (σ j))) = 1
    rw [hfun, inv_mul_cancel, Matrix.permMatrix_one, Matrix.diagonal_one, one_mul]
  -- the subgroup
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ),
      ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        U ∈ H ↔ (U : Matrix (Fin n) (Fin n) ℂ) ∈ OMA.S_mo_424864.M m n := by
    refine ⟨{ carrier := {U | (U : Matrix (Fin n) (Fin n) ℂ) ∈ OMA.S_mo_424864.M m n}
              mul_mem' := ?_
              one_mem' := ?_
              inv_mem' := ?_ }, fun U => Iff.rfl⟩
    · intro U V hU hV
      obtain ⟨σ, d, hd, hU⟩ := (hM _).1 hU
      obtain ⟨τ, e, he, hV⟩ := (hM _).1 hV
      show ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ∈ OMA.S_mo_424864.M m n
      refine (hM _).2 ⟨τ * σ, fun j => d (τ.symm j) * e j, ?_, ?_⟩
      · intro i
        show (d (τ.symm i) * e i) ^ m = 1
        rw [mul_pow, hd, he, one_mul]
      · show (U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ) = _
        rw [hU, hV, OMA.aux_mul]
    · show ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ∈ OMA.S_mo_424864.M m n
      refine (hM _).2 ⟨1, fun _ => 1, fun _ => one_pow m, ?_⟩
      show (1 : Matrix (Fin n) (Fin n) ℂ) = _
      rw [Matrix.permMatrix_one, Matrix.diagonal_one, one_mul]
    · intro U hU
      obtain ⟨σ, d, hd, hU⟩ := (hM _).1 hU
      show ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ∈ OMA.S_mo_424864.M m n
      refine (hM _).2 ⟨σ⁻¹, fun j => star (d (σ j)), ?_, ?_⟩
      · intro i
        show star (d (σ i)) ^ m = 1
        rw [← star_pow, hd, star_one]
      · show star (U : Matrix (Fin n) (Fin n) ℂ) = _
        rw [hU, OMA.aux_star]
  refine ⟨H, hH, hunit, ?_⟩
  -- counting
  rw [OMA.aux_card H (OMA.S_mo_424864.M m n) hH hunit]
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin n → ℂ),
      D = Fintype.piFinset (fun _ : Fin n => Polynomial.nthRootsFinset m (1 : ℂ)) := ⟨_, rfl⟩
  have hD : ∀ d : Fin n → ℂ, d ∈ D ↔ ∀ i, d i ^ m = 1 := by
    intro d
    rw [hDdef, Fintype.mem_piFinset]
    constructor
    · intro h i
      exact (Polynomial.mem_nthRootsFinset (by omega) (1 : ℂ)).1 (h i)
    · intro h i
      exact (Polynomial.mem_nthRootsFinset (by omega) (1 : ℂ)).2 (h i)
  have hDcard : D.card = m ^ n := by
    have h1 : (Polynomial.nthRootsFinset m (1 : ℂ)).card = m :=
      (Complex.isPrimitiveRoot_exp m hm0).card_nthRootsFinset
    rw [hDdef, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  have hMeq : OMA.S_mo_424864.M m n
      = ((Finset.image (fun p : Equiv.Perm (Fin n) × (Fin n → ℂ) =>
          p.1.permMatrix ℂ * Matrix.diagonal p.2) (Finset.univ ×ˢ D) :
            Finset (Matrix (Fin n) (Fin n) ℂ)) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    ext U
    rw [hM, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨σ, d, hd, rfl⟩
      exact ⟨(σ, d), Finset.mem_product.2 ⟨Finset.mem_univ _, (hD d).2 hd⟩, rfl⟩
    · rintro ⟨⟨σ, d⟩, hp, rfl⟩
      exact ⟨σ, d, (hD d).1 (Finset.mem_product.1 hp).2, rfl⟩
  have hinj : Set.InjOn (fun p : Equiv.Perm (Fin n) × (Fin n → ℂ) =>
      p.1.permMatrix ℂ * Matrix.diagonal p.2)
      ((Finset.univ ×ˢ D : Finset (Equiv.Perm (Fin n) × (Fin n → ℂ))) :
        Set (Equiv.Perm (Fin n) × (Fin n → ℂ))) := by
    rintro ⟨σ, d⟩ hp ⟨τ, e⟩ hq heq
    have heq' : σ.permMatrix ℂ * Matrix.diagonal d = τ.permMatrix ℂ * Matrix.diagonal e := heq
    have hd : ∀ i, d i ^ m = 1 := (hD d).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).2
    have hd0 : ∀ i, d i ≠ 0 := by
      intro i h0
      have h := hd i
      rw [h0, zero_pow hm0] at h
      exact zero_ne_one h
    have hentry : ∀ i j, (if σ i = j then d j else 0) = (if τ i = j then e j else 0) := by
      intro i j
      have h := congrFun (congrFun heq' i) j
      rw [OMA.aux_entry, OMA.aux_entry] at h
      exact h
    have hστ : σ = τ := by
      refine Equiv.ext (fun i => ?_)
      by_contra hne
      have hne' : ¬ τ i = σ i := fun h => hne h.symm
      have h := hentry i (σ i)
      rw [if_pos rfl, if_neg hne'] at h
      exact hd0 _ h
    subst hστ
    have hde : d = e := by
      funext j
      have h := hentry (σ.symm j) j
      rw [if_pos (σ.apply_symm_apply j), if_pos (σ.apply_symm_apply j)] at h
      exact h
    rw [hde]
  rw [hMeq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hDcard]
