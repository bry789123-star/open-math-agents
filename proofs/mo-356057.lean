import OMAStatements.S_mo_356057

open CategoryTheory

theorem OMA.skeletal_equiv_iso {C : Type*} [Category* C] {D : Type*} [Category* D]
    (hC : Skeletal C) (hD : Skeletal D) (F : C ≌ D) :
    ∃ G : D ⥤ C, F.functor ⋙ G = 𝟭 C ∧ G ⋙ F.functor = 𝟭 D := by
  have hε : ∀ d : D, F.functor.obj (F.inverse.obj d) = d := fun d => hD ⟨F.counitIso.app d⟩
  have hη : ∀ c : C, F.inverse.obj (F.functor.obj c) = c :=
    fun c => hC ⟨(F.unitIso.app c).symm⟩
  let hF := F.fullyFaithfulFunctor
  let G : D ⥤ C :=
    { obj := fun d => F.inverse.obj d
      map := fun {d d'} g => hF.preimage (eqToHom (hε d) ≫ g ≫ eqToHom (hε d').symm)
      map_id := by
        intro d
        apply hF.map_injective
        simp
      map_comp := by
        intro a b c f g
        apply hF.map_injective
        simp }
  refine ⟨G, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext hη ?_
    intro X Y f
    apply hF.map_injective
    simp [G, eqToHom_map]
  · refine CategoryTheory.Functor.ext hε ?_
    intro X Y f
    simp [G]

theorem OMA.solution : type_of% @OMA.S_mo_356057.main := by
  refine ⟨?_, ?_⟩
  · intro C _
    exact ⟨(skeletonEquivalence C).symm⟩
  · intro C _ D _ hC hD F
    exact OMA.skeletal_equiv_iso hC hD F
