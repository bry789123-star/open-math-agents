import OMAStatements.S_mo_427230

open CategoryTheory Limits

theorem OMA.colimit_id_isTerminal_aux (C : Type*) [Category C] [HasColimit (𝟭 C)] :
    Nonempty (IsTerminal (colimit (𝟭 C))) := by
  have hL : colimit.ι (𝟭 C) (colimit (𝟭 C)) = 𝟙 (colimit (𝟭 C)) := by
    apply colimit.hom_ext
    intro j
    have h := colimit.w (𝟭 C) (colimit.ι (𝟭 C) j)
    simp only [Functor.id_map] at h
    rw [h, Category.comp_id]
    rfl
  refine ⟨IsTerminal.ofUniqueHom (fun Y => colimit.ι (𝟭 C) Y) ?_⟩
  intro Y m
  have h := colimit.w (𝟭 C) m
  simp only [Functor.id_map, hL] at h
  erw [Category.comp_id] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_427230.main := by
  intro C _
  refine ⟨⟨fun h => ?_, fun h => inferInstance⟩, fun {_} => OMA.colimit_id_isTerminal_aux C⟩
  obtain ⟨t⟩ := OMA.colimit_id_isTerminal_aux C
  exact t.hasTerminal
