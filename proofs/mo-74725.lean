import OMAStatements.S_mo_74725

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_74725.main := by
  intro X S f s x
  have hsurj : Function.Surjective ((f.fiberι s).stalkMap x) :=
    (f.fiberι s).stalkMap_surjective x
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨((f.fiberι s).residueFieldMap x).hom.injective, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := Scheme.residue_surjective _ x y
  obtain ⟨b, rfl⟩ := hsurj a
  refine ⟨X.residue _ b, ?_⟩
  have h := congrArg (fun g => g.hom b) (Scheme.residue_residueFieldMap (f.fiberι s) x)
  simpa using h
