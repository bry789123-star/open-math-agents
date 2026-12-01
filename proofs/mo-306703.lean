import OMAStatements.S_mo_306703

theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  have hai : AffineIndependent ℝ ![A, B, C] := affineIndependent_iff_not_collinear_set.mpr h
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hai⟩
  have hAB : A ≠ B := by
    intro hab
    apply h
    have he : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hab]
      tauto
    rw [he]
    exact collinear_pair ℝ A C
  refine ⟨s.circumsphere, ⟨s.mem_circumsphere 0, s.mem_circumsphere 1, s.mem_circumsphere 2⟩, ?_⟩
  rintro S ⟨hA, hB, hC⟩
  by_contra hne
  have := EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (finrank_euclideanSpace_fin) hne hAB hA hB hC
    (s.mem_circumsphere 0) (s.mem_circumsphere 1) (s.mem_circumsphere 2)
  apply h
  rcases this with hCA | hCB
  · have he : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hCA]
      tauto
    rw [he]
    exact collinear_pair ℝ A B
  · have he : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hCB]
      tauto
    rw [he]
    exact collinear_pair ℝ A B
