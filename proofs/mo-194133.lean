import OMAStatements.S_mo_194133

open OMA.S_mo_194133

namespace OMA.Sol194133

lemma trace_inter {X : Type} (T S : Set X) (P : Set (Set X)) :
    trace (T ∩ S) P = trace T (trace S P) := by
  ext A
  simp only [trace, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨R, hR, rfl⟩, hne⟩
    refine ⟨⟨S ∩ R, ⟨⟨R, hR, rfl⟩, ?_⟩, by rw [Set.inter_assoc]⟩, hne⟩
    intro h
    apply hne
    rw [Set.inter_assoc, h, Set.inter_empty]
  · rintro ⟨⟨B, ⟨⟨R, hR, rfl⟩, _⟩, rfl⟩, hne⟩
    exact ⟨⟨R, hR, by rw [Set.inter_assoc]⟩, hne⟩

lemma trace_meet {X : Type} (S : Set X) (P Q : Set (Set X)) :
    trace S (meet P Q) = meet (trace S P) (trace S Q) := by
  ext A
  simp only [trace, meet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨B, ⟨⟨R, hR, R', hR', rfl⟩, _⟩, rfl⟩, hne⟩
    refine ⟨⟨S ∩ R, ⟨⟨R, hR, rfl⟩, ?_⟩, S ∩ R', ⟨⟨R', hR', rfl⟩, ?_⟩,
      Set.inter_inter_distrib_left S R R'⟩, hne⟩
    · intro h
      apply hne
      rw [Set.eq_empty_iff_forall_notMem] at h ⊢
      intro x hx
      exact h x ⟨hx.1, hx.2.1⟩
    · intro h
      apply hne
      rw [Set.eq_empty_iff_forall_notMem] at h ⊢
      intro x hx
      exact h x ⟨hx.1, hx.2.2⟩
  · rintro ⟨⟨B1, ⟨⟨R, hR, rfl⟩, _⟩, B2, ⟨⟨R', hR', rfl⟩, _⟩, rfl⟩, hne⟩
    refine ⟨⟨R ∩ R', ⟨⟨R, hR, R', hR', rfl⟩, ?_⟩, (Set.inter_inter_distrib_left S R R').symm⟩,
      hne⟩
    intro h
    apply hne
    rw [Set.eq_empty_iff_forall_notMem] at h ⊢
    intro x hx
    exact h x ⟨hx.1.2, hx.2.2⟩

lemma restrict {X : Type} {S : Set X} {P Q : Set (Set X)} (T : Set X)
    (h : trace S P = trace S Q) : trace (T ∩ S) P = trace (T ∩ S) Q := by
  rw [trace_inter, trace_inter, h]

end OMA.Sol194133

open OMA.Sol194133 in
theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  refine ⟨fun P _ => ⟨Set.univ, Filter.univ_mem, rfl⟩,
    fun P Q _ _ ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩, ?_, ?_⟩
  · rintro P Q R - - - ⟨S1, h1, e1⟩ ⟨S2, h2, e2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem h1 h2, ?_⟩
    have a := restrict S2 e1
    have b := restrict S1 e2
    rw [Set.inter_comm] at a
    exact a.trans b
  · rintro P Q P' Q' - - - - ⟨S1, h1, e1⟩ ⟨S2, h2, e2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem h1 h2, ?_⟩
    have a := restrict S2 e1
    have b := restrict S1 e2
    rw [Set.inter_comm] at a
    rw [trace_meet, trace_meet, a, b]
