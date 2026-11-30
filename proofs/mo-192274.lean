import OMAStatements.S_mo_192274

lemma OMA.lcm_replicate_one (k : ℕ) : (Multiset.replicate k (1 : ℕ)).lcm = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Multiset.replicate_succ, ih]

lemma OMA.lcm_filter_two_le (s : Multiset ℕ) (h : ∀ a ∈ s, 0 < a) :
    (s.filter (2 ≤ ·)).lcm = s.lcm := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha := h a (Multiset.mem_cons_self a s)
    by_cases h2 : 2 ≤ a
    · rw [Multiset.filter_cons_of_pos _ h2, Multiset.lcm_cons, Multiset.lcm_cons, ih']
    · have h1 : a = 1 := by omega
      subst h1
      rw [Multiset.filter_cons_of_neg _ h2, Multiset.lcm_cons, ih']
      simp

lemma OMA.landau_sets_eq (n : ℕ) :
    {k : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = k} =
      {k : ℕ | ∃ p : n.Partition, p.parts.lcm = k} := by
  ext k
  constructor
  · rintro ⟨σ, rfl⟩
    have hcard : σ.support.card ≤ n := by
      simpa using σ.support.card_le_univ
    refine ⟨⟨σ.cycleType + Multiset.replicate (n - σ.support.card) 1, ?_, ?_⟩, ?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact zero_lt_one.trans (Equiv.Perm.one_lt_of_mem_cycleType ha)
      · rw [Multiset.eq_of_mem_replicate ha]
        exact Nat.one_pos
    · rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul,
        mul_one]
      omega
    · show (σ.cycleType + Multiset.replicate (n - σ.support.card) 1).lcm = orderOf σ
      rw [Multiset.lcm_add, OMA.lcm_replicate_one, Equiv.Perm.lcm_cycleType]
      simp
  · rintro ⟨p, rfl⟩
    have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at hsplit
    have hm : (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card (Fin n) ∧
        ∀ a ∈ p.parts.filter (2 ≤ ·), 2 ≤ a := by
      refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
      rw [Fintype.card_fin]
      omega
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr hm
    refine ⟨g, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hg]
    exact OMA.lcm_filter_two_le p.parts (fun a ha => p.parts_pos ha)

theorem OMA.solution : type_of% @OMA.S_mo_192274.main := by
  intro n g
  rw [OMA.landau_sets_eq n]
