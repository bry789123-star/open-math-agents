import OMAStatements.S_mo_20135

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  intro V G g
  rw [SimpleGraph.le_egirth]
  constructor
  · intro h s hs v c hc
    have hinj : Function.Injective
        (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom :=
      (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective
    have h1 := h _ _ (hc.map hinj)
    rw [SimpleGraph.Walk.length_map] at h1
    have h1' : g ≤ c.length := by exact_mod_cast h1
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have h2 := hnd.length_le_card
    have h3 : c.support.tail.length = c.length := by
      have := c.length_support
      rw [List.length_tail]
      omega
    have h4 : Fintype.card (↥(s : Set V)) = s.card := by simp
    omega
  · intro h a w hw
    by_contra hlt
    have hlt' : w.length < g := by
      have : (w.length : ℕ∞) < (g : ℕ∞) := lt_of_not_ge hlt
      exact_mod_cast this
    classical
    have hlen : w.support.tail.length = w.length := by
      have := w.length_support
      rw [List.length_tail]
      omega
    have hcard : (w.support.tail.toFinset).card ≤ w.length := by
      have := List.toFinset_card_le w.support.tail
      omega
    have hac := h w.support.tail.toFinset (by omega)
    have hmem : ∀ x ∈ w.support, x ∈ ((w.support.tail.toFinset : Finset V) : Set V) := by
      intro x hx
      rw [← w.cons_tail_support, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using SimpleGraph.Walk.end_mem_tail_support hw.not_nil
      · simpa using hx
    apply hac (w.induce _ hmem)
    have hinj : Function.Injective
        (SimpleGraph.Embedding.induce (G := G)
          ((w.support.tail.toFinset : Finset V) : Set V)).toHom :=
      (SimpleGraph.Embedding.induce (G := G) _).injective
    rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective hinj, SimpleGraph.Walk.map_induce]
    exact hw
