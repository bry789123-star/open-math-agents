import OMAStatements.S_mo_81919

open OMA.S_mo_81919

def OMA_L (u v : ℤ × ℤ) : ℕ := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

def OMA_f (v : ℤ × ℤ) (n : ℕ) (x : ℕ × ℕ) : ℤ × ℤ :=
  if x.2 = 0 then (v.1 + ((n : ℤ) - (x.1 : ℤ)), v.2 + (x.1 : ℤ))
  else if x.2 = 1 then (v.1 - (x.1 : ℤ), v.2 + ((n : ℤ) - (x.1 : ℤ)))
  else if x.2 = 2 then (v.1 - ((n : ℤ) - (x.1 : ℤ)), v.2 - (x.1 : ℤ))
  else (v.1 + (x.1 : ℤ), v.2 - ((n : ℤ) - (x.1 : ℤ)))

theorem OMA_adj (u v : ℤ × ℤ) : grid.Adj u v ↔ OMA_L u v = 1 := by
  unfold grid OMA_L
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp at h

theorem OMA_lower : ∀ (u v : ℤ × ℤ) (p : grid.Walk u v), OMA_L u v ≤ p.length := by
  intro u v p
  induction p with
  | nil => simp [OMA_L]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := (OMA_adj _ _).1 h
    unfold OMA_L at *
    omega

theorem OMA_step (k : ℕ) (u v w : ℤ × ℤ)
    (ih : ∀ u v : ℤ × ℤ, OMA_L u v = k → ∃ p : grid.Walk u v, p.length = k)
    (h1 : OMA_L u w = 1) (h2 : OMA_L w v = k) : ∃ p : grid.Walk u v, p.length = k + 1 := by
  obtain ⟨p, hp⟩ := ih w v h2
  exact ⟨SimpleGraph.Walk.cons ((OMA_adj _ _).2 h1) p, by
    rw [SimpleGraph.Walk.length_cons, hp]⟩

theorem OMA_upper : ∀ (k : ℕ) (u v : ℤ × ℤ), OMA_L u v = k →
    ∃ p : grid.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have huv : u = v := by
      unfold OMA_L at h
      apply Prod.ext <;> omega
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    unfold OMA_L at h
    by_cases h1 : u.1 = v.1
    · by_cases h2 : u.2 < v.2
      · exact OMA_step k u v (u.1, u.2 + 1) ih (by unfold OMA_L; dsimp only; omega)
          (by unfold OMA_L; dsimp only; omega)
      · exact OMA_step k u v (u.1, u.2 - 1) ih (by unfold OMA_L; dsimp only; omega)
          (by unfold OMA_L; dsimp only; omega)
    · by_cases h2 : u.1 < v.1
      · exact OMA_step k u v (u.1 + 1, u.2) ih (by unfold OMA_L; dsimp only; omega)
          (by unfold OMA_L; dsimp only; omega)
      · exact OMA_step k u v (u.1 - 1, u.2) ih (by unfold OMA_L; dsimp only; omega)
          (by unfold OMA_L; dsimp only; omega)

theorem OMA_dist (u v : ℤ × ℤ) : grid.dist u v = OMA_L u v := by
  obtain ⟨p, hp⟩ := OMA_upper _ u v rfl
  apply le_antisymm
  · rw [← hp]
    exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (p.reachable).exists_walk_length_eq_dist
    rw [← hq]
    exact OMA_lower u v q

theorem OMA_count (v : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) :
    {w : ℤ × ℤ | OMA_L v w = n}.ncard = 4 * n := by
  have hset : {w : ℤ × ℤ | OMA_L v w = n} =
      ↑((Finset.range n ×ˢ Finset.range 4).image (OMA_f v n)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range]
    constructor
    · intro h
      unfold OMA_L at h
      by_cases ha : 0 < w.1 - v.1
      · by_cases hb : 0 ≤ w.2 - v.2
        · refine ⟨((w.2 - v.2).toNat, 0), ⟨by omega, by norm_num⟩, ?_⟩
          apply Prod.ext <;> norm_num [OMA_f] <;> omega
        · refine ⟨((w.1 - v.1).toNat, 3), ⟨by omega, by norm_num⟩, ?_⟩
          apply Prod.ext <;> norm_num [OMA_f] <;> omega
      · by_cases hb : 0 < w.2 - v.2
        · refine ⟨((v.1 - w.1).toNat, 1), ⟨by omega, by norm_num⟩, ?_⟩
          apply Prod.ext <;> norm_num [OMA_f] <;> omega
        · by_cases ha2 : w.1 - v.1 < 0
          · refine ⟨((v.2 - w.2).toNat, 2), ⟨by omega, by norm_num⟩, ?_⟩
            apply Prod.ext <;> norm_num [OMA_f] <;> omega
          · refine ⟨(0, 3), ⟨by omega, by norm_num⟩, ?_⟩
            apply Prod.ext <;> norm_num [OMA_f] <;> omega
    · rintro ⟨⟨i, s⟩, ⟨hi, hs⟩, rfl⟩
      interval_cases s <;> norm_num [OMA_f, OMA_L] <;> omega
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_range, Finset.card_range, mul_comm]
  rintro ⟨i, s⟩ hx ⟨j, t⟩ hy heq
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  obtain ⟨hi, hs⟩ := hx
  obtain ⟨hj, ht⟩ := hy
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  interval_cases s <;> interval_cases t <;> norm_num [OMA_f] at h1 h2 <;>
    first
      | (exfalso; omega)
      | (have hij : i = j := by omega
         rw [hij])

theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, inferInstance⟩
    intro u v
    obtain ⟨p, _⟩ := OMA_upper _ u v rfl
    exact p.reachable
  · intro v n hn
    simp only [OMA_dist]
    exact OMA_count v n hn
