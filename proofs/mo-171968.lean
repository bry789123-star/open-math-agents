import OMAStatements.S_mo_171968

theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  intro k S _ z hz X hX hgen
  classical
  -- `z` is a two-sided zero
  have hzl : ∀ v : S, z * v = z := by
    intro v
    have h1 : z * (z * z) * v = z := hz z (z * z) v
    have h2 : z * (z * z) = z := by
      rw [← mul_assoc]
      exact hz z z z
    rw [h2] at h1
    exact h1
  have hzr : ∀ v : S, v * z = z := by
    intro v
    have h1 : v * (z * z * z) = z := by
      rw [← mul_assoc]
      exact hz v (z * z) z
    rw [hz z z z] at h1
    exact h1
  -- every element is a generator, a product of two generators, or `z`
  have hall : ∀ s : S, s ∈ X ∨ (∃ a ∈ X, ∃ b ∈ X, a * b = s) ∨ s = z := by
    intro s
    have hs : s ∈ Subsemigroup.closure (X : Set S) := by
      rw [hgen]
      exact Subsemigroup.mem_top s
    induction hs using Subsemigroup.closure_induction with
    | mem x hx => exact Or.inl (Finset.mem_coe.mp hx)
    | mul x y _ _ ihx ihy =>
      rcases ihx with hx | ⟨a, ha, b, hb, hab⟩ | hxz
      · rcases ihy with hy | ⟨c, hc, d, hd, hcd⟩ | hyz
        · exact Or.inr (Or.inl ⟨x, hx, y, hy, rfl⟩)
        · refine Or.inr (Or.inr ?_)
          rw [← hcd, ← mul_assoc]
          exact hz x c d
        · refine Or.inr (Or.inr ?_)
          rw [hyz]
          exact hzr x
      · refine Or.inr (Or.inr ?_)
        rw [← hab]
        exact hz a b y
      · refine Or.inr (Or.inr ?_)
        rw [hxz]
        exact hzl y
  have hsub : ∀ s : S, s ∈ (X ∪ Finset.image₂ (fun a b => a * b) X X ∪ {z} : Finset S) := by
    intro s
    rcases hall s with h | ⟨a, ha, b, hb, hab⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image₂.2 ⟨a, ha, b, hb, hab⟩))
    · rw [h]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hfin : Finite S := @Finite.of_fintype S ⟨_, hsub⟩
  refine ⟨hfin, ?_⟩
  let _inst : Fintype S := Fintype.ofFinite S
  have hcard : Nat.card S
      ≤ (X ∪ Finset.image₂ (fun a b => a * b) X X ∪ {z} : Finset S).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card (fun s _ => hsub s)
  have h1 : (X ∪ Finset.image₂ (fun a b => a * b) X X ∪ {z} : Finset S).card
      ≤ (X ∪ Finset.image₂ (fun a b => a * b) X X).card + ({z} : Finset S).card :=
    Finset.card_union_le _ _
  have h2 : (X ∪ Finset.image₂ (fun a b => a * b) X X).card
      ≤ X.card + (Finset.image₂ (fun a b => a * b) X X).card := Finset.card_union_le _ _
  have h3 : (Finset.image₂ (fun a b => a * b) X X).card ≤ X.card * X.card :=
    Finset.card_image₂_le _ _ _
  have h4 : X.card * X.card ≤ k * k := Nat.mul_le_mul hX hX
  have h5 : ({z} : Finset S).card = 1 := Finset.card_singleton z
  have h6 : k ^ 2 = k * k := pow_two k
  omega
