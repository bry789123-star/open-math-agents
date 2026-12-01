import OMAStatements.S_mo_379228

open BoundedContinuousFunction

-- indicator function of a decidable predicate on the integers, as a bounded function
def bIndMo379228 (p : ℤ → Prop) [DecidablePred p] : BoundedContinuousFunction ℤ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun x => if p x then (1 : ℝ) else 0) 1 (by
    intro x y
    split_ifs <;> simp [Real.dist_eq])

theorem bIndMo379228_apply (p : ℤ → Prop) [DecidablePred p] (x : ℤ) :
    bIndMo379228 p x = if p x then 1 else 0 := rfl

theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  intro L hpos hshift h1
  have hδ : ∀ a : ℤ, L (bIndMo379228 (fun x => x = a)) = L (bIndMo379228 (fun x => x = 0)) := by
    intro a
    apply hshift (bIndMo379228 (fun x => x = 0)) (bIndMo379228 (fun x => x = a)) (-a)
    intro x
    simp only [bIndMo379228_apply]
    have : (x = a) ↔ (x + -a = 0) := by omega
    simp only [this]
  set c := L (bIndMo379228 (fun x => x = 0)) with hc
  have hc0 : 0 ≤ c := hpos _ (by
    intro x
    rw [bIndMo379228_apply]
    split_ifs <;> norm_num)
  have hn : ∀ n : ℕ, (n : ℝ) * c ≤ 1 := by
    intro n
    have hle : 0 ≤ L (1 - ∑ i ∈ Finset.range n, bIndMo379228 (fun x => x = (i : ℤ))) := by
      apply hpos
      intro x
      rw [coe_sub, coe_one, Pi.sub_apply, Pi.one_apply, BoundedContinuousFunction.sum_apply]
      simp only [bIndMo379228_apply]
      rw [Finset.sum_boole]
      have hcard : (Finset.filter (fun i : ℕ => x = (i : ℤ)) (Finset.range n)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        omega
      have : ((Finset.filter (fun i : ℕ => x = (i : ℤ)) (Finset.range n)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      linarith
    rw [map_sub, map_sum, h1] at hle
    simp only [hδ] at hle
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith
  have hc_eq : c = 0 := by
    by_contra hne
    have hpos' : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / c)
    have h2 := hn n
    rw [div_lt_iff₀ hpos'] at hn'
    linarith
  constructor
  · intro e he
    have hodd : L (1 - e) = L e := by
      apply hshift e (1 - e) 1
      intro x
      rw [coe_sub, coe_one, Pi.sub_apply, Pi.one_apply, he, he]
      by_cases h : Even x
      · have h' : ¬ Even (x + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
        simp [h, h']
      · have h' : Even (x + 1) := by rw [Int.even_add_one]; exact h
        simp [h, h']
    rw [map_sub, h1] at hodd
    linarith
  · intro S e he
    have hsum : e = ∑ s ∈ S, bIndMo379228 (fun x => x = s) := by
      ext x
      rw [he, BoundedContinuousFunction.sum_apply]
      simp only [bIndMo379228_apply]
      rw [Finset.sum_ite_eq]
    rw [hsum, map_sum]
    simp only [hδ]
    rw [hc_eq]
    simp
