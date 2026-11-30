import OMAStatements.S_mo_369751

theorem OMA.aux_coprime_mo_369751 (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ T, p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes (hS p hp) (hT q hq)).mpr
    (fun h => Finset.disjoint_left.mp hd hp (h ▸ hq))

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hUp : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hVp : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have e1 : U \ (U ∩ V) = U \ V := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : V \ (U ∩ V) = V \ U := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hx : ∏ p ∈ U, p = (∏ p ∈ U \ V, p) * ∏ p ∈ U ∩ V, p := by
    have h := Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.inter_subset_left : U ∩ V ⊆ U)
    rw [e1] at h
    exact h.symm
  have hy : ∏ p ∈ V, p = (∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p := by
    have h := Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.inter_subset_right : U ∩ V ⊆ V)
    rw [e2] at h
    exact h.symm
  have hg : 0 < ∏ p ∈ U ∩ V, p :=
    Finset.prod_pos fun p hp => (hUp p (Finset.mem_inter.mp hp).1).pos
  have hdisj : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hcop : Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) :=
    OMA.aux_coprime_mo_369751 _ _ (fun p hp => hUp p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => hVp p (Finset.mem_sdiff.mp hp).1) hdisj
  have hgcd : Nat.gcd ((∏ p ∈ U \ V, p) * ∏ p ∈ U ∩ V, p)
      ((∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p) = ∏ p ∈ U ∩ V, p := by
    rw [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, one_mul]
  have hsd : ∏ p ∈ symmDiff U V, p = (∏ p ∈ U \ V, p) * ∏ p ∈ V \ U, p := by
    have hs : symmDiff U V = (U \ V) ∪ (V \ U) := by
      ext p
      simp [Finset.mem_symmDiff]
    rw [hs]
    exact Finset.prod_union hdisj
  rw [hx, hy, hgcd, hsd]
  refine ⟨?_, rfl⟩
  have hr : (∏ p ∈ U \ V, p) * (∏ p ∈ U ∩ V, p) * ((∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p) =
      (∏ p ∈ U \ V, p) * (∏ p ∈ V \ U, p) * (∏ p ∈ U ∩ V, p) ^ 2 := by
    ring
  rw [hr]
  exact (Nat.mul_div_cancel _ (pow_pos hg 2)).symm
