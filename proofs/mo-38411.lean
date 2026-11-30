import OMAStatements.S_mo_38411

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  intro k n hn
  classical
  have hn0 : n ≠ 0 := hn.ne'
  -- the divisors with `lam = 1` are exactly the products of the `k`-subsets of `primeFactors n`
  have key : (n.divisors.filter (fun d => OMA.S_mo_38411.lam k d = 1)) =
      (n.primeFactors.powersetCard k).image (fun s => ∏ p ∈ s, p) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨⟨hd, _⟩, hl⟩
      unfold OMA.S_mo_38411.lam at hl
      split_ifs at hl with h
      obtain ⟨s, hs, hp, rfl⟩ := h
      refine ⟨s, ⟨?_, hs⟩, rfl⟩
      intro p hps
      rw [Nat.mem_primeFactors]
      exact ⟨hp p hps, (Finset.dvd_prod_of_mem _ hps).trans hd, hn0⟩
    · rintro ⟨s, ⟨hsub, hs⟩, rfl⟩
      refine ⟨⟨?_, hn0⟩, ?_⟩
      · exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
      · unfold OMA.S_mo_38411.lam
        rw [if_pos]
        exact ⟨s, hs, fun p hp => Nat.prime_of_mem_primeFactors (hsub hp), rfl⟩
  have hsum : ∑ d ∈ n.divisors, OMA.S_mo_38411.lam k d
      = (n.divisors.filter (fun d => OMA.S_mo_38411.lam k d = 1)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h01 : OMA.S_mo_38411.lam k d = 0 ∨ OMA.S_mo_38411.lam k d = 1 := by
      unfold OMA.S_mo_38411.lam
      split_ifs <;> simp
    rcases h01 with h | h <;> simp [h]
  rw [hsum, key, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro s hs t ht hst
  have hs' := (mem_powersetCard.mp hs).1
  have ht' := (mem_powersetCard.mp ht).1
  have h1 := Nat.primeFactors_prod (s := s) fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
  have h2 := Nat.primeFactors_prod (s := t) fun p hp => Nat.prime_of_mem_primeFactors (ht' hp)
  simp only at hst
  rw [← h1, ← h2, hst]
