import OMAStatements.S_mo_360388

lemma mo360388_den_sum_dvd (s : Finset ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

lemma mo360388_key (p : ℕ) (hp : p.Prime) (h2 : 2 < p) : p ∣ (bernoulli (p - 1)).den := by
  obtain ⟨k, hk⟩ := hp.even_sub_one (by omega)
  have hk2 : p - 1 = 2 * k := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set s := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : p ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp, by rw [hk2]⟩
  rw [← Finset.add_sum_erase s _ hps] at hz
  set T := ∑ q ∈ s.erase p, (1 : ℚ) / q with hT
  rw [← hk2] at hz
  have h1p : (1 : ℚ) / p = z - bernoulli (p - 1) - T := by linarith
  have hpden : ((1 : ℚ) / p).den = p := by
    rw [one_div, Rat.inv_natCast_den_of_pos hp.pos]
  have hzd : ((z : ℚ) - bernoulli (p - 1)).den ∣ (bernoulli (p - 1)).den := by
    have h := Rat.sub_den_dvd (z : ℚ) (bernoulli (p - 1))
    simpa using h
  have hdvd : p ∣ (bernoulli (p - 1)).den * T.den := by
    have h := Rat.sub_den_dvd ((z : ℚ) - bernoulli (p - 1)) T
    rw [← h1p, hpden] at h
    exact h.trans (Nat.mul_dvd_mul_right hzd _)
  rcases (Nat.Prime.prime hp).dvd_mul.mp hdvd with h | h
  · exact h
  · exfalso
    have hTd := mo360388_den_sum_dvd (s.erase p) (fun q => (1 : ℚ) / q)
    have h' := h.trans hTd
    obtain ⟨q, hq, hpq⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff _).mp h'
    have hq' := Finset.mem_erase.mp hq
    have hqs := Finset.mem_filter.mp hq'.2
    rw [one_div, Rat.inv_natCast_den_of_pos hqs.2.1.pos] at hpq
    exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hp hqs.2.1).mp hpq).symm

theorem OMA.solution : type_of% @OMA.S_mo_360388.main := by
  intro p hp h2
  have hkey := mo360388_key p hp h2
  have hkeyZ : (p : ℤ) ∣ ((bernoulli (p - 1)).den : ℤ) := Int.natCast_dvd_natCast.mpr hkey
  refine ⟨?_, ?_⟩
  · intro hnum
    simp only [OMA.S_mo_360388.coeff] at hnum
    have hn : p ∣ (bernoulli (p - 1)).num.natAbs := Int.natCast_dvd.mp hnum
    have hcop := (bernoulli (p - 1)).reduced
    have h1 : p ∣ Nat.gcd (bernoulli (p - 1)).num.natAbs (bernoulli (p - 1)).den :=
      Nat.dvd_gcd hn hkey
    rw [hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [OMA.S_mo_360388.coeff, if_neg hn0]
    apply Dvd.dvd.neg_right
    apply Dvd.dvd.mul_right
    exact Dvd.dvd.mul_left hkeyZ _
