import OMAStatements.S_mo_108612

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  apply Set.Finite.subset (Set.finite_Iic (n * (n + 1).factorial))
  intro x hx
  change x.totient = n at hx
  change x ≤ n * (n + 1).factorial
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact Nat.zero_le _
  have hnpos : 0 < n := by
    rw [← hx]
    exact Nat.totient_pos.mpr hxpos
  have hsub : x.primeFactors ⊆ Finset.Ico 1 (n + 1 + 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h1 : p.totient ∣ x.totient := Nat.totient_dvd_of_dvd hpd
    rw [Nat.totient_prime hpp, hx] at h1
    have h2 := Nat.le_of_dvd hnpos h1
    have h3 := hpp.two_le
    simp only [Finset.mem_Ico]
    omega
  have hprod : ∏ p ∈ x.primeFactors, p ≤ (n + 1).factorial := by
    calc ∏ p ∈ x.primeFactors, p ≤ ∏ p ∈ Finset.Ico 1 (n + 1 + 1), p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub
            (fun p hp _ => (Finset.mem_Ico.mp hp).1)
      _ = (n + 1).factorial := Finset.prod_Ico_id_eq_factorial (n + 1)
  have key := Nat.totient_mul_prod_primeFactors x
  have hone : 1 ≤ ∏ p ∈ x.primeFactors, (p - 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have h3 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * ∏ p ∈ x.primeFactors, (p - 1) := Nat.mul_le_mul_left x hone
    _ = x.totient * ∏ p ∈ x.primeFactors, p := key.symm
    _ ≤ n * (n + 1).factorial := by
        rw [hx]
        exact Nat.mul_le_mul_left n hprod
