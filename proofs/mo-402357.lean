import OMAStatements.S_mo_402357

lemma OMA.sum_divisors_zmod (m n : ℕ) (hn : 0 < n)
    (h1 : ∀ a b : ZMod m, a * b = (n : ZMod m) → a + b = 0)
    (h2 : ∀ a : ZMod m, a * a ≠ (n : ZMod m)) :
    ((∑ d ∈ n.divisors, d : ℕ) : ZMod m) = 0 := by
  rw [Nat.cast_sum]
  apply Finset.sum_involution (fun d _ => n / d)
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    apply h1
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  · intro d hd _ heq
    have hdvd := Nat.dvd_of_mem_divisors hd
    apply h2 (d : ZMod m)
    have h3 := Nat.mul_div_cancel' hdvd
    rw [heq] at h3
    rw [← Nat.cast_mul, h3]
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn.ne'⟩
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact Nat.div_div_self hdvd hn.ne'

theorem OMA.solution : type_of% @OMA.S_mo_402357.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp hperf
    have h := hperf.1
    rw [Nat.properDivisors_prime_pow hp, Finset.sum_map] at h
    have hlt : ∑ i ∈ Finset.range k, p ^ i < p ^ k :=
      Nat.geomSum_lt hp.two_le (fun i hi => Finset.mem_range.mp hi)
    simp only [Function.Embedding.coeFn_mk] at h
    omega
  · intro n hperf hmod
    have hn := hperf.2
    have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
    have hn3 : (n : ZMod 4) = 3 := by
      have := (ZMod.natCast_eq_natCast_iff n 3 4).mpr hmod
      simpa using this
    have hz := OMA.sum_divisors_zmod 4 n hn
      (by rw [hn3]; decide) (by rw [hn3]; decide)
    rw [hs] at hz
    push_cast at hz
    rw [hn3] at hz
    revert hz
    decide
  · intro n hperf hmod
    have hn := hperf.2
    have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
    have hn2 : (n : ZMod 3) = 2 := by
      have := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hmod
      simpa using this
    have hz := OMA.sum_divisors_zmod 3 n hn
      (by rw [hn2]; decide) (by rw [hn2]; decide)
    rw [hs] at hz
    push_cast at hz
    rw [hn2] at hz
    revert hz
    decide
