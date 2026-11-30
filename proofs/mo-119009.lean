import OMAStatements.S_mo_119009

open PowerSeries

theorem mo119009_sum_split3 (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 3), f i =
      f 0 + ∑ i ∈ Finset.range (m + 1), f (i + 1) + f (m + 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  ring

theorem mo119009_sum_Icc_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), f i = ∑ i ∈ Finset.range (m + 1), f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun i => f (i + 1)) (m + 1)).symm

theorem mo119009_aux_key (k : ℝ) (Q : ℕ → ℝ) (h1 : Q 1 = k / 2) (h2 : Q 2 = -k / 32)
    (hrec : ∀ m : ℕ, Q (m + 3) = -Q (m + 2) / (8 * ((m : ℝ) + 3)) -
      1 / (4 * k * ((m : ℝ) + 3)) *
        ∑ i ∈ Finset.range (m + 1),
          (Q (i + 1) + 4 * ((i : ℝ) + 2) * ((m : ℝ) + 2 - i) * Q (i + 2)) * Q (m + 2 - i))
    (s : PowerSeries ℝ) (hs0 : coeff 0 s = 0) (hs : ∀ n, coeff (n + 1) s = Q (n + 1)) :
    C (4 : ℝ) * X * (derivative ℝ s) ^ 2 + s ^ 2 = C (k ^ 2) * X := by
  have hs1 : coeff 1 s = Q 1 := hs 0
  have hs2 : coeff 2 s = Q 2 := hs 1
  have hD : ∀ n, coeff n (derivative ℝ s) = Q (n + 1) * ((n : ℝ) + 1) := by
    intro n
    rw [coeff_derivative, hs]
  have hA : ∀ M, coeff (M + 1) (C (4 : ℝ) * X * (derivative ℝ s) ^ 2) =
      4 * ∑ i ∈ Finset.range (M + 1),
        Q (i + 1) * ((i : ℝ) + 1) * (Q (M - i + 1) * (((M - i : ℕ) : ℝ) + 1)) := by
    intro M
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hD, hD]
  have hA0 : coeff 0 (C (4 : ℝ) * X * (derivative ℝ s) ^ 2) = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero]
  have hB : ∀ M, coeff M (s ^ 2) =
      ∑ i ∈ Finset.range (M + 1), coeff i s * coeff (M - i) s := by
    intro M
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hR : ∀ M, coeff M (C (k ^ 2) * X) = if M = 1 then k ^ 2 else 0 := by
    intro M
    rw [coeff_C_mul, coeff_X]
    split_ifs <;> simp
  by_cases hk : k = 0
  · have hQ : ∀ n, Q (n + 1) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | m
        · show Q 1 = 0
          rw [h1, hk]; simp
        · show Q 2 = 0
          rw [h2, hk]; simp
        · show Q (m + 3) = 0
          have e : Q (m + 2) = 0 := ih (m + 1) (by omega)
          rw [hrec m, e, hk]; simp
    have hsz : s = 0 := by
      ext n
      rcases n with _ | n
      · simpa using hs0
      · rw [hs, hQ]; simp
    rw [hsz, hk]; simp
  · ext M
    rcases M with _ | _ | _ | m
    · show coeff 0 (C (4 : ℝ) * X * (derivative ℝ s) ^ 2 + s ^ 2) = coeff 0 (C (k ^ 2) * X)
      rw [map_add, hA0, hB, hR]
      simp [hs0]
    · show coeff 1 (C (4 : ℝ) * X * (derivative ℝ s) ^ 2 + s ^ 2) = coeff 1 (C (k ^ 2) * X)
      have eA := hA 0
      have eB := hB 1
      rw [map_add, eA, eB, hR]
      simp [Finset.sum_range_succ, hs0, hs1, h1]
      ring
    · show coeff 2 (C (4 : ℝ) * X * (derivative ℝ s) ^ 2 + s ^ 2) = coeff 2 (C (k ^ 2) * X)
      have eA : coeff 2 (C (4 : ℝ) * X * (derivative ℝ s) ^ 2) = _ := hA 1
      have eB := hB 2
      rw [map_add, eA, eB, hR]
      simp [Finset.sum_range_succ, hs0, hs1, hs2, h1, h2]
      ring
    · show coeff (m + 3) (C (4 : ℝ) * X * (derivative ℝ s) ^ 2 + s ^ 2) =
        coeff (m + 3) (C (k ^ 2) * X)
      have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
      have eA : coeff (m + 3) (C (4 : ℝ) * X * (derivative ℝ s) ^ 2) =
          4 * ∑ i ∈ Finset.range (m + 3),
            Q (i + 1) * ((i : ℝ) + 1) * (Q (m + 2 - i + 1) * (((m + 2 - i : ℕ) : ℝ) + 1)) :=
        hA (m + 2)
      have eB : coeff (m + 3) (s ^ 2) =
          ∑ i ∈ Finset.range (m + 3 + 1), coeff i s * coeff (m + 3 - i) s := hB (m + 3)
      have e1 := mo119009_sum_split3
        (fun i => Q (i + 1) * ((i : ℝ) + 1) * (Q (m + 2 - i + 1) * (((m + 2 - i : ℕ) : ℝ) + 1))) m
      have e2 := mo119009_sum_split3 (fun i => coeff i s * coeff (m + 3 - i) s) m
      have e2' : ∑ i ∈ Finset.range (m + 3 + 1), coeff i s * coeff (m + 3 - i) s =
          ∑ i ∈ Finset.range (m + 3), coeff i s * coeff (m + 3 - i) s +
            coeff (m + 3) s * coeff (m + 3 - (m + 3)) s :=
        Finset.sum_range_succ _ _
      have f0 : Q (0 + 1) * (((0 : ℕ) : ℝ) + 1) *
          (Q (m + 2 - 0 + 1) * (((m + 2 - 0 : ℕ) : ℝ) + 1)) =
          k / 2 * (Q (m + 3) * ((m : ℝ) + 3)) := by
        show Q 1 * (((0 : ℕ) : ℝ) + 1) * (Q (m + 3) * (((m + 2 : ℕ) : ℝ) + 1)) = _
        rw [h1]; push_cast; ring
      have fl : Q (m + 2 + 1) * (((m + 2 : ℕ) : ℝ) + 1) *
          (Q (m + 2 - (m + 2) + 1) * (((m + 2 - (m + 2) : ℕ) : ℝ) + 1)) =
          Q (m + 3) * ((m : ℝ) + 3) * (k / 2) := by
        rw [Nat.sub_self]
        show Q (m + 3) * (((m + 2 : ℕ) : ℝ) + 1) * (Q 1 * (((0 : ℕ) : ℝ) + 1)) = _
        rw [h1]; push_cast; ring
      have g0 : coeff 0 s * coeff (m + 3 - 0) s = 0 := by rw [hs0, zero_mul]
      have gl : coeff (m + 3) s * coeff (m + 3 - (m + 3)) s = 0 := by
        rw [Nat.sub_self, hs0, mul_zero]
      have gm : coeff (m + 2) s * coeff (m + 3 - (m + 2)) s = Q (m + 2) * (k / 2) := by
        have e : m + 3 - (m + 2) = 1 := by omega
        have c : coeff (m + 2) s = Q (m + 2) := hs (m + 1)
        rw [e, c, hs1, h1]
      have hsum : 4 * ∑ i ∈ Finset.range (m + 1),
            Q (i + 1 + 1) * (((i + 1 : ℕ) : ℝ) + 1) *
              (Q (m + 2 - (i + 1) + 1) * (((m + 2 - (i + 1) : ℕ) : ℝ) + 1)) +
          ∑ i ∈ Finset.range (m + 1), coeff (i + 1) s * coeff (m + 3 - (i + 1)) s =
          ∑ i ∈ Finset.range (m + 1),
            (Q (i + 1) + 4 * ((i : ℝ) + 2) * ((m : ℝ) + 2 - i) * Q (i + 2)) * Q (m + 2 - i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ m := by
          have := Finset.mem_range.mp hi
          omega
        have a1 : m + 2 - (i + 1) + 1 = m + 2 - i := by omega
        have a2 : m + 3 - (i + 1) = m + 2 - i := by omega
        have a3 : ((m + 2 - (i + 1) : ℕ) : ℝ) = (m : ℝ) + 1 - i := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have a4 : coeff (m + 2 - i) s = Q (m + 2 - i) := by
          have := hs (m + 1 - i)
          rwa [show m + 1 - i + 1 = m + 2 - i by omega] at this
        rw [a1, a2, a3, a4, hs i]
        show 4 * (Q (i + 2) * (((i + 1 : ℕ) : ℝ) + 1) * (Q (m + 2 - i) * ((m : ℝ) + 1 - i + 1))) +
          Q (i + 1) * Q (m + 2 - i) = _
        push_cast; ring
      have h3 : 4 * k * ((m : ℝ) + 3) * Q (m + 3) = -k * Q (m + 2) / 2 -
          ∑ i ∈ Finset.range (m + 1),
            (Q (i + 1) + 4 * ((i : ℝ) + 2) * ((m : ℝ) + 2 - i) * Q (i + 2)) * Q (m + 2 - i) := by
        rw [hrec m]
        field_simp
        ring
      rw [map_add, eA, eB, hR, e2', e2, e1, f0, fl, g0, gl, gm,
        if_neg (by omega)]
      linear_combination h3 + hsum

theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R h2 h4 hrec r hr
  have hne : (2 : ℕ) ≠ 0 := by norm_num
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, hr]
    simp
  · obtain ⟨s, hsdef⟩ : ∃ s : PowerSeries ℝ,
        s = PowerSeries.mk (fun n => if n = 0 then 0 else R (2 * n)) := ⟨_, rfl⟩
    have hs0 : coeff 0 s = 0 := by
      rw [hsdef, coeff_mk]; simp
    have hs : ∀ n, coeff (n + 1) s = R (2 * (n + 1)) := by
      intro n
      rw [hsdef, coeff_mk]; simp
    have hrs : r = expand 2 hne s := by
      ext m
      rw [hr, coeff_expand]
      by_cases hm : 2 ∣ m
      · obtain ⟨t, rfl⟩ := hm
        rcases t with _ | t
        · simp [hs0]
        · have e : 2 * (t + 1) / 2 = t + 1 := by omega
          rw [e, hs, if_pos (dvd_mul_right 2 (t + 1)), if_pos ⟨by simp, by omega⟩]
      · have hodd : ¬ Even m := by rwa [even_iff_two_dvd]
        rw [if_neg hm, if_neg (fun h => hodd h.1)]
    have hrec' : ∀ m : ℕ, R (2 * (m + 3)) = -R (2 * (m + 2)) / (8 * ((m : ℝ) + 3)) -
        1 / (4 * k * ((m : ℝ) + 3)) *
          ∑ i ∈ Finset.range (m + 1),
            (R (2 * (i + 1)) + 4 * ((i : ℝ) + 2) * ((m : ℝ) + 2 - i) * R (2 * (i + 2))) *
              R (2 * (m + 2 - i)) := by
      intro m
      have h := hrec (m + 3) (by omega)
      have e1 : 2 * (m + 3) - 2 = 2 * (m + 2) := by omega
      have e2 : m + 3 - 2 = m + 1 := by omega
      have c : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by norm_num
      rw [e1, e2, mo119009_sum_Icc_shift, c] at h
      rw [h]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ m := by
        have := Finset.mem_range.mp hi
        omega
      rw [show 2 * (i + 1) + 2 = 2 * (i + 2) by ring,
        show 2 * (m + 3) - 2 * (i + 1) = 2 * (m + 2 - i) by omega]
      push_cast
      ring
    have key := mo119009_aux_key k (fun n => R (2 * n)) h2 h4 hrec' s hs0 hs
    have hd : derivative ℝ r = expand 2 hne (derivative ℝ s) * (2 * X) := by
      rw [hrs, expand_apply, derivative_subst (HasSubst.X_pow hne), derivative_pow,
        derivative_X, expand_apply]
      simp
    have key2 := congrArg (expand 2 hne) key
    simp only [map_add, map_mul, map_pow, expand_C, expand_X] at key2
    rw [← hrs] at key2
    rw [hd, map_pow, ← key2, show (C (4 : ℝ) : PowerSeries ℝ) = 4 from map_ofNat C 4]
    ring
