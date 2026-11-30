import OMAStatements.S_mo_408153

lemma mo408153_euler (p r : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ^ (r + 1) ∣ a ^ ((p - 1) * p ^ r) - 1 := by
  have hc : IsCoprime a ((p ^ (r + 1) : ℕ) : ℤ) := by
    push_cast
    exact (IsCoprime.pow_left ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha)).symm
  have h1 := ZMod.pow_totient (ZMod.unitOfIsCoprime a hc)
  have h2 : ((a : ZMod (p ^ (r + 1))) ^ (Nat.totient (p ^ (r + 1)))) = 1 := by
    have h0 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one] at h0
    exact h0
  rw [Nat.totient_prime_pow_succ hp, mul_comm] at h2
  have h3 : ((a ^ ((p - 1) * p ^ r) - 1 : ℤ) : ZMod (p ^ (r + 1))) = 0 := by
    push_cast
    rw [h2]
    simp
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  simpa using h4

lemma mo408153_two_part (r : ℕ) (a : ℤ) (ha : Odd a) :
    (2 : ℤ) ^ (r + 3) ∣ a ^ (2 ^ (r + 1)) - 1 := by
  induction r with
  | zero =>
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
    exact ⟨m, by norm_num; linear_combination 4 * hm⟩
  | succ r ih =>
    have he : a ^ (2 ^ (r + 1 + 1)) - 1 = (a ^ (2 ^ (r + 1)) - 1) * (a ^ (2 ^ (r + 1)) + 1) := by
      rw [pow_succ 2 (r + 1), pow_mul]
      ring
    have h2 : (2 : ℤ) ∣ a ^ (2 ^ (r + 1)) + 1 := (ha.pow.add_one).two_dvd
    have h3 : (2 : ℤ) ^ (r + 1 + 3) = 2 ^ (r + 3) * 2 := by ring
    rw [he, h3]
    exact mul_dvd_mul ih h2

lemma mo408153_key (p : ℤ) (n e : ℕ) (hn : 0 < n) (w m : ℤ) (hw : ¬ p ∣ w)
    (hA : w ^ n - 1 = p ^ e * m) (hm : ¬ p ∣ m) (d : ℤ)
    (hd : ∀ a : ℤ, ¬ p ∣ a → d ∣ a ^ n - 1) : d ∣ p ^ e := by
  have h1 : d ∣ p ^ e * m := hA ▸ hd w hw
  obtain ⟨k, hk⟩ := hd m hm
  have hc : IsCoprime (m ^ n) d := ⟨1, -k, by linear_combination hk⟩
  have hc' : IsCoprime d m := ((IsCoprime.pow_left_iff hn).mp hc).symm
  exact hc'.dvd_of_dvd_mul_right h1

lemma mo408153_wit_odd (p r : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (1 + (p : ℤ)) ^ ((p - 1) * p ^ r) - 1 = (p : ℤ) ^ (r + 1) * m := by
  have hx : ¬ (p : ℤ) ∣ 1 + (p : ℤ) := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_refl _)).mp h
    have h2 : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have h := Int.emultiplicity_pow_sub_pow hp hodd (x := 1 + (p : ℤ)) (y := 1) (by simp) hx
    ((p - 1) * p ^ r)
  have e1 : emultiplicity (p : ℤ) (1 + (p : ℤ) - 1) = 1 := by
    rw [add_sub_cancel_left, Int.natCast_emultiplicity]
    exact hp.emultiplicity_self
  have hnd : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by
    have := hp.two_le; omega)
  have e2 : emultiplicity p ((p - 1) * p ^ r) = r := by
    rw [hp.emultiplicity_mul, emultiplicity_pow_self_of_prime hp.prime,
      emultiplicity_eq_zero.mpr hnd, zero_add]
  rw [e1, e2, one_pow] at h
  have h' : emultiplicity (p : ℤ) ((1 + (p : ℤ)) ^ ((p - 1) * p ^ r) - 1) = ((r + 1 : ℕ) : ℕ∞) := by
    rw [h]
    push_cast
    ring
  obtain ⟨⟨m, hm⟩, hnot⟩ := emultiplicity_eq_coe.mp h'
  refine ⟨m, fun hpm => hnot ?_, hm⟩
  obtain ⟨c, rfl⟩ := hpm
  exact ⟨c, by rw [hm]; ring⟩

lemma mo408153_wit_two (r : ℕ) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ (3 : ℤ) ^ (2 ^ (r + 1)) - 1 = 2 ^ (r + 3) * m := by
  induction r with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ r ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨m * (2 ^ (r + 2) * m + 1), ?_, ?_⟩
    · intro hd
      rcases Int.prime_two.dvd_mul.mp hd with h1 | h1
      · exact hm h1
      · have h2 : (2 : ℤ) ∣ 2 ^ (r + 2) * m := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m
        have h3 : (2 : ℤ) ∣ 1 := (Int.dvd_add_right h2).mp h1
        revert h3
        decide
    · have he : (3 : ℤ) ^ (2 ^ (r + 1 + 1)) - 1
          = ((3 : ℤ) ^ (2 ^ (r + 1)) - 1) * (((3 : ℤ) ^ (2 ^ (r + 1)) - 1) + 2) := by
        rw [pow_succ 2 (r + 1), pow_mul]
        ring
      rw [he, h]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro p r hp e he
  have hn : 0 < (p - 1) * p ^ r :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos r)
  by_cases hc : p = 2 ∧ 0 < r
  · rw [if_pos hc] at he
    obtain ⟨rfl, hr⟩ := hc
    subst he
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hexp : (2 - 1) * 2 ^ (s + 1) = 2 ^ (s + 1) := by norm_num
    have h3 : s + 1 + 2 = s + 3 := by omega
    rw [hexp, h3]
    refine ⟨fun a ha => ?_, fun d hd => ?_⟩
    · have hodd : Odd a := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        exact_mod_cast ha
      exact_mod_cast mo408153_two_part s a hodd
    · obtain ⟨m, hm, h⟩ := mo408153_wit_two s
      have hd' : ∀ a : ℤ, ¬ (2 : ℤ) ∣ a → d ∣ a ^ (2 ^ (s + 1)) - 1 := by
        intro a ha
        exact hd a (by exact_mod_cast ha)
      have := mo408153_key (2 : ℤ) (2 ^ (s + 1)) (s + 3) (by positivity) 3 m (by decide) h hm d hd'
      exact_mod_cast this
  · rw [if_neg hc] at he
    subst he
    refine ⟨fun a ha => mo408153_euler p r hp a ha, fun d hd => ?_⟩
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have hr : r = 0 := by
        by_contra h
        exact hc ⟨rfl, by omega⟩
      subst hr
      have h2 := hd 3 (by decide)
      norm_num at h2 ⊢
      exact h2
    · obtain ⟨m, hm, h⟩ := mo408153_wit_odd p r hp hodd
      have hx : ¬ (p : ℤ) ∣ 1 + (p : ℤ) := by
        intro h'
        have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_refl _)).mp h'
        have h2 : p ∣ 1 := by exact_mod_cast h1
        exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
      exact mo408153_key (p : ℤ) _ _ hn (1 + (p : ℤ)) m hx h hm d hd
