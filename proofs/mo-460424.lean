import OMAStatements.S_mo_460424

open Complex

lemma mo460424_mult (y : ℂ) (hy : ‖y‖ < 1) (c : ℕ) :
    Multipliable fun k : ℕ => 1 - y ^ (2 * k + c) := by
  have hs : Summable fun k : ℕ => ‖-y ^ (2 * k + c)‖ := by
    have h2 : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hy (by norm_num)
    have hg := (summable_geometric_of_lt_one (sq_nonneg ‖y‖) h2).mul_right (‖y‖ ^ c)
    refine hg.congr fun k => ?_
    rw [norm_neg, norm_pow, pow_add, pow_mul]
  have := multipliable_one_add_of_summable (f := fun k : ℕ => -y ^ (2 * k + c)) hs
  refine this.congr fun k => ?_
  ring

lemma mo460424_mult1 (y : ℂ) (hy : ‖y‖ < 1) :
    Multipliable fun n : ℕ => 1 - y ^ (n + 1) := by
  have hs : Summable fun k : ℕ => ‖-y ^ (k + 1)‖ := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg y) hy).mul_right ‖y‖
    refine hg.congr fun k => ?_
    rw [norm_neg, norm_pow, pow_succ]
  have := multipliable_one_add_of_summable (f := fun k : ℕ => -y ^ (k + 1)) hs
  refine this.congr fun k => ?_
  ring

lemma mo460424_split (y : ℂ) (hy : ‖y‖ < 1) :
    (∏' n : ℕ, (1 - y ^ (n + 1)))
      = (∏' k : ℕ, (1 - y ^ (2 * k + 1))) * ∏' n : ℕ, (1 - (y ^ 2) ^ (n + 1)) := by
  have he : Multipliable fun k : ℕ => 1 - y ^ (2 * k + 1) := mo460424_mult y hy 1
  have ho : Multipliable fun k : ℕ => 1 - y ^ (2 * k + 1 + 1) :=
    (mo460424_mult y hy 2).congr fun k => by rw [add_assoc]
  have h : (∏' k : ℕ, (1 - y ^ (2 * k + 1))) * ∏' k : ℕ, (1 - y ^ (2 * k + 1 + 1))
      = ∏' n : ℕ, (1 - y ^ (n + 1)) :=
    tprod_even_mul_odd (f := fun n : ℕ => 1 - y ^ (n + 1)) he ho
  have h2 : (∏' k : ℕ, (1 - (y ^ 2) ^ (k + 1))) = ∏' k : ℕ, (1 - y ^ (2 * k + 1 + 1)) := by
    refine tprod_congr fun k => ?_
    have h5 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [← pow_mul, h5]
  rw [h2]
  exact h.symm

lemma mo460424_prod (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - (-x) ^ (n + 1))) * (∏' n : ℕ, (1 - x ^ (n + 1)))
      * (∏' n : ℕ, (1 - (x ^ 4) ^ (n + 1))) = (∏' n : ℕ, (1 - (x ^ 2) ^ (n + 1))) ^ 3 := by
  have hy : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)
  have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
  have h1 := mo460424_mult1 (-x) hnx
  have h2 := mo460424_mult1 x hx
  have hmul : (∏' n : ℕ, (1 - (-x) ^ (n + 1))) * (∏' n : ℕ, (1 - x ^ (n + 1)))
      = ∏' n : ℕ, ((1 - (-x) ^ (n + 1)) * (1 - x ^ (n + 1))) :=
    (h1.tprod_mul h2).symm
  have hev : ∀ k : ℕ, (1 - (-x) ^ (2 * k + 1)) * (1 - x ^ (2 * k + 1))
      = 1 - (x ^ 2) ^ (2 * k + 1) := by
    intro k
    rw [Odd.neg_pow ⟨k, rfl⟩, ← pow_mul]
    ring
  have hod : ∀ k : ℕ, (1 - (-x) ^ (2 * k + 1 + 1)) * (1 - x ^ (2 * k + 1 + 1))
      = (1 - (x ^ 2) ^ (k + 1)) ^ 2 := by
    intro k
    rw [Even.neg_pow ⟨k + 1, by ring⟩, ← pow_mul]
    have : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [this]
    ring
  have he : Multipliable fun k : ℕ => (1 - (-x) ^ (2 * k + 1)) * (1 - x ^ (2 * k + 1)) :=
    (mo460424_mult (x ^ 2) hy 1).congr fun k => (hev k).symm
  have ho : Multipliable fun k : ℕ =>
      (1 - (-x) ^ (2 * k + 1 + 1)) * (1 - x ^ (2 * k + 1 + 1)) :=
    ((mo460424_mult1 (x ^ 2) hy).pow 2).congr fun k => (hod k).symm
  have h : (∏' k : ℕ, ((1 - (-x) ^ (2 * k + 1)) * (1 - x ^ (2 * k + 1))))
      * ∏' k : ℕ, ((1 - (-x) ^ (2 * k + 1 + 1)) * (1 - x ^ (2 * k + 1 + 1)))
      = ∏' n : ℕ, ((1 - (-x) ^ (n + 1)) * (1 - x ^ (n + 1))) :=
    tprod_even_mul_odd (f := fun n : ℕ => (1 - (-x) ^ (n + 1)) * (1 - x ^ (n + 1))) he ho
  have hE : (∏' k : ℕ, ((1 - (-x) ^ (2 * k + 1)) * (1 - x ^ (2 * k + 1))))
      = ∏' k : ℕ, (1 - (x ^ 2) ^ (2 * k + 1)) := tprod_congr hev
  have hO : (∏' k : ℕ, ((1 - (-x) ^ (2 * k + 1 + 1)) * (1 - x ^ (2 * k + 1 + 1))))
      = (∏' n : ℕ, (1 - (x ^ 2) ^ (n + 1))) ^ 2 := by
    rw [← (mo460424_mult1 (x ^ 2) hy).tprod_pow 2]
    exact tprod_congr hod
  rw [hE, hO] at h
  have hs := mo460424_split (x ^ 2) hy
  have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [h4] at hs
  rw [hmul, ← h, hs]
  ring

lemma mo460424_eta (z : ℂ) :
    ModularForm.eta z = cexp (2 * Real.pi * I * z / 24)
      * ∏' n : ℕ, (1 - (cexp (2 * Real.pi * I * z)) ^ (n + 1)) := by
  unfold ModularForm.eta
  simp only [ModularForm.eta_q_eq_pow]
  simp [Function.Periodic.qParam]

theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  have hne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero (show τ ∈ {z : ℂ | 0 < z.im} from hτ)
  set Q : ℂ := cexp (Real.pi * I * τ) with hQ
  have hQn : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp]
    have : (Real.pi * I * τ).re = -(Real.pi * τ.im) := by simp
    rw [this]
    have hpi := Real.pi_pos
    calc Real.exp (-(Real.pi * τ.im)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have e1 : cexp (2 * Real.pi * I * ((τ + 1) / 2)) = -Q := by
    have : 2 * Real.pi * I * ((τ + 1) / 2) = Real.pi * I * τ + Real.pi * I := by ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, hQ]
    ring
  have e2 : cexp (2 * Real.pi * I * (τ / 2)) = Q := by
    rw [hQ]
    congr 1
    ring
  have e3 : cexp (2 * Real.pi * I * (2 * τ)) = Q ^ 4 := by
    rw [hQ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e4 : cexp (2 * Real.pi * I * τ) = Q ^ 2 := by
    rw [hQ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpre : cexp (-(Real.pi * I) / 24) * cexp (2 * Real.pi * I * ((τ + 1) / 2) / 24)
      * cexp (2 * Real.pi * I * (τ / 2) / 24) * cexp (2 * Real.pi * I * (2 * τ) / 24)
      = cexp (2 * Real.pi * I * τ / 24) ^ 3 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have key : cexp (-(Real.pi * I) / 24) * ModularForm.eta ((τ + 1) / 2) * ModularForm.eta (τ / 2)
      * ModularForm.eta (2 * τ) = ModularForm.eta τ ^ 3 := by
    rw [mo460424_eta ((τ + 1) / 2), mo460424_eta (τ / 2), mo460424_eta (2 * τ), mo460424_eta τ,
      e1, e2, e3, e4, mul_pow, ← hpre, ← mo460424_prod Q hQn]
    ring
  unfold OMA.S_mo_460424.weberF OMA.S_mo_460424.weberF1 OMA.S_mo_460424.weberF2
  have hfin : cexp (-(Real.pi * I) / 24) * ModularForm.eta ((τ + 1) / 2) / ModularForm.eta τ
      * (ModularForm.eta (τ / 2) / ModularForm.eta τ)
      * ((Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ) / ModularForm.eta τ)
      = (Real.sqrt 2 : ℂ) * (cexp (-(Real.pi * I) / 24) * ModularForm.eta ((τ + 1) / 2)
        * ModularForm.eta (τ / 2) * ModularForm.eta (2 * τ)) / ModularForm.eta τ ^ 3 := by
    field_simp
  rw [hfin, key]
  field_simp
