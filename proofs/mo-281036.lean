import OMAStatements.S_mo_281036

open OMA.S_mo_281036

lemma mo281036_expAbs_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have key : ∀ n : ℕ, (Real.exp (-c)) ^ n = Real.exp (-c * |((n : ℤ) : ℝ)|) := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    have : |((n : ℤ) : ℝ)| = (n : ℝ) := by
      rw [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg n)
    rw [this]
    ring
  have key' : ∀ n : ℕ, (Real.exp (-c)) ^ n = Real.exp (-c * |((-(n : ℤ) : ℤ) : ℝ)|) := by
    intro n
    rw [key n, Int.cast_neg, abs_neg]
  have h1 : Summable (fun n : ℕ => Real.exp (-c * |((n : ℤ) : ℝ)|)) := hgeom.congr key
  have h2 : Summable (fun n : ℕ => Real.exp (-c * |((-(n : ℤ) : ℤ) : ℝ)|)) := hgeom.congr key'
  exact Summable.of_nat_of_neg (f := fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) h1 h2

lemma mo281036_bound (s : ℂ) (hs : 0 < s.re) (k : ℤ × ℤ) (hk : k ≠ 0) :
    ‖term s k‖ ≤ (4 / s.re) * (Real.exp (-(s.re / 4) * |(k.1 : ℝ)|) *
      Real.exp (-(s.re / 4) * |(k.2 : ℝ)|)) := by
  set σ := s.re with hσdef
  set a := |(k.1 : ℝ)| with ha
  set b := |(k.2 : ℝ)| with hb
  set r := absK k with hr
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb, sq_abs, sq_abs]
  have hr_le : r ≤ a + b := by
    have h1 : r ≤ Real.sqrt ((a + b) ^ 2) := by
      rw [hr, absK, hsq]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg ha0 hb0]
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hr_ge : (a + b) / 2 ≤ r := by
    have h1 : Real.sqrt (((a + b) / 2) ^ 2) ≤ r := by
      rw [hr, absK, hsq]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (a - b)]
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hgpos : (1 : ℝ) ≤ (g k : ℝ) := by
    have : 0 < g k := by
      unfold g
      apply Int.gcd_pos_iff.mpr
      by_contra h
      push Not at h
      exact hk (Prod.ext h.1 h.2)
    exact_mod_cast this
  have hnorm : ‖term s k‖ = (r / (g k : ℝ)) * Real.exp (-σ * r) := by
    unfold term
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr0 (by linarith))]
    congr 2
    simp [Complex.mul_re, hσdef, hr]
  rw [hnorm]
  have hrg : r / (g k : ℝ) ≤ r := div_le_self hr0 hgpos
  have step1 : (r / (g k : ℝ)) * Real.exp (-σ * r) ≤ r * Real.exp (-σ * r) :=
    mul_le_mul_of_nonneg_right hrg (Real.exp_pos _).le
  have step2 : r * Real.exp (-σ * r) ≤ (a + b) * Real.exp (-σ * (a + b) / 2) := by
    apply mul_le_mul hr_le _ (Real.exp_pos _).le (by linarith)
    apply Real.exp_le_exp.mpr
    nlinarith
  have hm : a + b ≤ (4 / σ) * Real.exp (σ * (a + b) / 4) := by
    have hx := Real.add_one_le_exp (σ * (a + b) / 4)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    nlinarith
  have e1 : Real.exp (-(σ / 4) * a) * Real.exp (-(σ / 4) * b) =
      Real.exp (σ * (a + b) / 4) * Real.exp (-σ * (a + b) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have step3 : (a + b) * Real.exp (-σ * (a + b) / 2) ≤
      (4 / σ) * (Real.exp (-(σ / 4) * a) * Real.exp (-(σ / 4) * b)) := by
    rw [e1]
    calc (a + b) * Real.exp (-σ * (a + b) / 2)
        ≤ ((4 / σ) * Real.exp (σ * (a + b) / 4)) * Real.exp (-σ * (a + b) / 2) :=
          mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = (4 / σ) * (Real.exp (σ * (a + b) / 4) * Real.exp (-σ * (a + b) / 2)) := by ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_281036.main := by
  intro s hs
  have hc : 0 < s.re / 4 := by linarith
  have hS : Summable (fun k : ℤ × ℤ => (4 / s.re) * (Real.exp (-(s.re / 4) * |(k.1 : ℝ)|) *
      Real.exp (-(s.re / 4) * |(k.2 : ℝ)|))) :=
    ((mo281036_expAbs_summable _ hc).mul_of_nonneg (mo281036_expAbs_summable _ hc)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left (4 / s.re)
  refine Summable.of_norm_bounded (hS.comp_injective Subtype.val_injective) ?_
  intro k
  exact mo281036_bound s hs k.1 k.2
