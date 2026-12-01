import OMAStatements.S_mo_327572

namespace MO327572

open Filter FormalMultilinearSeries

def PS (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ᶠ z in nhds (0 : ℂ), HasSum (fun n => z ^ n * c n) (f z)

def shiftC (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => c k

noncomputable def aC (n : ℕ) : ℂ := (Ring.choose (-1 / 2 : ℂ) n) ^ 2

lemma ps_of {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (h : HasFPowerSeriesAt f p 0) :
    PS f p.coeff := by
  have := hasFPowerSeriesAt_iff.mp h
  filter_upwards [this] with z hz
  simpa [smul_eq_mul] using hz

lemma ps_to {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) : HasFPowerSeriesAt f (ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with z hz
  simpa [smul_eq_mul, coeff_ofScalars] using hz

lemma ps_deriv {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) :
    PS (deriv f) (fun n => ((n : ℂ) + 1) * c (n + 1)) := by
  obtain ⟨r, hr⟩ := ps_to h
  have h2 := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hr.fderiv
  have e : (⇑(ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) ∘ fderiv ℂ f) = deriv f := by
    funext x
    rfl
  rw [e] at h2
  have h4 := ps_of ⟨r, h2⟩
  have hc : ∀ n, ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries
      (ofScalars ℂ c).derivSeries).coeff n = ((n : ℂ) + 1) * c (n + 1) := by
    intro n
    have := derivSeries_coeff_one (ofScalars ℂ c) n
    rw [coeff_ofScalars] at this
    calc _ = (ofScalars ℂ c).derivSeries.coeff n 1 := rfl
      _ = _ := by rw [this, nsmul_eq_mul]; push_cast; ring
  filter_upwards [h4] with z hz
  simpa only [hc] using hz

lemma ps_mulz {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) : PS (fun z => z * f z) (shiftC c) := by
  filter_upwards [h] with z hz
  have h1 : HasSum (fun i => z * (z ^ i * c i)) (z * f z) := hz.mul_left z
  have key := (Function.Injective.hasSum_iff (f := fun m => z ^ m * shiftC c m) (a := z * f z)
    Nat.succ_injective (by
      intro x hx
      cases x with
      | zero => simp [shiftC]
      | succ k => exact absurd ⟨k, rfl⟩ hx)).mp
  apply key
  have e : ((fun m => z ^ m * shiftC c m) ∘ Nat.succ) = fun i => z * (z ^ i * c i) := by
    funext n
    simp only [Function.comp, shiftC, Nat.succ_eq_add_one]
    ring
  rw [e]
  exact h1

lemma ps_L {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) :
    PS (fun z => 4 * z * (1 - z) * deriv (deriv f) z + 4 * (1 - 2 * z) * deriv f z - f z)
      (fun n => 4 * ((n : ℂ) + 1) ^ 2 * c (n + 1) - (2 * (n : ℂ) + 1) ^ 2 * c n) := by
  have h1 := ps_deriv h
  have h2 := ps_deriv h1
  have s1 := ps_mulz h2
  have s2 := ps_mulz s1
  have s3 := ps_mulz h1
  filter_upwards [h, h1, h2, s1, s2, s3] with z e0 e1 e2 e3 e4 e5
  have := ((((e3.mul_left 4).sub (e4.mul_left 4)).add (e1.mul_left 4)).sub
    (e5.mul_left 8)).sub e0
  convert this using 1
  all_goals first
    | (funext n; rcases n with _ | _ | k <;> simp [shiftC] <;> push_cast <;> ring)
    | ring
    | rfl

lemma ps_unique {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) (hf : ∀ᶠ z in nhds (0 : ℂ), f z = 0) :
    ∀ n, c n = 0 := by
  have h1 := ps_to h
  have h2 := h1.eq_zero_of_eventually (by
    filter_upwards [hf] with z hz
    simpa using hz)
  rw [ofScalars_series_eq_zero] at h2
  intro n
  simp [h2]

lemma ps_zero_imp {f : ℂ → ℂ} {c : ℕ → ℂ} (h : PS f c) (hc : ∀ n, c n = 0) :
    ∀ᶠ z in nhds (0 : ℂ), f z = 0 := by
  filter_upwards [h] with z hz
  have e : (fun n => z ^ n * c n) = fun _ => (0 : ℂ) := by
    funext n
    simp [hc]
  rw [e] at hz
  exact hz.unique hasSum_zero

lemma choose_rec (n : ℕ) :
    ((n : ℂ) + 1) * Ring.choose (-1 / 2 : ℂ) (n + 1) =
      Ring.choose (-1 / 2 : ℂ) n * (-1 / 2 - n) := by
  have := Ring.choose_smul_choose (-1 / 2 : ℂ) (Nat.le_add_right n 1)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at this
  push_cast at this
  exact this

lemma a_rec (n : ℕ) : 4 * ((n : ℂ) + 1) ^ 2 * aC (n + 1) = (2 * (n : ℂ) + 1) ^ 2 * aC n := by
  have h := choose_rec n
  simp only [aC]
  linear_combination
    4 * (((n : ℂ) + 1) * Ring.choose (-1 / 2 : ℂ) (n + 1) +
      Ring.choose (-1 / 2 : ℂ) n * (-1 / 2 - n)) * h

lemma choose_norm_le (n : ℕ) : ‖Ring.choose (-1 / 2 : ℂ) n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg norm (choose_rec n)
    rw [norm_mul, norm_mul] at h
    have h1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast
      ring
    have h2 : ‖(-1 / 2 - (n : ℂ))‖ ≤ (n : ℝ) + 1 := by
      calc ‖(-1 / 2 - (n : ℂ))‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖(n : ℂ)‖ := norm_sub_le _ _
        _ = 1 / 2 + n := by simp
        _ ≤ (n : ℝ) + 1 := by linarith
    rw [h1] at h
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : ‖Ring.choose (-1 / 2 : ℂ) n‖ * ‖(-1 / 2 - (n : ℂ))‖ ≤ (n : ℝ) + 1 := by
      calc ‖Ring.choose (-1 / 2 : ℂ) n‖ * ‖(-1 / 2 - (n : ℂ))‖ ≤ 1 * ((n : ℝ) + 1) :=
            mul_le_mul ih h2 (norm_nonneg _) zero_le_one
        _ = (n : ℝ) + 1 := one_mul _
    rw [← h] at h3
    by_contra hc
    rw [not_le] at hc
    nlinarith

lemma aC_norm_le (n : ℕ) : ‖aC n‖ ≤ 1 := by
  simp only [aC, norm_pow]
  have := choose_norm_le n
  have h0 := norm_nonneg (Ring.choose (-1 / 2 : ℂ) n)
  nlinarith

lemma ps_Omega : PS OMA.S_mo_327572.Omega1 aC := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [mem_ball_zero_iff] at hz
  have hs : Summable (fun n => z ^ n * aC n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
    intro n
    rw [norm_mul, norm_pow]
    have := aC_norm_le n
    have h0 := pow_nonneg (norm_nonneg z) n
    nlinarith
  have e : OMA.S_mo_327572.Omega1 z = ∑' n, z ^ n * aC n := by
    simp only [OMA.S_mo_327572.Omega1, aC]
    congr 1
    funext n
    ring
  rw [e]
  exact hs.hasSum

end MO327572

open MO327572

theorem OMA.solution : type_of% @OMA.S_mo_327572.main := by
  have psF := ps_Omega
  refine ⟨⟨⟨_, ps_to psF⟩, ?_, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_327572.Omega1]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · exact ps_zero_imp (ps_L psF) (fun n => sub_eq_zero.mpr (a_rec n))
  · intro G hG hG0 hODE
    obtain ⟨p, hp⟩ := hG
    have psG := ps_of hp
    have hd := ps_unique (ps_L psG) hODE
    have c0 : p.coeff 0 = 1 := by
      rw [← hG0]
      exact hp.coeff_zero 1
    have hca : ∀ n, p.coeff n = aC n := by
      intro n
      induction n with
      | zero => rw [c0]; simp [aC]
      | succ n ih =>
        have r1 := sub_eq_zero.mp (hd n)
        have r2 := a_rec n
        rw [ih, ← r2] at r1
        have hne : (4 * ((n : ℂ) + 1) ^ 2) ≠ 0 := by
          have : ((n : ℂ) + 1) ≠ 0 := by
            have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
            rw [this]
            exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
        exact mul_left_cancel₀ hne r1
    filter_upwards [psG, psF] with z h1 h2
    simp only [hca] at h1
    exact h1.unique h2
