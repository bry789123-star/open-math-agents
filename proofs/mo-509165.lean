import OMAStatements.S_mo_509165

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r h
  have hr1 : 17 / 2 < r := by
    by_contra hc
    rw [not_lt] at hc
    rcases le_or_gt r 1 with h1 | h1
    · rcases le_or_gt r 0 with h0 | h0
      · nlinarith [mul_nonneg (sq_nonneg r) (by linarith : (0:ℝ) ≤ 9 - r)]
      · nlinarith [sq_nonneg (r - 1/4), mul_nonneg (sq_nonneg r) (by linarith : (0:ℝ) ≤ 1 - r)]
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 17/2 - r)
        (by nlinarith : (0:ℝ) ≤ r^2 - r/2 - 1/4)]
  have hr2 : r < 9 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : (0:ℝ) ≤ r - 9)]
  have hs2 : (Real.sqrt (1 + 8 * r)) ^ 2 = 1 + 8 * r := Real.sq_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt (1 + 8 * r) := Real.sqrt_pos.mpr (by linarith)
  generalize Real.sqrt (1 + 8 * r) = s at hs2 hs0 ⊢
  have hs9 : s < 9 := by nlinarith
  have hD : 0 < 74 - 8 * r + 58 / s := by
    have : 0 < 58 / s := by positivity
    linarith
  have hd0 : 0 < Real.sqrt (74 - 8 * r + 58 / s) := Real.sqrt_pos.mpr hD
  have hd2 : (Real.sqrt (74 - 8 * r + 58 / s)) ^ 2 = 74 - 8 * r + 58 / s := Real.sq_sqrt hD.le
  generalize Real.sqrt (74 - 8 * r + 58 / s) = d at hd0 hd2 ⊢
  have hd' : d ^ 2 * s = (74 - 8 * r) * s + 58 := by
    rw [hd2]; field_simp
  refine ⟨by intro he; linarith, ?_⟩
  intro x
  have hq1 : s * ((8 * x - 5 - s) ^ 2 - d ^ 2)
      = 16 * (4 * s * x ^ 2 - s * (5 + s) * x + (s * (r - 3) + (5 * r - 3))) := by
    linear_combination (-1) * hd' + (10 + s) * hs2
  have hq12 : (4 * s * x ^ 2 - s * (5 + s) * x + (s * (r - 3) + (5 * r - 3)))
      * (4 * s * x ^ 2 - s * (5 - s) * x + (s * (r - 3) - (5 * r - 3)))
      = 8 * s ^ 2 * (2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1) := by
    have e : (4 * s * x ^ 2 - s * (5 + s) * x + (s * (r - 3) + (5 * r - 3)))
        * (4 * s * x ^ 2 - s * (5 - s) * x + (s * (r - 3) - (5 * r - 3)))
        = s ^ 2 * (4 * x ^ 2 - 5 * x + (r - 3)) ^ 2 - (s ^ 2 * x - (5 * r - 3)) ^ 2 := by ring
    rw [e, hs2]
    linear_combination 8 * h
  have hq2 : 0 < 16 * s * (4 * s * x ^ 2 - s * (5 - s) * x + (s * (r - 3) - (5 * r - 3))) := by
    have e : 16 * s * (4 * s * x ^ 2 - s * (5 - s) * x + (s * (r - 3) - (5 * r - 3)))
        = (8 * s * x - s * (5 - s)) ^ 2 + s * (58 - s * (74 - 8 * r)) := by
      linear_combination (10 * s - s ^ 2) * hs2
    have h54 : s * (74 - 8 * r) < 54 := by
      nlinarith [mul_pos hs0 (by linarith : (0:ℝ) < 8 * r - 68)]
    have hpos : 0 < s * (58 - s * (74 - 8 * r)) := mul_pos hs0 (by linarith)
    rw [e]
    nlinarith [sq_nonneg (8 * s * x - s * (5 - s))]
  generalize (4 * s * x ^ 2 - s * (5 + s) * x + (s * (r - 3) + (5 * r - 3))) = q1 at hq1 hq12
  generalize (4 * s * x ^ 2 - s * (5 - s) * x + (s * (r - 3) - (5 * r - 3))) = q2 at hq12 hq2
  constructor
  · intro hP
    have h0 : q1 * q2 = 0 := by rw [hq12, hP]; ring
    have hq2ne : q2 ≠ 0 := by
      intro hz
      rw [hz] at hq2
      simp at hq2
    have hq10 : q1 = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · exact absurd h1 hq2ne
    rw [hq10] at hq1
    have h3 : (8 * x - 5 - s - d) * (8 * x - 5 - s + d) = 0 := by
      have h4 : s * ((8 * x - 5 - s - d) * (8 * x - 5 - s + d)) = 0 := by
        linear_combination hq1
      rcases mul_eq_zero.mp h4 with h1 | h1
      · exact absurd h1 hs0.ne'
      · exact h1
    rcases mul_eq_zero.mp h3 with h1 | h1
    · right; linarith
    · left; linarith
  · intro hx
    have h3 : (8 * x - 5 - s) ^ 2 - d ^ 2 = 0 := by
      rcases hx with hx | hx <;> rw [hx] <;> ring
    rw [h3] at hq1
    have hq10 : q1 = 0 := by linarith
    rw [hq10] at hq12
    have h5 : s ^ 2 * (2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
