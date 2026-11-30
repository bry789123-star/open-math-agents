import OMAStatements.S_mo_145657

open OMA.S_mo_145657

def OMA.d3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem OMA.li_iff (u v w : Fin 3 → ℝ) :
    LinearIndependent ℝ ![u, v, w] ↔ OMA.d3 u v w ≠ 0 := by
  have h : LinearIndependent ℝ ![u, v, w] ↔ IsUnit (Matrix.of ![u, v, w]) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![u, v, w])
  have hd : (Matrix.of ![u, v, w]).det = OMA.d3 u v w := by
    rw [Matrix.det_fin_three]
    simp only [OMA.d3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  rw [h, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hd]

theorem OMA.dot3 (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem OMA.keyA (F : S2 → S2) (hperp : ∀ X : S2, (F X).1 ⬝ᵥ X.1 = 0)
    (hstrong : ∀ X₁ X₂ X₃ : S2, LinearIndependent ℝ ![X₁.1, X₂.1, X₃.1] →
      LinearIndependent ℝ ![(F X₁).1, (F X₂).1, (F X₃).1]) (X X' : S2) :
    (X.1 ⬝ᵥ (F X').1) * (X'.1 ⬝ᵥ (F X).1) = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x = X.1 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = X'.1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (F X).1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (F X').1 := ⟨_, rfl⟩
  have hax := hperp X
  rw [OMA.dot3, ← ha, ← hx] at hax
  rw [OMA.dot3, OMA.dot3, ← ha, ← hb, ← hx, ← hx'] at hne
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = a 1 * b 2 - a 2 * b 1 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = a 2 * b 0 - a 0 * b 2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = a 0 * b 1 - a 1 * b 0 := ⟨_, rfl⟩
  have hdet : x 0 * (x' 1 * n2 - x' 2 * n1) - x 1 * (x' 0 * n2 - x' 2 * n0)
      + x 2 * (x' 0 * n1 - x' 1 * n0)
      = -((x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * (x' 0 * a 0 + x' 1 * a 1 + x' 2 * a 2)) := by
    rw [hn0, hn1, hn2]
    linear_combination (b 0 * x' 0 + b 1 * x' 1 + b 2 * x' 2) * hax
  have hs : 0 < n0 ^ 2 + n1 ^ 2 + n2 ^ 2 := by
    by_contra hcon
    have hle := not_lt.1 hcon
    have h0 : n0 = 0 := by
      have h : n0 ^ 2 = 0 := by linarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have h1 : n1 = 0 := by
      have h : n1 ^ 2 = 0 := by linarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have h2 : n2 = 0 := by
      have h : n2 ^ 2 = 0 := by linarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
      exact (pow_eq_zero_iff two_ne_zero).1 h
    rw [h0, h1, h2] at hdet
    apply hne
    linear_combination hdet
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, t ≠ 0 ∧ t ^ 2 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) = 1 := by
    refine ⟨(Real.sqrt (n0 ^ 2 + n1 ^ 2 + n2 ^ 2))⁻¹, ?_, ?_⟩
    · exact inv_ne_zero (Real.sqrt_pos.2 hs).ne'
    · rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  obtain ⟨Z, hZ0, hZ1, hZ2⟩ :
      ∃ Z : S2, Z.1 0 = t * n0 ∧ Z.1 1 = t * n1 ∧ Z.1 2 = t * n2 := by
    refine ⟨⟨![t * n0, t * n1, t * n2], ?_⟩, rfl, rfl, rfl⟩
    rw [OMA.dot3]
    show t * n0 * (t * n0) + t * n1 * (t * n1) + t * n2 * (t * n2) = 1
    linear_combination ht
  obtain ⟨c, hc⟩ : ∃ c, c = (F Z).1 := ⟨_, rfl⟩
  have hcz := hperp Z
  rw [OMA.dot3, ← hc, hZ0, hZ1, hZ2] at hcz
  have hcn : c 0 * n0 + c 1 * n1 + c 2 * n2 = 0 := by
    have h : t * (c 0 * n0 + c 1 * n1 + c 2 * n2) = 0 := by linear_combination hcz
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h ht0
    · exact h
  have hLI : LinearIndependent ℝ ![X.1, X'.1, Z.1] := by
    rw [OMA.li_iff, ← hx, ← hx']
    unfold OMA.d3
    rw [hZ0, hZ1, hZ2]
    intro h0
    have h1 : t * (x 0 * (x' 1 * n2 - x' 2 * n1) - x 1 * (x' 0 * n2 - x' 2 * n0)
        + x 2 * (x' 0 * n1 - x' 1 * n0)) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h | h
    · exact ht0 h
    · rw [hdet] at h
      exact hne (neg_eq_zero.1 h)
  have hF := hstrong X X' Z hLI
  rw [OMA.li_iff, ← ha, ← hb, ← hc] at hF
  apply hF
  unfold OMA.d3
  rw [hn0, hn1, hn2] at hcn
  linear_combination hcn

theorem OMA.solution : type_of% @OMA.S_mo_145657.main := by
  rintro ⟨F, hperp, hstrong⟩
  have hA := OMA.keyA F hperp hstrong
  obtain ⟨X0, hX00, hX01, hX02⟩ : ∃ X0 : S2, X0.1 0 = 0 ∧ X0.1 1 = 0 ∧ X0.1 2 = 1 := by
    refine ⟨⟨![0, 0, 1], ?_⟩, rfl, rfl, rfl⟩
    rw [OMA.dot3]
    show (0 : ℝ) * 0 + 0 * 0 + 1 * 1 = 1
    norm_num
  obtain ⟨y, hy⟩ : ∃ y, y = (F X0).1 := ⟨_, rfl⟩
  have hy1 : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
    rw [hy, ← OMA.dot3]
    exact (F X0).2
  have hy2 : y 2 = 0 := by
    have h := hperp X0
    rw [OMA.dot3, ← hy, hX00, hX01, hX02] at h
    linarith
  have hy3 : y 0 * y 0 + y 1 * y 1 = 1 := by
    rw [hy2] at hy1
    linarith
  obtain ⟨X1, hX10, hX11, hX12⟩ : ∃ X1 : S2, X1.1 0 = y 0 ∧ X1.1 1 = y 1 ∧ X1.1 2 = 0 := by
    refine ⟨⟨![y 0, y 1, 0], ?_⟩, rfl, rfl, rfl⟩
    rw [OMA.dot3]
    show y 0 * y 0 + y 1 * y 1 + 0 * 0 = 1
    linarith
  obtain ⟨X2, hX20, hX21, hX22⟩ :
      ∃ X2 : S2, X2.1 0 = 3 / 5 * y 0 ∧ X2.1 1 = 3 / 5 * y 1 ∧ X2.1 2 = 4 / 5 := by
    refine ⟨⟨![3 / 5 * y 0, 3 / 5 * y 1, 4 / 5], ?_⟩, rfl, rfl, rfl⟩
    rw [OMA.dot3]
    show 3 / 5 * y 0 * (3 / 5 * y 0) + 3 / 5 * y 1 * (3 / 5 * y 1) + 4 / 5 * (4 / 5) = (1 : ℝ)
    linear_combination (9 / 25 : ℝ) * hy3
  obtain ⟨X3, hX30, hX31, hX32⟩ :
      ∃ X3 : S2, X3.1 0 = (3 * y 0 - 4 * y 1) / 5 ∧ X3.1 1 = (3 * y 1 + 4 * y 0) / 5
        ∧ X3.1 2 = 0 := by
    refine ⟨⟨![(3 * y 0 - 4 * y 1) / 5, (3 * y 1 + 4 * y 0) / 5, 0], ?_⟩, rfl, rfl, rfl⟩
    rw [OMA.dot3]
    show (3 * y 0 - 4 * y 1) / 5 * ((3 * y 0 - 4 * y 1) / 5)
      + (3 * y 1 + 4 * y 0) / 5 * ((3 * y 1 + 4 * y 0) / 5) + 0 * 0 = (1 : ℝ)
    linear_combination hy3
  have h1 : (F X1).1 2 = 0 := by
    have h := hA X0 X1
    rw [OMA.dot3, OMA.dot3, ← hy, hX00, hX01, hX02, hX10, hX11, hX12] at h
    have h' : (F X1).1 2 * (y 0 * y 0 + y 1 * y 1) = 0 := by linear_combination h
    rw [hy3] at h'
    linarith
  have h2 : (F X2).1 2 = 0 := by
    have h := hA X0 X2
    rw [OMA.dot3, OMA.dot3, ← hy, hX00, hX01, hX02, hX20, hX21, hX22, hy2] at h
    have h' : (F X2).1 2 * (y 0 * y 0 + y 1 * y 1) = 0 := by linear_combination (5 / 3 : ℝ) * h
    rw [hy3] at h'
    linarith
  have h3 : (F X3).1 2 = 0 := by
    have h := hA X0 X3
    rw [OMA.dot3, OMA.dot3, ← hy, hX00, hX01, hX02, hX30, hX31, hX32] at h
    have h' : (F X3).1 2 * (y 0 * y 0 + y 1 * y 1) = 0 := by linear_combination (5 / 3 : ℝ) * h
    rw [hy3] at h'
    linarith
  have hLI : LinearIndependent ℝ ![X1.1, X2.1, X3.1] := by
    rw [OMA.li_iff]
    unfold OMA.d3
    rw [hX10, hX11, hX12, hX20, hX21, hX22, hX30, hX31, hX32]
    intro h0
    have h4 : (y 0 * y 0 + y 1 * y 1) = 0 := by linear_combination (-25 / 16 : ℝ) * h0
    rw [hy3] at h4
    norm_num at h4
  have hF := hstrong X1 X2 X3 hLI
  rw [OMA.li_iff] at hF
  apply hF
  unfold OMA.d3
  rw [h1, h2, h3]
  ring
