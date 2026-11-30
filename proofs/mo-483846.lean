import OMAStatements.S_mo_483846

theorem OMA.solution : type_of% @OMA.S_mo_483846.main := by
  intro d A
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A with hT
  set S : ℝ := ∑ i, ∑ j, A i j ^ 2 with hS
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ x : EuclideanSpace ℝ (Fin d), ‖T x‖ ^ 2 ≤ S * ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hS, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h1 : (T x) i = ∑ j, A i j * x j := by
      show (A.mulVec (WithLp.ofLp x)) i = _
      simp [Matrix.mulVec, dotProduct]
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    calc ‖T x‖ = Real.sqrt (‖T x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (S * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (key x)
      _ = Real.sqrt S * ‖x‖ := by rw [Real.sqrt_mul hS0, Real.sqrt_sq (norm_nonneg _)]
  · have hcol : ∀ j : Fin d, ∑ i, A i j ^ 2 ≤ ‖T‖ ^ 2 := by
      intro j
      have h3 : ‖T (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖T‖ := by
        have := T.le_opNorm (EuclideanSpace.single j (1 : ℝ))
        simpa using this
      have h4 : ‖T (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = ∑ i, A i j ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        show (A.mulVec (WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)))) i = _
        simp [Matrix.mulVec, dotProduct]
      rw [← h4]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h2 : S ≤ d * ‖T‖ ^ 2 := by
      rw [hS, Finset.sum_comm]
      calc ∑ j, ∑ i, A i j ^ 2 ≤ ∑ _j : Fin d, ‖T‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hcol j
        _ = d * ‖T‖ ^ 2 := by simp
    calc Real.sqrt S ≤ Real.sqrt (d * ‖T‖ ^ 2) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt d * ‖T‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]
