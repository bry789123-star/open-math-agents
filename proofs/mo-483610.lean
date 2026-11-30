import OMAStatements.S_mo_483610

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  have hf' : f = fun x : ℝ => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C := funext hf
  have hd : ∀ x : ℝ, deriv f x = 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
    intro x
    have h3 := (hasDerivAt_pow 3 x).const_mul c₃
    have h2 := (hasDerivAt_pow 2 x).const_mul c₂
    have h1 := (hasDerivAt_id' x).const_mul c₁
    have h : HasDerivAt (fun x : ℝ => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C) _ x :=
      ((h3.add h2).add h1).add_const C
    rw [hf', h.deriv]
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · rw [hf 0]
    ring
  · intro x
    rw [hd x, hd (x / 2), hf x, hf (x / 2)]
    ring
