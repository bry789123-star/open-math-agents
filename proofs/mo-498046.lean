import OMAStatements.S_mo_498046

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have hrmem : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ ({r} : Set ℂ) (Set.mem_singleton r)
  -- `r` is neither `0` nor `-1`, because `f(0) = -1` and `f(-1) = 1`
  have hr0 : r ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = 0 := by
      linear_combination (-1 : ℂ) * hr + (r ^ 2 - (t : ℂ) * r - ((t : ℂ) + 3)) * h
    exact one_ne_zero h1
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = 0 := by
      linear_combination hr - (r ^ 2 - ((t : ℂ) + 1) * r - 2) * h
    exact one_ne_zero h1
  -- the three roots are `r`, `-1 / (1 + r)` and `-(1 + r) / r`
  have key : (s - r) * (s * (1 + r) + 1) * (s * r + (1 + r)) = 0 := by
    linear_combination (r * (1 + r)) * hs - (s ^ 2 + s) * hr
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hsr : s = r := sub_eq_zero.mp h
      rw [hsr]
      exact hrmem
    · have h2 : s * (1 + r) = -1 := by linear_combination h
      have hs' : s = -1 / (1 + r) := by
        rw [eq_div_iff hr1]
        exact h2
      rw [hs']
      exact div_mem (neg_mem (one_mem _)) (add_mem (one_mem _) hrmem)
  · have h2 : s * r = -(1 + r) := by linear_combination h
    have hs' : s = -(1 + r) / r := by
      rw [eq_div_iff hr0]
      exact h2
    rw [hs']
    exact div_mem (neg_mem (add_mem (one_mem _) hrmem)) hrmem
