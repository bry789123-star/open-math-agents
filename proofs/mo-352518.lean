import OMAStatements.S_mo_352518

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  refine ⟨fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_,
    fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_⟩
  · intro c
    have hm : (X ^ 2 + C c : ℝ[X]).Monic := monic_X_pow_add_C c (by norm_num)
    have hd : (X ^ 2 + C c : ℝ[X]).natDegree = 2 := natDegree_X_pow_add_C
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num)]
    constructor
    · intro hr
      by_contra hc
      rw [not_lt] at hc
      have hroot : Real.sqrt (-c) ∈ (X ^ 2 + C c : ℝ[X]).roots := by
        rw [mem_roots hm.ne_zero]
        simp [Real.sq_sqrt (by linarith : (0:ℝ) ≤ -c)]
      rw [hr] at hroot
      simp at hroot
    · intro hc
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      rw [mem_roots hm.ne_zero] at ha
      simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at ha
      nlinarith [sq_nonneg a]
  · intro c hirr
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ hirr
    rw [degree_X_pow_add_C (by norm_num) c] at h1
    norm_num at h1
