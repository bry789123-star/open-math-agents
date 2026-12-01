import OMAStatements.S_mo_51982

lemma OMA.P_mo_51982.key (k : Type) (A : Type) [Field k] [CommRing A] [Algebra k A]
    (I : Ideal A) (n : ℕ) : ∀ x ∈ I ^ (n + 1),
      KaehlerDifferential.D k A x ∈ (I ^ n) • (⊤ : Submodule A (Ω[A⁄k])) := by
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem_smul ha Submodule.mem_top
      · have h1 := ih a ha
        have h2 : b • KaehlerDifferential.D k A a ∈ I • ((I ^ n) • (⊤ : Submodule A (Ω[A⁄k]))) :=
          Submodule.smul_mem_smul hb h1
        rw [← Submodule.mul_smul, ← pow_succ'] at h2
        exact h2
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n
  exact OMA.P_mo_51982.key k A _ n
