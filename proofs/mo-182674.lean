import OMAStatements.S_mo_182674

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have : NeZero (257 : ℕ) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have hint : IsAlgebraic ℚ ζ := ((hζ.isIntegral (by norm_num)).tower_top).isAlgebraic
  have hcyc : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have e : ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ}))
      ≃* (ZMod 257)ˣ :=
    IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ})
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  constructor
  · exact isCyclic_of_surjective e.symm e.symm.surjective
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out]
