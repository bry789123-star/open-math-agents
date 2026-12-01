import OMAStatements.S_mo_311050

open Cardinal

theorem OMA.rank_eq_mk_aux {F V : Type} [Field F] [Countable F] [AddCommGroup V] [Module F V]
    [Uncountable V] : Module.rank F V = #V := by
  let b := Module.Basis.ofVectorSpace F V
  have h1 : #V = #(Module.Basis.ofVectorSpaceIndex F V →₀ F) := Cardinal.mk_congr b.repr.toEquiv
  have : Infinite (Module.Basis.ofVectorSpaceIndex F V) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Countable V := Function.Injective.countable b.repr.injective
    exact not_countable_iff.mpr ‹Uncountable V› this
  rw [h1, mk_finsupp_of_infinite, ← b.mk_eq_rank'']
  refine (max_eq_left ?_).symm
  exact ((mk_le_aleph0 (α := F)).trans (aleph0_le_mk (Module.Basis.ofVectorSpaceIndex F V)))

theorem OMA.solution : type_of% @OMA.S_mo_311050.main := by
  intro K L _ _ hK hL hchar
  constructor
  · rintro ⟨e⟩
    exact Cardinal.mk_congr e.toEquiv
  · intro hcard
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have : Fact (ringChar K).Prime := ⟨hp⟩
      have : CharP K (ringChar K) := ringChar.charP K
      have : CharP L (ringChar K) := ringChar.of_eq hchar.symm
      let := ZMod.algebra K (ringChar K)
      let := ZMod.algebra L (ringChar K)
      have h1 := OMA.rank_eq_mk_aux (F := ZMod (ringChar K)) (V := K)
      have h2 := OMA.rank_eq_mk_aux (F := ZMod (ringChar K)) (V := L)
      obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr (h1.trans (hcard.trans h2.symm))
      exact ⟨e.toAddEquiv⟩
    · have : CharP K 0 := ringChar.of_eq hp
      have : CharP L 0 := ringChar.of_eq (hchar.symm.trans hp)
      have := CharP.charP_to_charZero K
      have := CharP.charP_to_charZero L
      have h1 := OMA.rank_eq_mk_aux (F := ℚ) (V := K)
      have h2 := OMA.rank_eq_mk_aux (F := ℚ) (V := L)
      obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr (h1.trans (hcard.trans h2.symm))
      exact ⟨e.toAddEquiv⟩
