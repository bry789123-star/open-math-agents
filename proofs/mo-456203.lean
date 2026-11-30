import OMAStatements.S_mo_456203

theorem OMA_aux_count (p : ℕ) [Fact p.Prime] (h : ¬ IsSquare (-1 : ZMod p)) :
    Nat.card {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} = p + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    apply h
    refine ⟨1, ?_⟩
    linear_combination (-1 : ZMod p) * h2
  have ht : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t ht
    apply h
    exact ⟨t, by linear_combination (-1 : ZMod p) * ht⟩
  let f : Option (ZMod p) → {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} := fun o =>
    match o with
    | none => ⟨(-1, 0), by ring⟩
    | some t => ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
        have := ht t
        field_simp
        ring⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro o1 o2 h12
      rcases o1 with _ | s <;> rcases o2 with _ | t
      · rfl
      · exfalso
        have ha := congrArg (fun x => x.1.1) h12
        change (-1 : ZMod p) = (1 - t ^ 2) / (1 + t ^ 2) at ha
        rw [eq_div_iff (ht t)] at ha
        apply h2
        linear_combination (-1 : ZMod p) * ha
      · exfalso
        have ha := congrArg (fun x => x.1.1) h12
        change (1 - s ^ 2) / (1 + s ^ 2) = (-1 : ZMod p) at ha
        rw [div_eq_iff (ht s)] at ha
        apply h2
        linear_combination ha
      · have ha := congrArg (fun x => x.1.1) h12
        have hb := congrArg (fun x => x.1.2) h12
        change (1 - s ^ 2) / (1 + s ^ 2) = (1 - t ^ 2) / (1 + t ^ 2) at ha
        change 2 * s / (1 + s ^ 2) = 2 * t / (1 + t ^ 2) at hb
        rw [div_eq_div_iff (ht s) (ht t)] at ha hb
        have hsq : s ^ 2 - t ^ 2 = 0 := by
          have h3 : 2 * (s ^ 2 - t ^ 2) = 0 := by linear_combination (-1 : ZMod p) * ha
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact absurd h4 h2
          · exact h4
        have h5 : 2 * (1 + s ^ 2) * (s - t) = 0 := by
          linear_combination hb + 2 * s * hsq
        have h6 : s - t = 0 := by
          rcases mul_eq_zero.1 h5 with h7 | h7
          · rcases mul_eq_zero.1 h7 with h8 | h8
            · exact absurd h8 h2
            · exact absurd h8 (ht s)
          · exact h7
        rw [sub_eq_zero.1 h6]
    · rintro ⟨⟨a, b⟩, hab⟩
      change a ^ 2 + b ^ 2 = 1 at hab
      by_cases ha : a = -1
      · refine ⟨none, ?_⟩
        apply Subtype.ext
        have hb : b = 0 := by
          have hb2 : b ^ 2 = 0 := by
            rw [ha] at hab
            linear_combination hab
          exact pow_eq_zero_iff (two_ne_zero) |>.1 hb2
        change ((-1 : ZMod p), (0 : ZMod p)) = (a, b)
        rw [ha, hb]
      · have h1a : 1 + a ≠ 0 := by
          intro h1
          apply ha
          linear_combination h1
        obtain ⟨t, ht'⟩ : ∃ t : ZMod p, t * (1 + a) = b := ⟨b / (1 + a), div_mul_cancel₀ b h1a⟩
        have key : (1 + t ^ 2) * (1 + a) = 2 := by
          have h3 : ((1 + t ^ 2) * (1 + a) - 2) * (1 + a) = 0 := by
            linear_combination hab + (t * (1 + a) + b) * ht'
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact sub_eq_zero.1 h4
          · exact absurd h4 h1a
        refine ⟨some t, ?_⟩
        apply Subtype.ext
        change ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) = (a, b)
        have e1 : (1 - t ^ 2) / (1 + t ^ 2) = a := by
          rw [div_eq_iff (ht t)]
          linear_combination (-1 : ZMod p) * key
        have e2 : 2 * t / (1 + t ^ 2) = b := by
          rw [div_eq_iff (ht t)]
          linear_combination (-t) * key + (1 + t ^ 2) * ht'
        rw [e1, e2]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 h
  have hpf : Fact p.Prime := ⟨hp⟩
  have hp2f : Fact (p + 2).Prime := ⟨hp2⟩
  refine ⟨?_, OMA_aux_count p h⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have h3 : p % 4 = 3 := by
    by_contra h3
    exact h (ZMod.exists_sq_eq_neg_one_iff.2 h3)
  omega
