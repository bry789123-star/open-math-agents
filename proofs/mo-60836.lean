import OMAStatements.S_mo_60836

open scoped commutatorElement

namespace MO60836

variable {G : Type*} [Group G]

/-- If `C` commutes with `A` and `B` and `B * A = C * A * B`, then `(A B)^3 = A^3 B^3 C^3`. -/
lemma word3 {H : Type*} [Group H] (A B C : H) (h1 : B * A = C * A * B) (hCA : C * A = A * C)
    (hCB : C * B = B * C) : (A * B) ^ 3 = A ^ 3 * B ^ 3 * C ^ 3 := by
  have hc : C ^ 3 * (A ^ 3 * B ^ 3) = A ^ 3 * B ^ 3 * C ^ 3 :=
    (((show Commute C A from hCA).pow_pow 3 3).mul_right
      ((show Commute C B from hCB).pow_pow 3 3)).eq
  calc (A * B) ^ 3 = A * (B * A) * (B * A) * B := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = A * (C * A * B) * (C * A * B) * B := by rw [h1]
    _ = (A * C) * A * (B * C) * A * B * B := by group
    _ = (C * A) * A * (C * B) * A * B * B := by rw [← hCA, ← hCB]
    _ = C * A * (A * C) * (B * A) * B * B := by group
    _ = C * A * (C * A) * (C * A * B) * B * B := by rw [← hCA, h1]
    _ = C * (A * C) * (A * C) * A * B * B * B := by group
    _ = C * (C * A) * (C * A) * A * B * B * B := by rw [← hCA]
    _ = C * C * (A * C) * A * A * B * B * B := by group
    _ = C * C * (C * A) * A * A * B * B * B := by rw [← hCA]
    _ = C ^ 3 * (A ^ 3 * B ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = A ^ 3 * B ^ 3 * C ^ 3 := hc

/-- Elements of `γ₂` are central modulo `γ₃`. -/
lemma comm_mk (c g : G) (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) c *
        QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) g =
      QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) g *
        QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) c := by
  rw [← map_mul, ← map_mul, MonoidHom.eq_iff, QuotientGroup.ker_mk']
  have h : ⁅c⁻¹, g⁻¹⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (inv_mem hc) (Subgroup.mem_top _)
  have e : (g * c)⁻¹ * (c * g) = ⁅c⁻¹, g⁻¹⁆ := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact h

lemma aux (a b c : G) (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (h : b * a = c * a * b ∨ b * a = a * b * c) :
    ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries 2, (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 * g := by
  refine ⟨(a ^ 3 * b ^ 3 * c ^ 3)⁻¹ * (a * b) ^ 3, ?_, by group⟩
  have key : QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) ((a * b) ^ 3) =
      QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) (a ^ 3 * b ^ 3 * c ^ 3) := by
    simp only [map_mul, map_pow]
    apply word3
    · rcases h with h | h
      · have e : QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) (b * a) =
            QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) (c * a * b) := by rw [h]
        simpa only [map_mul] using e
      · have e : QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) (b * a) =
            QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2) (a * b * c) := by rw [h]
        rw [map_mul _ (a * b) c, ← comm_mk c (a * b) hc] at e
        rw [mul_assoc]
        simpa only [map_mul] using e
    · exact comm_mk c a hc
    · exact comm_mk c b hc
  rw [← QuotientGroup.ker_mk' ((⊤ : Subgroup G).lowerCentralSeries 2), MonoidHom.mem_ker,
    map_mul, map_inv, inv_mul_eq_one]
  exact key.symm

end MO60836

open MO60836 OMA.S_mo_60836

theorem OMA.solution : type_of% @OMA.S_mo_60836.main := by
  refine ⟨?_, ?_⟩
  · apply aux a b (b⁻¹ * a⁻¹ * b * a) _ (Or.inr (by group))
    have e : b⁻¹ * a⁻¹ * b * a = ⁅b⁻¹, a⁻¹⁆ := by
      rw [commutatorElement_def, inv_inv, inv_inv]
    rw [e, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · apply aux a b (b * a * b⁻¹ * a⁻¹) _ (Or.inl (by group))
    have e : b * a * b⁻¹ * a⁻¹ = ⁅b, a⁆ := by
      rw [commutatorElement_def]
    rw [e, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
