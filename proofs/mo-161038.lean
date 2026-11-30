import OMAStatements.S_mo_161038

open Finset

theorem OMA.aux_sum (V : Type) [DecidableEq V] (r s : Finset V) (hr : r.Nonempty) :
    ∑ t ∈ s.powerset, (if r ⊆ t then (-1 : ℤ) ^ (t.card - 1) * (-1) ^ (r.card - 1) else 0)
      = if s = r then 1 else 0 := by
  by_cases hrs : r ⊆ s
  · rw [← Finset.sum_filter]
    have hfil : s.powerset.filter (fun t => r ⊆ t)
        = (s \ r).powerset.image (fun m => r ∪ m) := by
      ext t
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hts, hrt⟩
        refine ⟨t \ r, sdiff_subset_sdiff hts (subset_refl r), ?_⟩
        exact union_sdiff_of_subset hrt
      · rintro ⟨m, hm, rfl⟩
        exact ⟨union_subset hrs (hm.trans sdiff_subset), subset_union_left⟩
    rw [hfil, sum_image]
    · have hterm : ∀ m ∈ (s \ r).powerset,
          (-1 : ℤ) ^ ((r ∪ m).card - 1) * (-1) ^ (r.card - 1) = (-1) ^ m.card := by
        intro m hm
        have hdisj : Disjoint r m := by
          rw [mem_powerset] at hm
          exact disjoint_sdiff.mono_right hm
        rw [card_union_of_disjoint hdisj]
        obtain ⟨k, hk⟩ : ∃ k, r.card = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hr).ne'
        rw [hk, show k + 1 + m.card - 1 = k + m.card by omega, show k + 1 - 1 = k by omega,
          pow_add]
        have h1 : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; simp
        linear_combination ((-1 : ℤ) ^ m.card) * h1
      rw [sum_congr rfl hterm, sum_powerset_neg_one_pow_card]
      have hiff : (s \ r = ∅) ↔ s = r := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun h => subset_antisymm h hrs, fun h => h ▸ subset_refl _⟩
      simp only [hiff]
    · intro m1 hm1 m2 hm2 h
      have hm1' : m1 ⊆ s \ r := mem_powerset.1 (Finset.mem_coe.1 hm1)
      have hm2' : m2 ⊆ s \ r := mem_powerset.1 (Finset.mem_coe.1 hm2)
      have hd1 : Disjoint r m1 := disjoint_sdiff.mono_right hm1'
      have hd2 : Disjoint r m2 := disjoint_sdiff.mono_right hm2'
      have h' : r ∪ m1 = r ∪ m2 := h
      rw [← union_sdiff_cancel_left hd1, h', union_sdiff_cancel_left hd2]
  · rw [if_neg (by rintro rfl; exact hrs (subset_refl _))]
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg (fun h => hrs (h.trans (mem_powerset.1 ht)))]

theorem OMA.aux_key (V : Type) (K : AbstractSimplicialComplex V) (σ : K.faces) :
    OMA.S_mo_161038.I K (OMA.S_mo_161038.I K (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
  classical
  unfold OMA.S_mo_161038.I
  rw [Finsupp.linearCombination_single, one_smul, map_sum]
  simp_rw [Finsupp.linearCombination_single]
  ext ρ
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_subtype, Finset.mem_powerset]
  have hρ : (ρ.1).Nonempty := (K.isRelLowerSet_faces ρ.2).1
  have hstep := Finset.sum_subtype_eq_sum_filter (s := σ.1.powerset) (p := (· ∈ K.faces))
    (fun t : Finset V => ((-1 : ℤ) ^ (t.card - 1)) •
      (if ρ.1 ⊆ t then (-1 : ℤ) ^ (ρ.1.card - 1) else 0))
  refine hstep.trans ?_
  rw [Finset.sum_filter]
  have hrhs : (if σ = ρ then (1 : ℤ) else 0) = if σ.1 = ρ.1 then 1 else 0 := by
    simp only [Subtype.ext_iff]
  rw [hrhs, ← OMA.aux_sum V ρ.1 σ.1 hρ]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : ρ.1 ⊆ t
  · have htK : t ∈ K.faces :=
      (K.isRelLowerSet_faces σ.2).2 (mem_powerset.1 ht) (hρ.mono h)
    rw [if_pos htK, if_pos h, if_pos h, smul_eq_mul]
  · rw [if_neg h, if_neg h, smul_zero, ite_self]

theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  intro V K x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single σ a =>
    have h := OMA.aux_key V K σ
    have hs : (Finsupp.single σ a : K.faces →₀ ℤ) = a • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, h]
