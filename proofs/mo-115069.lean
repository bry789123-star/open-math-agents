import OMAStatements.S_mo_115069

open Finset

theorem OMA.sunflower_aux (α : Type) [DecidableEq α] (k : ℕ) (hk : 1 ≤ k) :
    ∀ (s : ℕ) (F : Finset (Finset α)), (∀ A ∈ F, A.card = s) →
    s.factorial * (k - 1) ^ s < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := by
  classical
  intro s
  induction s with
  | zero =>
    intro F hF hcard
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      have h0 := hF A hA
      rw [mem_singleton]
      exact card_eq_zero.mp h0
    have hle := card_le_card hsub
    simp at hcard hle
    omega
  | succ s ih =>
    intro F hF hcard
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image
      (F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)) card
      ⟨∅, by simp⟩
    have hDF : D ⊆ F := mem_powerset.mp (mem_filter.mp hDP).1
    have hDdisj := (mem_filter.mp hDP).2
    by_cases hDk : k ≤ D.card
    · obtain ⟨S, hSD, hSk⟩ := exists_subset_card_eq hDk
      refine ⟨S, hSD.trans hDF, hSk, ∅, ?_⟩
      intro A hA B hB hAB
      exact disjoint_iff_inter_eq_empty.mp (hDdisj A (hSD hA) B (hSD hB) hAB)
    · push Not at hDk
      have hU : (D.biUnion id).card ≤ (k - 1) * (s + 1) := by
        calc (D.biUnion id).card ≤ ∑ A ∈ D, (id A).card := card_biUnion_le
          _ = ∑ A ∈ D, (s + 1) := by
              apply sum_congr rfl
              intro A hA
              exact hF A (hDF hA)
          _ = D.card * (s + 1) := by simp
          _ ≤ (k - 1) * (s + 1) := by
              apply Nat.mul_le_mul_right
              omega
      have hmeet : ∀ A ∈ F, ∃ x ∈ D.biUnion id, x ∈ A := by
        intro A hA
        by_contra hcon
        push Not at hcon
        have hAD : A ∉ D := by
          intro hAD
          have hAne : A.Nonempty := by
            rw [← card_pos, hF A hA]
            omega
          obtain ⟨x, hx⟩ := hAne
          exact hcon x (mem_biUnion.mpr ⟨A, hAD, hx⟩) hx
        have hins : insert A D ∈
            F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) := by
          rw [mem_filter, mem_powerset]
          refine ⟨insert_subset hA hDF, ?_⟩
          intro B hB C hC hBC
          rw [mem_insert] at hB hC
          rcases hB with hB | hB <;> rcases hC with hC | hC
          · exact absurd (hB.trans hC.symm) hBC
          · subst hB
            rw [disjoint_left]
            intro x hxB hxC
            exact hcon x (mem_biUnion.mpr ⟨C, hC, hxC⟩) hxB
          · subst hC
            rw [disjoint_left]
            intro x hxB hxC
            exact hcon x (mem_biUnion.mpr ⟨B, hB, hxB⟩) hxC
          · exact hDdisj B hB C hC hBC
        have hmax := hDmax _ hins
        rw [card_insert_of_notMem hAD] at hmax
        omega
      have hex : ∃ x ∈ D.biUnion id,
          s.factorial * (k - 1) ^ s < (F.filter (fun A => x ∈ A)).card := by
        by_contra hcon
        push Not at hcon
        have h1 : F ⊆ (D.biUnion id).biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hmeet A hA
          exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hA, hxA⟩⟩
        have h2 : F.card ≤ (D.biUnion id).card * (s.factorial * (k - 1) ^ s) := by
          calc F.card
              ≤ ((D.biUnion id).biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
                card_le_card h1
            _ ≤ ∑ x ∈ D.biUnion id, (F.filter (fun A => x ∈ A)).card := card_biUnion_le
            _ ≤ ∑ x ∈ D.biUnion id, (s.factorial * (k - 1) ^ s) := sum_le_sum hcon
            _ = (D.biUnion id).card * (s.factorial * (k - 1) ^ s) := by simp
        have h3 : (D.biUnion id).card * (s.factorial * (k - 1) ^ s)
            ≤ (s + 1).factorial * (k - 1) ^ (s + 1) := by
          calc (D.biUnion id).card * (s.factorial * (k - 1) ^ s)
              ≤ ((k - 1) * (s + 1)) * (s.factorial * (k - 1) ^ s) :=
                Nat.mul_le_mul_right _ hU
            _ = (s + 1).factorial * (k - 1) ^ (s + 1) := by
                rw [Nat.factorial_succ, pow_succ]
                ring
        omega
      obtain ⟨x, hxU, hx⟩ := hex
      have hinj : Set.InjOn (fun A : Finset α => A.erase x)
          (F.filter (fun A => x ∈ A) : Finset (Finset α)) := by
        intro A hA B hB hAB
        rw [mem_coe, mem_filter] at hA hB
        have h := congrArg (insert x) hAB
        simpa [insert_erase hA.2, insert_erase hB.2] using h
      have hFxcard : ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)).card
          = (F.filter (fun A => x ∈ A)).card := card_image_of_injOn hinj
      have hFxunif : ∀ B ∈ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x),
          B.card = s := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        rw [mem_filter] at hA
        rw [card_erase_of_mem hA.2, hF A hA.1]
        rfl
      obtain ⟨S', hS'sub, hS'card, Y, hY⟩ :=
        ih ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)) hFxunif
          (by rw [hFxcard]; exact hx)
      have hxnot : ∀ B ∈ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x),
          x ∉ B := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        exact notMem_erase x A
      have hinsF : ∀ B ∈ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x),
          insert x B ∈ F := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        rw [mem_filter] at hA
        rw [insert_erase hA.2]
        exact hA.1
      refine ⟨S'.image (insert x), ?_, ?_, insert x Y, ?_⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
        exact hinsF B (hS'sub hB)
      · rw [card_image_of_injOn, hS'card]
        intro B hB C hC hBC
        have hxB := hxnot B (hS'sub hB)
        have hxC := hxnot C (hS'sub hC)
        have h := congrArg (fun T => erase T x) hBC
        simpa [erase_insert hxB, erase_insert hxC] using h
      · intro A hA B hB hAB
        obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
        have hne : A' ≠ B' := fun h => hAB (by rw [h])
        rw [← insert_inter_distrib, hY A' hA' B' hB' hne]

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k F hF hcard
  by_cases hk : k = 0
  · subst hk
    exact ⟨∅, empty_subset _, card_empty, ∅, by simp⟩
  · exact OMA.sunflower_aux α k (Nat.pos_of_ne_zero hk) s F hF hcard
