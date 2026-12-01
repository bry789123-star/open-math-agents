import OMAStatements.S_mo_163875

open OMA.S_mo_163875

theorem mo163875_sInter_mem {X : Type} [TopologicalSpace X] {F : Set (Set X)}
    (hF : IsOpenFilter F) (𝒱 : Set (Set X)) (h𝒱 : 𝒱.Finite) : 𝒱 ⊆ F → ⋂₀ 𝒱 ∈ F := by
  induction 𝒱, h𝒱 using Set.Finite.induction_on with
  | empty =>
    intro _
    obtain ⟨U, hU⟩ := hF.2.1
    rw [Set.sInter_empty]
    exact hF.2.2.2.2 U hU _ isOpen_univ (Set.subset_univ _)
  | @insert a s ha hs ih =>
    intro hsub
    rw [Set.sInter_insert]
    exact hF.2.2.2.1 _ (hsub (Set.mem_insert _ _)) _
      (ih (fun x hx => hsub (Set.mem_insert_of_mem _ hx)))

theorem mo163875_exists_ultra {X : Type} [TopologicalSpace X] (G : Set (Set X))
    (hG : IsOpenFilter G) : ∃ F, G ⊆ F ∧ IsOpenUltrafilter F := by
  have hZ : ∀ c ⊆ {F : Set (Set X) | IsOpenFilter F}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {F : Set (Set X) | IsOpenFilter F}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro U ⟨F, hF, hU⟩
      exact (hc hF).1 U hU
    · obtain ⟨F, hF⟩ := hne
      obtain ⟨U, hU⟩ := (hc hF).2.1
      exact ⟨U, F, hF, hU⟩
    · rintro ⟨F, hF, h⟩
      exact (hc hF).2.2.1 h
    · rintro U ⟨F1, hF1, hU⟩ V ⟨F2, hF2, hV⟩
      rcases hchain.total hF1 hF2 with h | h
      · exact ⟨F2, hF2, (hc hF2).2.2.2.1 U (h hU) V hV⟩
      · exact ⟨F1, hF1, (hc hF1).2.2.2.1 U hU V (h hV)⟩
    · rintro U ⟨F, hF, hU⟩ V hV hUV
      exact ⟨F, hF, (hc hF).2.2.2.2 U hU V hV hUV⟩
  obtain ⟨m, hGm, hm⟩ := zorn_subset_nonempty {F : Set (Set X) | IsOpenFilter F} hZ G hG
  refine ⟨m, hGm, hm.prop, fun H hH hmH => ?_⟩
  exact Set.Subset.antisymm (hm.2 hH hmH) hmH

theorem OMA.solution : type_of% @OMA.S_mo_163875.main := by
  intro X _
  tfae_have 1 → 2 := by
    intro h1 𝒰 hopen hfip
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcov : ⋃₀ (compl '' 𝒰) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      have hx : x ∉ ⋂₀ 𝒰 := by simp [hne]
      rw [Set.mem_sInter] at hx
      push_neg at hx
      obtain ⟨U, hU, hxU⟩ := hx
      exact ⟨Uᶜ, ⟨U, hU, rfl⟩, hxU⟩
    obtain ⟨𝒟, h𝒟sub, h𝒟fin, h𝒟cov⟩ := h1 (compl '' 𝒰)
      (by rintro _ ⟨U, hU, rfl⟩; exact (hopen U hU).isClosed_compl) hcov
    have hsub : compl '' 𝒟 ⊆ 𝒰 := by
      rintro _ ⟨D, hD, rfl⟩
      obtain ⟨U, hU, rfl⟩ := h𝒟sub hD
      simpa using hU
    obtain ⟨x, hx⟩ := hfip _ hsub (h𝒟fin.image _)
    have hx2 : x ∈ ⋃₀ 𝒟 := by rw [h𝒟cov]; exact Set.mem_univ x
    obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.1 hx2
    exact hx Dᶜ ⟨D, hD, rfl⟩ hxD
  tfae_have 2 → 3 := by
    intro h2 F hF
    refine h2 F hF.1 (fun 𝒱 hsub hfin => ?_)
    have hmem := mo163875_sInter_mem hF 𝒱 hfin hsub
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h] at hmem
    exact hF.2.2.1 hmem
  tfae_have 3 → 4 := fun h3 F hF => h3 F hF.1
  tfae_have 4 → 5 := by
    intro h4
    by_contra hno
    push_neg at hno
    let G : Set (Set X) := {U | IsOpen U ∧ ∃ S : Set X, S.Finite ∧ (closure S)ᶜ ⊆ U}
    have hG : IsOpenFilter G := by
      refine ⟨fun U hU => hU.1, ⟨Set.univ, isOpen_univ, ∅, Set.finite_empty,
        Set.subset_univ _⟩, ?_, ?_, ?_⟩
      · rintro ⟨-, S, hS, hsub⟩
        apply hno S hS
        rw [dense_iff_closure_eq]
        apply Set.eq_univ_of_forall
        intro x
        by_contra hx
        simpa using hsub hx
      · rintro U ⟨hU, S, hS, hSU⟩ V ⟨hV, T, hT, hTV⟩
        refine ⟨hU.inter hV, S ∪ T, hS.union hT, ?_⟩
        rw [closure_union, Set.compl_union]
        exact Set.inter_subset_inter hSU hTV
      · rintro U ⟨hU, S, hS, hSU⟩ V hV hUV
        exact ⟨hV, S, hS, hSU.trans hUV⟩
    obtain ⟨F, hGF, hF⟩ := mo163875_exists_ultra G hG
    obtain ⟨x, hx⟩ := h4 F hF
    have hmem : (closure {x})ᶜ ∈ F :=
      hGF ⟨isClosed_closure.isOpen_compl, {x}, Set.finite_singleton x, le_rfl⟩
    exact hx _ hmem (subset_closure (Set.mem_singleton x))
  tfae_have 5 → 1 := by
    rintro ⟨S, hS, hd⟩ 𝒞 hcl hcov
    have hex : ∀ s : X, ∃ C ∈ 𝒞, s ∈ C := by
      intro s
      have hs : s ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ s
      obtain ⟨C, hC, hsC⟩ := Set.mem_sUnion.1 hs
      exact ⟨C, hC, hsC⟩
    choose f hf hsf using hex
    refine ⟨f '' S, ?_, hS.image f, ?_⟩
    · rintro _ ⟨s, -, rfl⟩
      exact hf s
    · apply Set.eq_univ_of_univ_subset
      rw [← hd.closure_eq]
      apply closure_minimal
      · intro s hs
        exact Set.mem_sUnion.2 ⟨f s, ⟨s, hs, rfl⟩, hsf s⟩
      · rw [Set.sUnion_image]
        exact hS.isClosed_biUnion fun s _ => hcl _ (hf s)
  tfae_finish
