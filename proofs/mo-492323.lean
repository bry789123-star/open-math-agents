import OMAStatements.S_mo_492323

open OMA.S_mo_492323

-- the wedge Z × {w₀} ∪ {z₁} × Z' inside Z × Z', as a plain type (topology given separately)
def GlueMo (Z Z' : Type) (z₁ : Z) (w₀ : Z') : Type := {p : Z × Z' // p.2 = w₀ ∨ p.1 = z₁}

def gvalMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (a : GlueMo Z Z' z₁ w₀) : Z × Z' :=
  Subtype.val (p := fun p : Z × Z' => p.2 = w₀ ∨ p.1 = z₁) a

theorem gpropMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (a : GlueMo Z Z' z₁ w₀) :
    (gvalMo z₁ w₀ a).2 = w₀ ∨ (gvalMo z₁ w₀ a).1 = z₁ :=
  Subtype.property (p := fun p : Z × Z' => p.2 = w₀ ∨ p.1 = z₁) a

theorem gextMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (a b : GlueMo Z Z' z₁ w₀)
    (h : gvalMo z₁ w₀ a = gvalMo z₁ w₀ b) : a = b :=
  Subtype.ext (p := fun p : Z × Z' => p.2 = w₀ ∨ p.1 = z₁) h

def gi1Mo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (z : Z) : GlueMo Z Z' z₁ w₀ :=
  (⟨(z, w₀), Or.inl rfl⟩ : {p : Z × Z' // p.2 = w₀ ∨ p.1 = z₁})

def gi2Mo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (z' : Z') : GlueMo Z Z' z₁ w₀ :=
  (⟨(z₁, z'), Or.inr rfl⟩ : {p : Z × Z' // p.2 = w₀ ∨ p.1 = z₁})

theorem gval_i1Mo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (z : Z) :
    gvalMo z₁ w₀ (gi1Mo z₁ w₀ z) = (z, w₀) := rfl

theorem gval_i2Mo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (z' : Z') :
    gvalMo z₁ w₀ (gi2Mo z₁ w₀ z') = (z₁, z') := rfl

theorem gcoverMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (a : GlueMo Z Z' z₁ w₀) :
    (∃ z, a = gi1Mo z₁ w₀ z) ∨ (∃ z', a = gi2Mo z₁ w₀ z') := by
  rcases gpropMo z₁ w₀ a with h | h
  · left
    exact ⟨(gvalMo z₁ w₀ a).1, gextMo _ _ _ _ (Prod.ext rfl h)⟩
  · right
    exact ⟨(gvalMo z₁ w₀ a).2, gextMo _ _ _ _ (Prod.ext h rfl)⟩

theorem gi1_injMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (u z : Z)
    (h : gi1Mo z₁ w₀ u = gi1Mo z₁ w₀ z) : u = z := by
  have := congrArg (gvalMo z₁ w₀) h
  rw [gval_i1Mo, gval_i1Mo] at this
  exact (Prod.mk.inj this).1

theorem gi2_injMo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (u z : Z')
    (h : gi2Mo z₁ w₀ u = gi2Mo z₁ w₀ z) : u = z := by
  have := congrArg (gvalMo z₁ w₀) h
  rw [gval_i2Mo, gval_i2Mo] at this
  exact (Prod.mk.inj this).2

theorem gi12Mo {Z Z' : Type} (z₁ : Z) (w₀ : Z') (u : Z') (z : Z)
    (h : gi2Mo z₁ w₀ u = gi1Mo z₁ w₀ z) : z = z₁ ∧ u = w₀ := by
  have := congrArg (gvalMo z₁ w₀) h
  rw [gval_i1Mo, gval_i2Mo] at this
  exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2⟩

def gtopMo (Z Z' : Type) [TopologicalSpace Z] [TopologicalSpace Z'] (z₁ : Z) (w₀ : Z') :
    TopologicalSpace (GlueMo Z Z' z₁ w₀) :=
  TopologicalSpace.coinduced (gi1Mo z₁ w₀) inferInstance ⊔
    TopologicalSpace.coinduced (gi2Mo z₁ w₀) inferInstance

theorem gopenMo (Z Z' : Type) [TopologicalSpace Z] [TopologicalSpace Z'] (z₁ : Z) (w₀ : Z')
    (U : Set Z) (U' : Set Z') (hU : IsOpen U) (hU' : IsOpen U') (hiff : z₁ ∈ U ↔ w₀ ∈ U') :
    @IsOpen _ (gtopMo Z Z' z₁ w₀) (gi1Mo z₁ w₀ '' U ∪ gi2Mo z₁ w₀ '' U') := by
  apply isOpen_sup.mpr
  constructor
  · apply isOpen_coinduced.mpr
    have : gi1Mo z₁ w₀ ⁻¹' (gi1Mo z₁ w₀ '' U ∪ gi2Mo z₁ w₀ '' U') = U := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨u, hu, he⟩ | ⟨u', hu', he⟩)
        · rw [← gi1_injMo z₁ w₀ u z he]; exact hu
        · obtain ⟨h1, h2⟩ := gi12Mo z₁ w₀ u' z he
          rw [h1]; rw [h2] at hu'; exact hiff.mpr hu'
      · intro hz
        exact Or.inl ⟨z, hz, rfl⟩
    rw [this]; exact hU
  · apply isOpen_coinduced.mpr
    have : gi2Mo z₁ w₀ ⁻¹' (gi1Mo z₁ w₀ '' U ∪ gi2Mo z₁ w₀ '' U') = U' := by
      ext z'
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨u, hu, he⟩ | ⟨u', hu', he⟩)
        · obtain ⟨h1, h2⟩ := gi12Mo z₁ w₀ z' u he.symm
          rw [h2]; rw [h1] at hu; exact hiff.mp hu
        · rw [← gi2_injMo z₁ w₀ u' z' he]; exact hu'
      · intro hz
        exact Or.inr ⟨z', hz, rfl⟩
    rw [this]; exact hU'

theorem chSymmMo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : CHomotopic f g) : CHomotopic g f := by
  obtain ⟨Z, tZ, hc, z₀, z₁, h, hf, hg⟩ := h
  exact ⟨Z, tZ, hc, z₁, z₀, h, hg, hf⟩

theorem chOfEqMo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f₁ f₂ g₁ g₂ : C(X, Y)}
    (e₁ : f₁ = f₂) (e₂ : g₁ = g₂) (h : CHomotopic f₁ g₁) : CHomotopic f₂ g₂ := e₁ ▸ e₂ ▸ h

theorem chCompLeftMo {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (k : C(Y, W)) {f g : C(X, Y)} (h : CHomotopic f g) :
    CHomotopic (k.comp f) (k.comp g) := by
  obtain ⟨Z, tZ, hc, z₀, z₁, h, hf, hg⟩ := h
  refine ⟨Z, tZ, hc, z₀, z₁, k.comp h, fun x => ?_, fun x => ?_⟩
  · simp [hf]
  · simp [hg]

theorem chCompRightMo {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (k : C(W, X)) {f g : C(X, Y)} (h : CHomotopic f g) :
    CHomotopic (f.comp k) (g.comp k) := by
  obtain ⟨Z, tZ, hc, z₀, z₁, h, hf, hg⟩ := h
  refine ⟨Z, tZ, hc, z₀, z₁, ⟨fun p => h (p.1, k p.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩
  · simp [hf]
  · simp [hg]

theorem chTransMo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g k : C(X, Y)}
    (h₁ : CHomotopic f g) (h₂ : CHomotopic g k) : CHomotopic f k := by
  classical
  obtain ⟨Z, tZ, hZc, z₀, z₁, h, hf, hg⟩ := h₁
  obtain ⟨Z', tZ', hZc', w₀, w₁, h', hg', hk⟩ := h₂
  letI tA : TopologicalSpace (GlueMo Z Z' z₁ w₀) := gtopMo Z Z' z₁ w₀
  let H : GlueMo Z Z' z₁ w₀ × X → Y := fun q =>
    if (gvalMo z₁ w₀ q.1).2 = w₀ then h ((gvalMo z₁ w₀ q.1).1, q.2)
    else h' ((gvalMo z₁ w₀ q.1).2, q.2)
  have H1 : ∀ z x, H (gi1Mo z₁ w₀ z, x) = h (z, x) := by
    intro z x
    simp [H, gval_i1Mo]
  have H2 : ∀ z' x, H (gi2Mo z₁ w₀ z', x) = h' (z', x) := by
    intro z' x
    by_cases hz : z' = w₀
    · rw [hz]
      simp [H, gval_i2Mo, hg, hg']
    · simp [H, gval_i2Mo, hz]
  have hi1 : Continuous (gi1Mo z₁ w₀ : Z → GlueMo Z Z' z₁ w₀) :=
    continuous_iff_coinduced_le.mpr le_sup_left
  have hi2 : Continuous (gi2Mo z₁ w₀ : Z' → GlueMo Z Z' z₁ w₀) :=
    continuous_iff_coinduced_le.mpr le_sup_right
  have hconn : ConnectedSpace (GlueMo Z Z' z₁ w₀) := by
    rw [connectedSpace_iff_univ]
    have hu : (Set.univ : Set (GlueMo Z Z' z₁ w₀)) =
        Set.range (gi1Mo z₁ w₀) ∪ Set.range (gi2Mo z₁ w₀) := by
      ext a
      simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
      rcases gcoverMo z₁ w₀ a with ⟨z, hz⟩ | ⟨z', hz'⟩
      · exact Or.inl ⟨z, hz.symm⟩
      · exact Or.inr ⟨z', hz'.symm⟩
    rw [hu]
    apply IsConnected.union
    · exact ⟨gi1Mo z₁ w₀ z₁, ⟨z₁, rfl⟩, ⟨w₀, gextMo _ _ _ _ rfl⟩⟩
    · exact isConnected_range hi1
    · exact isConnected_range hi2
  have boxh : ∀ (V : Set Y), IsOpen V → ∀ z x, h (z, x) ∈ V →
      ∃ U N, IsOpen U ∧ IsOpen N ∧ z ∈ U ∧ x ∈ N ∧ ∀ u ∈ U, ∀ n ∈ N, h (u, n) ∈ V := by
    intro V hV z x hzx
    have ho : IsOpen ((fun p => h p) ⁻¹' V) := hV.preimage h.continuous
    obtain ⟨U, N, hU, hN, hzU, hxN, hsub⟩ := isOpen_prod_iff.mp ho z x hzx
    exact ⟨U, N, hU, hN, hzU, hxN, fun u hu n hn => hsub (Set.mk_mem_prod hu hn)⟩
  have boxh' : ∀ (V : Set Y), IsOpen V → ∀ z x, h' (z, x) ∈ V →
      ∃ U N, IsOpen U ∧ IsOpen N ∧ z ∈ U ∧ x ∈ N ∧ ∀ u ∈ U, ∀ n ∈ N, h' (u, n) ∈ V := by
    intro V hV z x hzx
    have ho : IsOpen ((fun p => h' p) ⁻¹' V) := hV.preimage h'.continuous
    obtain ⟨U, N, hU, hN, hzU, hxN, hsub⟩ := isOpen_prod_iff.mp ho z x hzx
    exact ⟨U, N, hU, hN, hzU, hxN, fun u hu n hn => hsub (Set.mk_mem_prod hu hn)⟩
  -- a box of the glued form lies in the preimage
  have boxsub : ∀ (V : Set Y) (U : Set Z) (U' : Set Z') (N N' : Set X),
      (∀ u ∈ U, ∀ n ∈ N, h (u, n) ∈ V) → (∀ u ∈ U', ∀ n ∈ N', h' (u, n) ∈ V) →
      (gi1Mo z₁ w₀ '' U ∪ gi2Mo z₁ w₀ '' U') ×ˢ (N ∩ N') ⊆ H ⁻¹' V := by
    intro V U U' N N' hs hs'
    rintro ⟨b, y⟩ ⟨hb, hy1, hy2⟩
    rcases hb with ⟨u, hu, rfl⟩ | ⟨u', hu', rfl⟩
    · show H (gi1Mo z₁ w₀ u, y) ∈ V
      rw [H1]; exact hs u hu y hy1
    · show H (gi2Mo z₁ w₀ u', y) ∈ V
      rw [H2]; exact hs' u' hu' y hy2
  have hHc : Continuous H := by
    rw [continuous_def]
    intro V hV
    rw [isOpen_prod_iff]
    intro a x hax
    rcases gcoverMo z₁ w₀ a with ⟨z, rfl⟩ | ⟨z', rfl⟩
    · have hzx : h (z, x) ∈ V := by
        have : H (gi1Mo z₁ w₀ z, x) ∈ V := hax
        rwa [H1] at this
      obtain ⟨U, N, hU, hN, hzU, hxN, hs⟩ := boxh V hV z x hzx
      by_cases hz1 : z₁ ∈ U
      · have hw : h' (w₀, x) ∈ V := by rw [hg', ← hg]; exact hs z₁ hz1 x hxN
        obtain ⟨U', N', hU', hN', hwU', hxN', hs'⟩ := boxh' V hV w₀ x hw
        exact ⟨_, _, gopenMo Z Z' z₁ w₀ U U' hU hU' ⟨fun _ => hwU', fun _ => hz1⟩,
          hN.inter hN', Or.inl ⟨z, hzU, rfl⟩, ⟨hxN, hxN'⟩, boxsub V U U' N N' hs hs'⟩
      · refine ⟨_, _, gopenMo Z Z' z₁ w₀ U ∅ hU isOpen_empty
          ⟨fun hh => absurd hh hz1, fun hh => absurd hh (Set.notMem_empty _)⟩,
          hN.inter isOpen_univ, Or.inl ⟨z, hzU, rfl⟩, ⟨hxN, Set.mem_univ _⟩,
          boxsub V U ∅ N Set.univ hs (fun u hu => absurd hu (Set.notMem_empty _))⟩
    · have hzx : h' (z', x) ∈ V := by
        have : H (gi2Mo z₁ w₀ z', x) ∈ V := hax
        rwa [H2] at this
      obtain ⟨U', N', hU', hN', hzU', hxN', hs'⟩ := boxh' V hV z' x hzx
      by_cases hw0 : w₀ ∈ U'
      · have hz : h (z₁, x) ∈ V := by rw [hg, ← hg']; exact hs' w₀ hw0 x hxN'
        obtain ⟨U, N, hU, hN, hzU, hxN, hs⟩ := boxh V hV z₁ x hz
        exact ⟨_, _, gopenMo Z Z' z₁ w₀ U U' hU hU' ⟨fun _ => hw0, fun _ => hzU⟩,
          hN.inter hN', Or.inr ⟨z', hzU', rfl⟩, ⟨hxN, hxN'⟩, boxsub V U U' N N' hs hs'⟩
      · refine ⟨_, _, gopenMo Z Z' z₁ w₀ ∅ U' isOpen_empty hU'
          ⟨fun hh => absurd hh (Set.notMem_empty _), fun hh => absurd hh hw0⟩,
          isOpen_univ.inter hN', Or.inr ⟨z', hzU', rfl⟩, ⟨Set.mem_univ _, hxN'⟩,
          boxsub V ∅ U' Set.univ N' (fun u hu => absurd hu (Set.notMem_empty _)) hs'⟩
  refine ⟨GlueMo Z Z' z₁ w₀, tA, hconn, gi1Mo z₁ w₀ z₀, gi2Mo z₁ w₀ w₁, ⟨H, hHc⟩,
    fun x => ?_, fun x => ?_⟩
  · show H (gi1Mo z₁ w₀ z₀, x) = f x
    rw [H1, hf]
  · show H (gi2Mo z₁ w₀ w₁, x) = k x
    rw [H2, hk]

theorem OMA.solution : type_of% @OMA.S_mo_492323.main := by
  intro X Y W _ _ _ f g
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f', hf1, hf2⟩ ⟨g', hg1, hg2⟩
    refine ⟨f'.comp g', ?_, ?_⟩
    · have a : CHomotopic ((g.comp f).comp (f'.comp g')) (g.comp g') :=
        chOfEqMo (by ext; rfl) (by ext; rfl) (chCompRightMo g' (chCompLeftMo g hf1))
      exact chTransMo a hg1
    · have a : CHomotopic ((f'.comp g').comp (g.comp f)) (f'.comp f) :=
        chOfEqMo (by ext; rfl) (by ext; rfl) (chCompRightMo f (chCompLeftMo f' hg2))
      exact chTransMo a hf2
  · rintro ⟨f', hf1, hf2⟩ ⟨k, hk1, hk2⟩
    refine ⟨f.comp k, chOfEqMo (by ext; rfl) rfl hk1, ?_⟩
    have s1 : CHomotopic ((f.comp k).comp g) (((f.comp k).comp g).comp (f.comp f')) :=
      chOfEqMo (by ext; rfl) rfl (chCompLeftMo ((f.comp k).comp g) (chSymmMo hf1))
    have s2 : CHomotopic (((f.comp k).comp g).comp (f.comp f')) (f.comp f') :=
      chOfEqMo (by ext; rfl) (by ext; rfl) (chCompLeftMo f (chCompRightMo f' hk2))
    exact chTransMo s1 (chTransMo s2 hf1)
  · rintro ⟨g', hg1, hg2⟩ ⟨k, hk1, hk2⟩
    refine ⟨k.comp g, ?_, chOfEqMo (by ext; rfl) rfl hk2⟩
    have s1 : CHomotopic (f.comp (k.comp g)) ((g'.comp g).comp (f.comp (k.comp g))) :=
      chOfEqMo (by ext; rfl) rfl (chCompRightMo (f.comp (k.comp g)) (chSymmMo hg2))
    have s2 : CHomotopic ((g'.comp g).comp (f.comp (k.comp g))) (g'.comp g) :=
      chOfEqMo (by ext; rfl) (by ext; rfl) (chCompLeftMo g' (chCompRightMo g hk1))
    exact chTransMo s1 (chTransMo s2 hg2)
