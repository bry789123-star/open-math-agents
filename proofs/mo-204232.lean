import OMAStatements.S_mo_204232

open TensorProduct

namespace OMA.P_mo_204232

open OMA.S_mo_204232

section

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem sharp_apply' (c : V ⊗[K] W) (α : Module.Dual K V) :
    sharp c α = TensorProduct.lid K W (TensorProduct.map α LinearMap.id c) := rfl

theorem flat_apply' (c : V ⊗[K] W) (β : Module.Dual K W) :
    flat c β = TensorProduct.rid K V (TensorProduct.map LinearMap.id β c) := rfl

theorem key (c : V ⊗[K] W) (α : Module.Dual K V) (β : Module.Dual K W) :
    α (flat c β) = β (sharp c α) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [sharp_apply', flat_apply']
  | tmul x y => simp [sharp_apply', flat_apply', mul_comm]
  | add x y hx hy =>
    simp only [sharp_apply', flat_apply', map_add] at hx hy ⊢
    rw [hx, hy]

theorem exists_left (c : V ⊗[K] W) (B : Submodule K W) (h : ∀ α, sharp c α ∈ B) :
    ∃ c1 : V ⊗[K] B, LinearMap.lTensor V B.subtype c1 = c := by
  classical
  let ℬ := Module.Basis.ofVectorSpace K V
  have hg : ∀ i, TensorProduct.equivFinsuppOfBasisLeft ℬ c i = sharp c (ℬ.coord i) := by
    intro i
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
    rfl
  refine ⟨(TensorProduct.equivFinsuppOfBasisLeft ℬ c).sum
    (fun i _ => ℬ i ⊗ₜ[K] (⟨sharp c (ℬ.coord i), h _⟩ : B)), ?_⟩
  rw [map_finsuppSum]
  conv_rhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft ℬ).symm_apply_apply c]
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  apply Finsupp.sum_congr
  intro i _
  simp [hg]

theorem exists_right (c : V ⊗[K] W) (A : Submodule K V) (h : ∀ β, flat c β ∈ A) :
    ∃ c1 : A ⊗[K] W, LinearMap.rTensor W A.subtype c1 = c := by
  classical
  let 𝒞 := Module.Basis.ofVectorSpace K W
  have hg : ∀ i, TensorProduct.equivFinsuppOfBasisRight 𝒞 c i = flat c (𝒞.coord i) := by
    intro i
    rw [TensorProduct.equivFinsuppOfBasisRight_apply]
    rfl
  refine ⟨(TensorProduct.equivFinsuppOfBasisRight 𝒞 c).sum
    (fun i _ => (⟨flat c (𝒞.coord i), h _⟩ : A) ⊗ₜ[K] 𝒞 i), ?_⟩
  rw [map_finsuppSum]
  conv_rhs => rw [← (TensorProduct.equivFinsuppOfBasisRight 𝒞).symm_apply_apply c]
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  apply Finsupp.sum_congr
  intro i _
  simp [hg]

theorem sharp_rTensor (A : Submodule K V) (x : A ⊗[K] W) (α : Module.Dual K V) :
    sharp (LinearMap.rTensor W A.subtype x) α = sharp x (α.comp A.subtype) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [sharp_apply']
  | tmul x y => simp [sharp_apply']
  | add x y hx hy =>
    simp only [sharp_apply', map_add] at hx hy ⊢
    rw [hx, hy]

end

section

variable {K M N V W : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem L1 (x : M ⊗[K] N) (f : M →ₗ[K] V) (g : N →ₗ[K] W) (α : Module.Dual K V) :
    g (TensorProduct.lid K N (TensorProduct.map (α.comp f) LinearMap.id x)) =
      TensorProduct.lid K W (TensorProduct.map α LinearMap.id (TensorProduct.map f g x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem L2 (x : M ⊗[K] N) (f : M →ₗ[K] V) (g : N →ₗ[K] W) (β : Module.Dual K W) :
    f (TensorProduct.rid K M (TensorProduct.map LinearMap.id (β.comp g) x)) =
      TensorProduct.rid K V (TensorProduct.map LinearMap.id β (TensorProduct.map f g x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem L3 (x : M ⊗[K] N) (φ : Module.Dual K M) (ψ : Module.Dual K N) :
    ψ (TensorProduct.lid K N (TensorProduct.map φ LinearMap.id x)) =
      φ (TensorProduct.rid K M (TensorProduct.map LinearMap.id ψ x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end

section

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem main_aux (c : V ⊗[K] W) :
    ∃ (c' : LinearMap.range (flat c) ⊗[K] LinearMap.range (sharp c))
      (ε : LinearMap.range (sharp c) →ₗ[K] LinearMap.range (flat c) →ₗ[K] K),
      TensorProduct.map (LinearMap.range (flat c)).subtype
          (LinearMap.range (sharp c)).subtype c' = c ∧
      (∀ a, TensorProduct.rid K _ (TensorProduct.map LinearMap.id (ε.flip a) c') = a) ∧
      (∀ b, TensorProduct.lid K _ (TensorProduct.map (ε b) LinearMap.id c') = b) ∧
      Function.Bijective ε ∧ Function.Bijective ε.flip := by
  classical
  obtain ⟨c1, hc1⟩ := exists_right c (LinearMap.range (flat c)) (fun β => LinearMap.mem_range_self _ β)
  have h2 : ∀ α : Module.Dual K (LinearMap.range (flat c)),
      sharp c1 α ∈ LinearMap.range (sharp c) := by
    intro α
    obtain ⟨α', hα'⟩ := LinearMap.exists_extend α
    rw [LinearMap.mem_range]
    refine ⟨α', ?_⟩
    rw [← hα', ← sharp_rTensor, hc1]
  obtain ⟨c', hc'⟩ := exists_left c1 (LinearMap.range (sharp c)) h2
  have hmap : TensorProduct.map (LinearMap.range (flat c)).subtype
      (LinearMap.range (sharp c)).subtype c' = c := by
    have e : TensorProduct.map (LinearMap.range (flat c)).subtype
        (LinearMap.range (sharp c)).subtype c' =
        LinearMap.rTensor W (LinearMap.range (flat c)).subtype
          (LinearMap.lTensor _ (LinearMap.range (sharp c)).subtype c') := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    rw [e, hc']
    exact hc1
  have hle : LinearMap.ker (sharp c) ≤
      LinearMap.ker ((LinearMap.range (flat c)).subtype.dualMap) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα ⊢
    apply LinearMap.ext
    intro a
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp a.2
    simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, LinearMap.zero_apply]
    rw [← hβ, key, hα, map_zero]
  let ε : LinearMap.range (sharp c) →ₗ[K] LinearMap.range (flat c) →ₗ[K] K :=
    ((LinearMap.ker (sharp c)).liftQ _ hle).comp (sharp c).quotKerEquivRange.symm.toLinearMap
  have hεα : ∀ (α : Module.Dual K V) (h : sharp c α ∈ LinearMap.range (sharp c)),
      ε ⟨sharp c α, h⟩ = α.comp (LinearMap.range (flat c)).subtype := by
    intro α h
    simp only [ε, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  have Z2 : ∀ b, TensorProduct.lid K _ (TensorProduct.map (ε b) LinearMap.id c') = b := by
    intro b
    obtain ⟨α, hα⟩ := LinearMap.mem_range.mp b.2
    have hb : b = ⟨sharp c α, LinearMap.mem_range_self _ α⟩ := Subtype.ext hα.symm
    rw [hb]
    apply Subtype.ext
    rw [hεα]
    have := L1 c' (LinearMap.range (flat c)).subtype (LinearMap.range (sharp c)).subtype α
    rw [Submodule.subtype_apply] at this
    rw [this, hmap]
    rfl
  have hflip : ∀ (β : Module.Dual K W) (h : flat c β ∈ LinearMap.range (flat c)),
      ε.flip ⟨flat c β, h⟩ = β.comp (LinearMap.range (sharp c)).subtype := by
    intro β h
    apply LinearMap.ext
    intro b
    obtain ⟨α, hα⟩ := LinearMap.mem_range.mp b.2
    have hb : b = ⟨sharp c α, LinearMap.mem_range_self _ α⟩ := Subtype.ext hα.symm
    rw [hb, LinearMap.flip_apply, hεα]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact key c α β
  have Z1 : ∀ a, TensorProduct.rid K _ (TensorProduct.map LinearMap.id (ε.flip a) c') = a := by
    intro a
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp a.2
    have ha : a = ⟨flat c β, LinearMap.mem_range_self _ β⟩ := Subtype.ext hβ.symm
    rw [ha]
    apply Subtype.ext
    rw [hflip]
    have := L2 c' (LinearMap.range (flat c)).subtype (LinearMap.range (sharp c)).subtype β
    rw [Submodule.subtype_apply] at this
    rw [this, hmap]
    rfl
  refine ⟨c', ε, hmap, Z1, Z2, ⟨fun b1 b2 h => ?_, fun φ => ?_⟩, ⟨fun a1 a2 h => ?_, fun ψ => ?_⟩⟩
  · rw [← Z2 b1, ← Z2 b2, h]
  · refine ⟨TensorProduct.lid K _ (TensorProduct.map φ LinearMap.id c'), ?_⟩
    apply LinearMap.ext
    intro a
    have := L3 c' φ (ε.flip a)
    rw [LinearMap.flip_apply] at this
    rw [this, Z1]
  · rw [← Z1 a1, ← Z1 a2, h]
  · refine ⟨TensorProduct.rid K _ (TensorProduct.map LinearMap.id ψ c'), ?_⟩
    apply LinearMap.ext
    intro b
    rw [LinearMap.flip_apply, ← L3 c' (ε b) ψ, Z2]

end

end OMA.P_mo_204232

theorem OMA.solution : type_of% @OMA.S_mo_204232.main := by
  intro K V W _ _ _ _ _ c
  exact OMA.P_mo_204232.main_aux c
