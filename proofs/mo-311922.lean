import OMAStatements.S_mo_311922

namespace OMA.P_mo_311922

open Matrix

def phi (n : ℕ) : unitary ℂ × specialUnitaryGroup (Fin n) ℂ →* unitaryGroup (Fin n) ℂ where
  toFun p := ⟨(p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ),
    Unitary.smul_mem_of_mem p.1.2 (specialUnitaryGroup_le_unitaryGroup p.2.2)⟩
  map_one' := by
    apply Subtype.ext
    show ((1 : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [one_smul]
  map_mul' p q := by
    apply Subtype.ext
    show ((p.1 : ℂ) * (q.1 : ℂ)) • ((p.2 : Matrix (Fin n) (Fin n) ℂ) * (q.2 : Matrix (Fin n) (Fin n) ℂ))
      = ((p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ)) * ((q.1 : ℂ) • (q.2 : Matrix (Fin n) (Fin n) ℂ))
    rw [smul_mul_smul_comm]

theorem phi_apply (n : ℕ) (p : unitary ℂ × specialUnitaryGroup (Fin n) ℂ) :
    ((phi n p : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem normSq_eq_one_of_mem {z : ℂ} (hz : z ∈ unitary ℂ) : Complex.normSq z = 1 := by
  have h1 := Unitary.mul_star_self_of_mem hz
  rw [Complex.star_def, Complex.mul_conj] at h1
  exact_mod_cast h1

theorem mem_of_normSq {z : ℂ} (hz : Complex.normSq z = 1) : z ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  constructor
  · rw [Complex.star_def, mul_comm, Complex.mul_conj, hz]
    simp
  · rw [Complex.star_def, Complex.mul_conj, hz]
    simp

theorem mem_of_pow {n : ℕ} (hn : 0 < n) {z d : ℂ} (hd : d ∈ unitary ℂ) (hz : z ^ n = d) :
    z ∈ unitary ℂ := by
  apply mem_of_normSq
  have : Complex.normSq z ^ n = 1 := by
    rw [← map_pow, hz, normSq_eq_one_of_mem hd]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) hn.ne').mp this

theorem phi_surj (n : ℕ) (hn : 0 < n) : Function.Surjective (phi n) := by
  intro U
  have hdu : (U : Matrix (Fin n) (Fin n) ℂ).det ∈ unitary ℂ := Matrix.det_of_mem_unitary U.2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix (Fin n) (Fin n) ℂ).det hn
  have hlu : l ∈ unitary ℂ := mem_of_pow hn hdu hl
  have hA : (star l) • (U : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨Unitary.smul_mem_of_mem (Unitary.star_mem hlu) U.2, ?_⟩
    rw [Matrix.det_smul, Fintype.card_fin, ← hl, ← mul_pow,
      Unitary.star_mul_self_of_mem hlu, one_pow]
  refine ⟨(⟨l, hlu⟩, ⟨_, hA⟩), ?_⟩
  apply Subtype.ext
  rw [phi_apply]
  show l • (star l • (U : Matrix (Fin n) (Fin n) ℂ)) = U
  rw [smul_smul, Unitary.mul_star_self_of_mem hlu, one_smul]

theorem mem_ker_iff (n : ℕ) (p : unitary ℂ × specialUnitaryGroup (Fin n) ℂ) :
    p ∈ (phi n).ker ↔ (p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [MonoidHom.mem_ker, ← phi_apply]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    exact Subtype.ext h

theorem ker_char (n : ℕ) (p : unitary ℂ × specialUnitaryGroup (Fin n) ℂ) (hp : p ∈ (phi n).ker) :
    (p.2 : Matrix (Fin n) (Fin n) ℂ) = star (p.1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      (p.1 : ℂ) ^ n = 1 := by
  rw [mem_ker_iff] at hp
  have h1 : (p.2 : Matrix (Fin n) (Fin n) ℂ) = star (p.1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hp, smul_smul, Unitary.star_mul_self_of_mem p.1.2, one_smul]
  refine ⟨h1, ?_⟩
  have hdet : (p.2 : Matrix (Fin n) (Fin n) ℂ).det = 1 := (mem_specialUnitaryGroup_iff.mp p.2.2).2
  rw [h1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  calc (p.1 : ℂ) ^ n = (p.1 : ℂ) ^ n * star (p.1 : ℂ) ^ n := by rw [hdet, mul_one]
    _ = 1 := by rw [← mul_pow, Unitary.mul_star_self_of_mem p.1.2, one_pow]

def psi0 (n : ℕ) : (phi n).ker →* ℂˣ :=
  Unitary.toUnits.comp ((MonoidHom.fst _ _).comp (phi n).ker.subtype)

theorem psi0_val (n : ℕ) (p : (phi n).ker) : ((psi0 n p : ℂˣ) : ℂ) = ((p.1.1 : unitary ℂ) : ℂ) :=
  rfl

theorem psi0_mem (n : ℕ) (p : (phi n).ker) : psi0 n p ∈ rootsOfUnity n ℂ := by
  rw [mem_rootsOfUnity]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, psi0_val, Units.val_one]
  exact (ker_char n p.1 p.2).2

def psi (n : ℕ) : (phi n).ker →* rootsOfUnity n ℂ := (psi0 n).codRestrict _ (psi0_mem n)

theorem psi_val (n : ℕ) (p : (phi n).ker) :
    (((psi n p : rootsOfUnity n ℂ) : ℂˣ) : ℂ) = ((p.1.1 : unitary ℂ) : ℂ) := rfl

theorem psi_bij (n : ℕ) (hn : 0 < n) : Function.Bijective (psi n) := by
  constructor
  · intro p q hpq
    have h1 : ((p.1.1 : unitary ℂ) : ℂ) = ((q.1.1 : unitary ℂ) : ℂ) := by
      rw [← psi_val, ← psi_val, hpq]
    have h2 := (ker_char n p.1 p.2).1
    have h3 := (ker_char n q.1 q.2).1
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext h1
    · apply Subtype.ext
      rw [h2, h3, h1]
  · intro ζ
    have hz : ((ζ : ℂˣ) : ℂ) ^ n = 1 := by
      have := (mem_rootsOfUnity n (ζ : ℂˣ)).mp ζ.2
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hzu : ((ζ : ℂˣ) : ℂ) ∈ unitary ℂ := mem_of_pow hn (one_mem _) hz
    have hA : star ((ζ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨Unitary.smul_mem_of_mem (Unitary.star_mem hzu) (one_mem _), ?_⟩
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← star_pow, hz, star_one]
    have hp : ((⟨_, hzu⟩ : unitary ℂ), (⟨_, hA⟩ : specialUnitaryGroup (Fin n) ℂ)) ∈ (phi n).ker := by
      rw [mem_ker_iff]
      show ((ζ : ℂˣ) : ℂ) • (star ((ζ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1
      rw [smul_smul, Unitary.mul_star_self_of_mem hzu, one_smul]
    refine ⟨⟨_, hp⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rfl

end OMA.P_mo_311922

theorem OMA.solution : type_of% @OMA.S_mo_311922.main := by
  intro n hn
  refine ⟨OMA.P_mo_311922.phi n, OMA.P_mo_311922.phi_apply n, OMA.P_mo_311922.phi_surj n hn, ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have e1 : (OMA.P_mo_311922.phi n).ker ≃* rootsOfUnity n ℂ :=
    MulEquiv.ofBijective (OMA.P_mo_311922.psi n) (OMA.P_mo_311922.psi_bij n hn)
  have key : ∀ m : ℕ, Nat.card (rootsOfUnity n ℂ) = m →
      Nonempty (rootsOfUnity n ℂ ≃* Multiplicative (ZMod m)) := by
    intro m hm
    subst hm
    exact ⟨(zmodCyclicMulEquiv inferInstance).symm⟩
  obtain ⟨e2⟩ := key n (Complex.card_rootsOfUnity n)
  exact ⟨e1.trans e2⟩
