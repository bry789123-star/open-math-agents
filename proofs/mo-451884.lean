import OMAStatements.S_mo_451884

namespace OMA.P_mo_451884

open OMA.S_mo_451884

variable {N : Type} [CommMonoid N]

abbrev Q (N : Type) [CommMonoid N] := Quot (diagRel N)

def qmul : Q N → Q N → Q N :=
  Quot.map₂ (fun p q => p * q)
    (fun a b₁ b₂ h => by
      obtain ⟨n, rfl⟩ := h
      exact ⟨n, by ext <;> simp [mul_assoc]⟩)
    (fun a₁ a₂ b h => by
      obtain ⟨n, rfl⟩ := h
      exact ⟨n, by ext <;> simp [mul_comm, mul_left_comm]⟩)

def qinv : Q N → Q N :=
  Quot.map Prod.swap (fun a b h => by
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, rfl⟩)

lemma qmul_mk (p q : N × N) :
    qmul (Quot.mk (diagRel N) p) (Quot.mk (diagRel N) q) = Quot.mk (diagRel N) (p * q) := rfl

lemma qinv_mk (p : N × N) :
    qinv (Quot.mk (diagRel N) p) = Quot.mk (diagRel N) p.swap := rfl

instance instCG : CommGroup (Q N) where
  mul := qmul
  one := Quot.mk _ 1
  inv := qinv
  mul_assoc := by
    intro a b c
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    show qmul (qmul _ _) _ = qmul _ (qmul _ _)
    simp only [qmul_mk, mul_assoc]
  one_mul := by
    intro a
    induction a using Quot.ind with
    | mk p =>
      show qmul (Quot.mk _ 1) (Quot.mk _ p) = Quot.mk _ p
      rw [qmul_mk, one_mul]
  mul_one := by
    intro a
    induction a using Quot.ind with
    | mk p =>
      show qmul (Quot.mk _ p) (Quot.mk _ 1) = Quot.mk _ p
      rw [qmul_mk, mul_one]
  inv_mul_cancel := by
    intro a
    induction a using Quot.ind with
    | mk p =>
      show qmul (qinv _) _ = Quot.mk _ 1
      rw [qinv_mk, qmul_mk]
      symm
      apply Quot.sound
      refine ⟨p.1 * p.2, ?_⟩
      ext <;> simp [mul_comm]
  mul_comm := by
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    show qmul _ _ = qmul _ _
    simp only [qmul_mk, mul_comm]

lemma mul_mk (p q : N × N) :
    (Quot.mk (diagRel N) p : Q N) * Quot.mk (diagRel N) q = Quot.mk (diagRel N) (p * q) := rfl

lemma inv_mk (p : N × N) :
    (Quot.mk (diagRel N) p : Q N)⁻¹ = Quot.mk (diagRel N) p.swap := rfl

lemma one_eq : (1 : Q N) = Quot.mk (diagRel N) 1 := rfl

lemma decomp (a b : N) :
    (Quot.mk (diagRel N) (a, b) : Q N) =
      (Quot.mk (diagRel N) (1, a))⁻¹ * Quot.mk (diagRel N) (1, b) := by
  rw [inv_mk, mul_mk]
  simp

def liftFun {G : Type} [CommGroup G] (f : N →* G) : Q N → G :=
  Quot.lift (fun p => (f p.1)⁻¹ * f p.2) (fun a b h => by
    obtain ⟨n, rfl⟩ := h
    simp only [map_mul, mul_inv]
    rw [mul_comm (f a.2) (f n), ← mul_assoc, mul_assoc (f a.1)⁻¹, inv_mul_cancel, mul_one])

def liftHom {G : Type} [CommGroup G] (f : N →* G) : Q N →* G where
  toFun := liftFun f
  map_one' := by
    rw [one_eq]
    show (f 1)⁻¹ * f 1 = 1
    simp
  map_mul' := by
    intro x y
    induction x using Quot.ind with
    | mk p =>
    induction y using Quot.ind with
    | mk q =>
    rw [mul_mk]
    show (f (p * q).1)⁻¹ * f (p * q).2 = ((f p.1)⁻¹ * f p.2) * ((f q.1)⁻¹ * f q.2)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
    ac_rfl

end OMA.P_mo_451884

open OMA.P_mo_451884

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _
  refine ⟨instCG, fun p q => rfl, ?_⟩
  intro G _ f
  refine ⟨liftHom f, ?_, ?_⟩
  · intro n
    show (f 1)⁻¹ * f n = f n
    simp
  · intro g hg
    apply MonoidHom.ext
    intro x
    induction x using Quot.ind with
    | mk p =>
    obtain ⟨a, b⟩ := p
    have hL : ∀ n : N, liftHom f (Quot.mk (OMA.S_mo_451884.diagRel N) (1, n)) = f n := by
      intro n
      show (f 1)⁻¹ * f n = f n
      simp
    rw [decomp]
    simp only [map_mul, map_inv, hg, hL]
