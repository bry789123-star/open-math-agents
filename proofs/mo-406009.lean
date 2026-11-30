import OMAStatements.S_mo_406009

theorem OMA.rot_pow_val (k m : ℕ) (i : Fin (k + 1)) :
    (((finRotate (k + 1)) ^ m) i).val = (i.val + m) % (k + 1) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, Nat.add_assoc]

theorem OMA.sign_of_shift (k m : ℕ) (e : Equiv.Perm (Fin k))
    (h : ∀ i, (e i).val = (i.val + m) % k) :
    Equiv.Perm.sign e = ((-1 : ℤˣ) ^ (k - 1)) ^ m := by
  cases k with
  | zero =>
    have h1 : e = 1 := Subsingleton.elim _ _
    subst h1
    simp
  | succ k =>
    have he : e = (finRotate (k + 1)) ^ m := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h, OMA.rot_pow_val]
    rw [he, map_pow, sign_finRotate]

theorem OMA.neg_one_pow_congr (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  rw [← Nat.mod_add_div a 2, ← Nat.mod_add_div b 2, pow_add, pow_add, pow_mul, pow_mul, h]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  rw [OMA.sign_of_shift (n + m) m]
  · rw [← pow_mul]
    apply OMA.neg_one_pow_congr
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨c, hc⟩ := Nat.even_mul_succ_self m
      have h1 : (n + (m + 1) - 1) * (m + 1) = n * (m + 1) + m * (m + 1) := by
        rw [show n + (m + 1) - 1 = n + m by omega, Nat.add_mul]
      rw [h1, hc]
      omega
  · rintro ⟨i, hi⟩
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    by_cases h : i < n
    · rw [finAddFlip_apply_mk_left h]
      simp only []
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h2 : n ≤ i := by omega
      rw [finAddFlip_apply_mk_right h2 hi]
      simp only []
      have h3 : i + m = (i - n) + (n + m) := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
