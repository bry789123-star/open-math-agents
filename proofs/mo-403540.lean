import OMAStatements.S_mo_403540

theorem mo403540_right {A : Type*} [CStarAlgebra A] {v p : A}
    (hp : IsStarProjection p) (hv : star v * v = p) : v * p = v := by
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have h0 : star (v - v * p) * (v - v * p) = 0 := by
    rw [star_sub, star_mul, hps]
    have e : (star v - p * star v) * (v - v * p) =
        star v * v - star v * v * p - p * (star v * v) + p * (star v * v) * p := by
      noncomm_ring
    rw [e, hv]
    simp [hpp]
  have h1 := (CStarRing.star_mul_self_eq_zero_iff _).1 h0
  exact (sub_eq_zero.1 h1).symm

theorem mo403540_left {A : Type*} [CStarAlgebra A] {v q : A}
    (hq : IsStarProjection q) (hv : v * star v = q) : q * v = v := by
  have h := mo403540_right (v := star v) hq (by rw [star_star]; exact hv)
  have h2 := congrArg star h
  rw [star_mul, star_star, hq.isSelfAdjoint.star_eq] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hcp : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hpp, sub_self, sub_zero]
  constructor
  · rintro ⟨u, hu, huq⟩
    have h1 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
    have h2 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
    refine ⟨⟨u * p, ?_, ?_⟩, ⟨u * (1 - p), ?_, ?_⟩⟩
    · rw [star_mul, hps]
      calc p * star u * (u * p) = p * (star u * u) * p := by simp only [mul_assoc]
        _ = p := by rw [h1, mul_one, hpp]
    · rw [star_mul, hps]
      calc u * p * (p * star u) = u * (p * p) * star u := by simp only [mul_assoc]
        _ = q := by rw [hpp, huq]
    · rw [star_mul, star_sub, star_one, hps]
      calc (1 - p) * star u * (u * (1 - p)) = (1 - p) * (star u * u) * (1 - p) := by
            simp only [mul_assoc]
        _ = 1 - p := by rw [h1, mul_one, hcp]
    · rw [star_mul, star_sub, star_one, hps]
      calc u * (1 - p) * ((1 - p) * star u) = u * ((1 - p) * (1 - p)) * star u := by
            simp only [mul_assoc]
        _ = u * star u - u * p * star u := by rw [hcp]; noncomm_ring
        _ = 1 - q := by rw [h2, huq]
  · rintro ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩
    have hcpP : IsStarProjection (1 - p) := hp.one_sub
    have hcqP : IsStarProjection (1 - q) := hq.one_sub
    have hvp : v * p = v := mo403540_right hp hv1
    have hqv : q * v = v := mo403540_left hq hv2
    have hwp : w * (1 - p) = w := mo403540_right hcpP hw1
    have hqw : (1 - q) * w = w := mo403540_left hcqP hw2
    have hvw : star v * w = 0 := by
      calc star v * w = star (q * v) * ((1 - q) * w) := by rw [hqv, hqw]
        _ = star v * (star q * (1 - q)) * w := by rw [star_mul]; simp only [mul_assoc]
        _ = 0 := by rw [hqs, hq.mul_one_sub_self, mul_zero, zero_mul]
    have hwv : star w * v = 0 := by
      have h := congrArg star hvw
      rwa [star_mul, star_star, star_zero] at h
    have hvw' : v * star w = 0 := by
      calc v * star w = v * p * star (w * (1 - p)) := by rw [hvp, hwp]
        _ = v * (p * star (1 - p)) * star w := by rw [star_mul]; simp only [mul_assoc]
        _ = 0 := by rw [hcpP.isSelfAdjoint.star_eq, hp.mul_one_sub_self, mul_zero, zero_mul]
    have hwv' : w * star v = 0 := by
      have h := congrArg star hvw'
      rwa [star_mul, star_star, star_zero] at h
    have hwp0 : w * p = 0 := by
      calc w * p = w * (1 - p) * p := by rw [hwp]
        _ = 0 := by rw [mul_assoc, hp.one_sub_mul_self, mul_zero]
    refine ⟨v + w, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      constructor
      · calc star (v + w) * (v + w) = star v * v + star v * w + (star w * v + star w * w) := by
              rw [star_add]; noncomm_ring
          _ = 1 := by rw [hv1, hvw, hwv, hw1]; abel
      · calc (v + w) * star (v + w) = v * star v + v * star w + (w * star v + w * star w) := by
              rw [star_add]; noncomm_ring
          _ = 1 := by rw [hv2, hvw', hwv', hw2]; abel
    · calc (v + w) * p * star (v + w) = (v * p + w * p) * star (v + w) := by rw [add_mul]
        _ = v * star (v + w) := by rw [hvp, hwp0, add_zero]
        _ = v * star v + v * star w := by rw [star_add, mul_add]
        _ = q := by rw [hv2, hvw', add_zero]
