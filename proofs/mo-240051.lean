import OMAStatements.S_mo_240051

open MeasureTheory Set OMA.S_mo_240051

namespace MO240051

abbrev H := Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1

/-- The set of points of `[0,1]`, seen in `ℝ`, where `f` and `g` differ. -/
def D (f g : H) : Set ℝ :=
  (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}

lemma d_eq (f g : H) : d f g = (volume (D f g)).toReal := rfl

lemma D_le (f g : H) : volume (D f g) ≤ 1 := by
  calc volume (D f g) ≤ volume (Icc (0 : ℝ) 1) := by
        apply measure_mono
        rintro _ ⟨x, -, rfl⟩
        exact x.2
    _ = 1 := by simp

lemma D_ne_top (f g : H) : volume (D f g) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (D_le f g)

lemma eq_of_null (f g : H) (h0 : volume (D f g) = 0) : f = g := by
  have hopen : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} :=
    isOpen_ne_fun f.continuous g.continuous
  apply Homeomorph.ext
  intro x
  by_contra hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  have hsub : Ioo (max 0 ((x : ℝ) - ε)) (min 1 ((x : ℝ) + ε)) ⊆ D f g := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy.1)
    have hy1 : y ≤ 1 := le_of_lt (lt_of_lt_of_le hy.2 (min_le_left _ _))
    have h1 : (x : ℝ) - ε < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have h2 : y < (x : ℝ) + ε := lt_of_lt_of_le hy.2 (min_le_right _ _)
    refine ⟨⟨y, hy0, hy1⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · show -ε < y - (x : ℝ)
      linarith
    · show y - (x : ℝ) < ε
      linarith
  have hpos : 0 < volume (Ioo (max 0 ((x : ℝ) - ε)) (min 1 ((x : ℝ) + ε))) := by
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
  exact absurd (measure_mono_null hsub h0) hpos.ne'

lemma D_self (f : H) : D f f = ∅ := by
  unfold D
  simp

lemma D_comm (f g : H) : D f g = D g f := by
  unfold D
  have : {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} = {x : Set.Icc (0 : ℝ) 1 | g x ≠ f x} := by
    ext x
    exact ne_comm
  rw [this]

lemma D_triangle (f g h : H) : D f h ⊆ D f g ∪ D g h := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hfg : f x = g x
  · right
    refine ⟨x, ?_, rfl⟩
    show g x ≠ h x
    rw [← hfg]
    exact hx
  · left
    exact ⟨x, hfg, rfl⟩

end MO240051

open MO240051

theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    exact ENNReal.toReal_nonneg
  · intro f g
    constructor
    · intro h
      rw [d_eq] at h
      rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
      · exact eq_of_null f g h
      · exact absurd h (D_ne_top f g)
    · intro h
      rw [h, d_eq, D_self]
      simp
  · intro f g
    rw [d_eq, d_eq, D_comm]
  · intro f g h
    rw [d_eq, d_eq, d_eq]
    calc (volume (D f h)).toReal ≤ (volume (D f g ∪ D g h)).toReal :=
          ENNReal.toReal_mono
            (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨D_ne_top f g, D_ne_top g h⟩)
              (measure_union_le _ _))
            (measure_mono (D_triangle f g h))
      _ ≤ (volume (D f g) + volume (D g h)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨D_ne_top f g, D_ne_top g h⟩)
            (measure_union_le _ _)
      _ = (volume (D f g)).toReal + (volume (D g h)).toReal :=
          ENNReal.toReal_add (D_ne_top f g) (D_ne_top g h)
