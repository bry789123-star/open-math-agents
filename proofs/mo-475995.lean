import OMAStatements.S_mo_475995

open Finset Filter Topology

namespace RRProof

noncomputable def pa (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun i => 0 ≤ a i)

noncomputable def nb (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun i => a i < 0)

noncomputable def F (a : ℕ → ℝ) (pq : ℕ × ℕ) : ℝ :=
  (∑ k ∈ range pq.1, a (pa a k)) + ∑ k ∈ range pq.2, a (nb a k)

noncomputable def st (a : ℕ → ℝ) (x : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if F a (st a x n) ≤ x then ((st a x n).1 + 1, (st a x n).2)
      else ((st a x n).1, (st a x n).2 + 1)

noncomputable def psi (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℕ :=
  if F a (st a x n) ≤ x then pa a (st a x n).1 else nb a (st a x n).2

lemma st_succ_le (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (h : F a (st a x n) ≤ x) :
    st a x (n + 1) = ((st a x n).1 + 1, (st a x n).2) := by
  rw [st, if_pos h]

lemma st_succ_gt (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (h : x < F a (st a x n)) :
    st a x (n + 1) = ((st a x n).1, (st a x n).2 + 1) := by
  rw [st, if_neg (not_le.mpr h)]

lemma psi_le (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (h : F a (st a x n) ≤ x) :
    psi a x n = pa a (st a x n).1 := by
  unfold psi; rw [if_pos h]

lemma psi_gt (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (h : x < F a (st a x n)) :
    psi a x n = nb a (st a x n).2 := by
  unfold psi; rw [if_neg (not_le.mpr h)]

lemma sum_eq (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ i ∈ range n, a (psi a x i) = F a (st a x n) := by
  induction n with
  | zero => simp [st, F]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : F a (st a x n) ≤ x
    · rw [st_succ_le a x n h, psi_le a x n h]
      simp only [F, sum_range_succ]
      ring
    · have h' : x < F a (st a x n) := lt_of_not_ge h
      rw [st_succ_gt a x n h', psi_gt a x n h']
      simp only [F, sum_range_succ]
      ring

lemma fst_mono (a : ℕ → ℝ) (x : ℝ) : Monotone (fun n => (st a x n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : F a (st a x n) ≤ x
  · simp [st_succ_le a x n h]
  · simp [st_succ_gt a x n (lt_of_not_ge h)]

lemma snd_mono (a : ℕ → ℝ) (x : ℝ) : Monotone (fun n => (st a x n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : F a (st a x n) ≤ x
  · simp [st_succ_le a x n h]
  · simp [st_succ_gt a x n (lt_of_not_ge h)]

lemma filt_eq (a : ℕ → ℝ) (n : ℕ) :
    (range n).filter (fun i => ¬ 0 ≤ a i) = (range n).filter (fun i => a i < 0) := by
  ext i; simp [not_le]

lemma sum_split (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, a i = (∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i)
      + ∑ i ∈ (range n).filter (fun i => a i < 0), a i := by
  rw [← filt_eq, sum_filter_add_sum_filter_not]

lemma abs_split (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, |a i| = (∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i)
      - ∑ i ∈ (range n).filter (fun i => a i < 0), a i := by
  rw [← sum_filter_add_sum_filter_not (range n) (fun i => 0 ≤ a i), filt_eq]
  have h1 : ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), |a i|
      = ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_filter] at hi
    exact abs_of_nonneg hi.2
  have h2 : ∑ i ∈ (range n).filter (fun i => a i < 0), |a i|
      = - ∑ i ∈ (range n).filter (fun i => a i < 0), a i := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_filter] at hi
    exact abs_of_neg hi.2
  rw [h1, h2]
  ring

lemma neg_unbdd (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    ∀ B : ℝ, ∃ n, ∑ i ∈ (range n).filter (fun i => a i < 0), a i < B := by
  obtain ⟨U, hU⟩ := (Metric.isBounded_range_of_tendsto _ hL).bddAbove
  intro B
  by_contra hcon
  push Not at hcon
  apply hna
  apply summable_of_sum_range_le (c := U - 2 * B) (fun n => abs_nonneg _)
  intro n
  have h1 : ∑ i ∈ range n, a i ≤ U := hU ⟨n, rfl⟩
  have h2 := hcon n
  have h3 := sum_split a n
  rw [abs_split]
  linarith

lemma pos_unbdd (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    ∀ B : ℝ, ∃ n, B < ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _ hL).bddBelow
  intro B
  by_contra hcon
  push Not at hcon
  apply hna
  apply summable_of_sum_range_le (c := 2 * B - D) (fun n => abs_nonneg _)
  intro n
  have h1 : D ≤ ∑ i ∈ range n, a i := hD ⟨n, rfl⟩
  have h2 := hcon n
  have h3 := sum_split a n
  rw [abs_split]
  linarith

lemma neg_inf (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    (Set.ofPred (fun i => a i < 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := neg_unbdd a L hL hna (-(∑ i ∈ range (M + 1), |a i|))
  have hsub : (range n).filter (fun i => a i < 0) ⊆ range (M + 1) := by
    intro i hi
    rw [mem_filter] at hi
    have : i ≤ M := hM (show i ∈ Set.ofPred (fun i => a i < 0) from hi.2)
    rw [mem_range]
    omega
  have h1 : ∑ i ∈ (range n).filter (fun i => a i < 0), |a i| ≤ ∑ i ∈ range (M + 1), |a i| :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
  have h2 : -(∑ i ∈ (range n).filter (fun i => a i < 0), |a i|)
      ≤ ∑ i ∈ (range n).filter (fun i => a i < 0), a i := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    exact neg_abs_le _
  linarith

lemma pos_inf (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    (Set.ofPred (fun i => 0 ≤ a i)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := pos_unbdd a L hL hna (∑ i ∈ range (M + 1), |a i|)
  have hsub : (range n).filter (fun i => 0 ≤ a i) ⊆ range (M + 1) := by
    intro i hi
    rw [mem_filter] at hi
    have : i ≤ M := hM (show i ∈ Set.ofPred (fun i => 0 ≤ a i) from hi.2)
    rw [mem_range]
    omega
  have h1 : ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), |a i| ≤ ∑ i ∈ range (M + 1), |a i| :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
  have h2 : ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i
      ≤ ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), |a i| := by
    apply sum_le_sum
    intro i _
    exact le_abs_self _
  linarith

lemma sum_nth (p : ℕ → Prop) [DecidablePred p] (hp : (Set.ofPred p).Infinite)
    (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, f (Nat.nth p k) = ∑ i ∈ (range (Nat.nth p m)).filter p, f i := by
  induction m with
  | zero =>
    have h0 := Nat.count_nth_zero p
    rw [Nat.count_eq_card_filter_range] at h0
    have h0' : (range (Nat.nth p 0)).filter p = ∅ := Finset.card_eq_zero.mp h0
    rw [h0']
    simp
  | succ m ih =>
    rw [Nat.filter_range_nth_eq_insert_of_infinite hp m, sum_insert (by simp), sum_range_succ, ih]
    ring

lemma nb_unbdd (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    ∀ B : ℝ, ∃ m, ∑ k ∈ range m, a (nb a k) < B := by
  intro B
  obtain ⟨n, hn⟩ := neg_unbdd a L hL hna B
  have hinf := neg_inf a L hL hna
  refine ⟨n, ?_⟩
  have e : ∑ k ∈ range n, a (nb a k)
      = ∑ i ∈ (range (nb a n)).filter (fun i => a i < 0), a i :=
    sum_nth (fun i => a i < 0) hinf a n
  have hle : n ≤ nb a n := (Nat.nth_strictMono hinf).id_le n
  have hsub : (range n).filter (fun i => a i < 0)
      ⊆ (range (nb a n)).filter (fun i => a i < 0) := by
    intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have hd := sum_sdiff (f := a) hsub
  have hnp : ∑ i ∈ (range (nb a n)).filter (fun i => a i < 0)
      \ (range n).filter (fun i => a i < 0), a i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    exact hi.1.2.le
  rw [e]
  linarith

lemma pa_unbdd (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hna : ¬ Summable (fun n => |a n|)) :
    ∀ B : ℝ, ∃ m, B < ∑ k ∈ range m, a (pa a k) := by
  intro B
  obtain ⟨n, hn⟩ := pos_unbdd a L hL hna B
  have hinf := pos_inf a L hL hna
  refine ⟨n, ?_⟩
  have e : ∑ k ∈ range n, a (pa a k)
      = ∑ i ∈ (range (pa a n)).filter (fun i => 0 ≤ a i), a i :=
    sum_nth (fun i => 0 ≤ a i) hinf a n
  have hle : n ≤ pa a n := (Nat.nth_strictMono hinf).id_le n
  have hsub : (range n).filter (fun i => 0 ≤ a i)
      ⊆ (range (pa a n)).filter (fun i => 0 ≤ a i) := by
    intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have hd := sum_sdiff (f := a) hsub
  have hnp : 0 ≤ ∑ i ∈ (range (pa a n)).filter (fun i => 0 ≤ a i)
      \ (range n).filter (fun i => 0 ≤ a i), a i := by
    apply sum_nonneg
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    exact hi.1.2
  rw [e]
  linarith

lemma below_often (a : ℕ → ℝ) (x : ℝ)
    (hN : ∀ B : ℝ, ∃ m, ∑ k ∈ range m, a (nb a k) < B)
    (hNa : Antitone (fun m => ∑ k ∈ range m, a (nb a k))) (N : ℕ) :
    ∃ n, N ≤ n ∧ F a (st a x n) ≤ x := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j, (st a x (N + j)).1 = (st a x N).1 ∧ (st a x (N + j)).2 = (st a x N).2 + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e := st_succ_gt a x (N + j) (hcon _ (by omega))
      rw [show N + (j + 1) = N + j + 1 by omega, e]
      exact ⟨ih.1, show (st a x (N + j)).2 + 1 = (st a x N).2 + (j + 1) by
        have := ih.2; omega⟩
  obtain ⟨m, hm⟩ := hN (x - ∑ k ∈ range (st a x N).1, a (pa a k))
  have h1 := hcon (N + m) (by omega)
  simp only [F] at h1
  rw [(key m).1, (key m).2] at h1
  have h2 : ∑ k ∈ range ((st a x N).2 + m), a (nb a k) ≤ ∑ k ∈ range m, a (nb a k) :=
    hNa (by omega)
  linarith

lemma above_often (a : ℕ → ℝ) (x : ℝ)
    (hP : ∀ B : ℝ, ∃ m, B < ∑ k ∈ range m, a (pa a k))
    (hPm : Monotone (fun m => ∑ k ∈ range m, a (pa a k))) (N : ℕ) :
    ∃ n, N ≤ n ∧ x < F a (st a x n) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j, (st a x (N + j)).1 = (st a x N).1 + j ∧ (st a x (N + j)).2 = (st a x N).2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e := st_succ_le a x (N + j) (hcon _ (by omega))
      rw [show N + (j + 1) = N + j + 1 by omega, e]
      exact ⟨show (st a x (N + j)).1 + 1 = (st a x N).1 + (j + 1) by
        have := ih.1; omega, ih.2⟩
  obtain ⟨m, hm⟩ := hP (x - ∑ k ∈ range (st a x N).2, a (nb a k))
  have h1 := hcon (N + m) (by omega)
  simp only [F] at h1
  rw [(key m).1, (key m).2] at h1
  have h2 : ∑ k ∈ range m, a (pa a k) ≤ ∑ k ∈ range ((st a x N).1 + m), a (pa a k) :=
    hPm (by omega)
  linarith

lemma fst_unbdd (a : ℕ → ℝ) (x : ℝ)
    (hN : ∀ B : ℝ, ∃ m, ∑ k ∈ range m, a (nb a k) < B)
    (hNa : Antitone (fun m => ∑ k ∈ range m, a (nb a k))) (k : ℕ) :
    ∃ n, k ≤ (st a x n).1 := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hFm⟩ := below_often a x hN hNa n
    refine ⟨m + 1, ?_⟩
    rw [st_succ_le a x m hFm]
    have : (st a x n).1 ≤ (st a x m).1 := fst_mono a x hm
    show k + 1 ≤ (st a x m).1 + 1
    omega

lemma snd_unbdd (a : ℕ → ℝ) (x : ℝ)
    (hP : ∀ B : ℝ, ∃ m, B < ∑ k ∈ range m, a (pa a k))
    (hPm : Monotone (fun m => ∑ k ∈ range m, a (pa a k))) (k : ℕ) :
    ∃ n, k ≤ (st a x n).2 := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hFm⟩ := above_often a x hP hPm n
    refine ⟨m + 1, ?_⟩
    rw [st_succ_gt a x m hFm]
    have : (st a x n).2 ≤ (st a x m).2 := snd_mono a x hm
    show k + 1 ≤ (st a x m).2 + 1
    omega

lemma psi_ne (a : ℕ → ℝ) (x : ℝ)
    (hpinf : (Set.ofPred (fun i => 0 ≤ a i)).Infinite)
    (hninf : (Set.ofPred (fun i => a i < 0)).Infinite)
    {n m : ℕ} (h : n < m) : psi a x n ≠ psi a x m := by
  intro heq
  by_cases hn : F a (st a x n) ≤ x <;> by_cases hm : F a (st a x m) ≤ x
  · rw [psi_le a x n hn, psi_le a x m hm] at heq
    unfold pa at heq
    have e := Nat.nth_injective hpinf heq
    have h1 : (st a x (n + 1)).1 ≤ (st a x m).1 := fst_mono a x (Nat.succ_le_of_lt h)
    rw [st_succ_le a x n hn] at h1
    have h1' : (st a x n).1 + 1 ≤ (st a x m).1 := h1
    omega
  · rw [psi_le a x n hn, psi_gt a x m (lt_of_not_ge hm)] at heq
    have h1 : 0 ≤ a (pa a (st a x n).1) := Nat.nth_mem_of_infinite hpinf _
    have h2 : a (nb a (st a x m).2) < 0 := Nat.nth_mem_of_infinite hninf _
    rw [heq] at h1
    linarith
  · rw [psi_gt a x n (lt_of_not_ge hn), psi_le a x m hm] at heq
    have h1 : 0 ≤ a (pa a (st a x m).1) := Nat.nth_mem_of_infinite hpinf _
    have h2 : a (nb a (st a x n).2) < 0 := Nat.nth_mem_of_infinite hninf _
    rw [heq] at h2
    linarith
  · rw [psi_gt a x n (lt_of_not_ge hn), psi_gt a x m (lt_of_not_ge hm)] at heq
    unfold nb at heq
    have e := Nat.nth_injective hninf heq
    have h1 : (st a x (n + 1)).2 ≤ (st a x m).2 := snd_mono a x (Nat.succ_le_of_lt h)
    rw [st_succ_gt a x n (lt_of_not_ge hn)] at h1
    have h1' : (st a x n).2 + 1 ≤ (st a x m).2 := h1
    omega

lemma psi_inj (a : ℕ → ℝ) (x : ℝ)
    (hpinf : (Set.ofPred (fun i => 0 ≤ a i)).Infinite)
    (hninf : (Set.ofPred (fun i => a i < 0)).Infinite) :
    Function.Injective (psi a x) := by
  intro n m heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact psi_ne a x hpinf hninf h heq
  · exact psi_ne a x hpinf hninf h heq.symm

lemma psi_surj (a : ℕ → ℝ) (x : ℝ)
    (hP : ∀ B : ℝ, ∃ m, B < ∑ k ∈ range m, a (pa a k))
    (hN : ∀ B : ℝ, ∃ m, ∑ k ∈ range m, a (nb a k) < B)
    (hPm : Monotone (fun m => ∑ k ∈ range m, a (pa a k)))
    (hNa : Antitone (fun m => ∑ k ∈ range m, a (nb a k))) :
    Function.Surjective (psi a x) := by
  classical
  intro i
  by_cases hi : 0 ≤ a i
  · obtain ⟨k, hk⟩ : ∃ k, pa a k = i := ⟨_, Nat.nth_count (p := fun j => 0 ≤ a j) hi⟩
    have hex : ∃ n, k < (st a x n).1 := by
      obtain ⟨n, hn⟩ := fst_unbdd a x hN hNa (k + 1)
      exact ⟨n, hn⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ¬ k < (st a x j).1 := fun j hj => Nat.find_min hex hj
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      simp [st] at hspec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hjk := hmin j (by omega)
    rw [hj] at hspec
    by_cases hF : F a (st a x j) ≤ x
    · rw [st_succ_le a x j hF] at hspec
      have hs : k < (st a x j).1 + 1 := hspec
      have hjk' : (st a x j).1 = k := by omega
      refine ⟨j, ?_⟩
      rw [psi_le a x j hF, hjk', hk]
    · rw [st_succ_gt a x j (lt_of_not_ge hF)] at hspec
      exact absurd hspec hjk
  · have hi' : a i < 0 := lt_of_not_ge hi
    obtain ⟨k, hk⟩ : ∃ k, nb a k = i := ⟨_, Nat.nth_count (p := fun j => a j < 0) hi'⟩
    have hex : ∃ n, k < (st a x n).2 := by
      obtain ⟨n, hn⟩ := snd_unbdd a x hP hPm (k + 1)
      exact ⟨n, hn⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ¬ k < (st a x j).2 := fun j hj => Nat.find_min hex hj
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      simp [st] at hspec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hjk := hmin j (by omega)
    rw [hj] at hspec
    by_cases hF : F a (st a x j) ≤ x
    · rw [st_succ_le a x j hF] at hspec
      exact absurd hspec hjk
    · rw [st_succ_gt a x j (lt_of_not_ge hF)] at hspec
      have hs : k < (st a x j).2 + 1 := hspec
      have hjk' : (st a x j).2 = k := by omega
      refine ⟨j, ?_⟩
      rw [psi_gt a x j (lt_of_not_ge hF), hjk', hk]

lemma conv (a : ℕ → ℝ) (x : ℝ)
    (hpinf : (Set.ofPred (fun i => 0 ≤ a i)).Infinite)
    (hninf : (Set.ofPred (fun i => a i < 0)).Infinite)
    (hP : ∀ B : ℝ, ∃ m, B < ∑ k ∈ range m, a (pa a k))
    (hN : ∀ B : ℝ, ∃ m, ∑ k ∈ range m, a (nb a k) < B)
    (hPm : Monotone (fun m => ∑ k ∈ range m, a (pa a k)))
    (hNa : Antitone (fun m => ∑ k ∈ range m, a (nb a k)))
    (hpsi : Tendsto (fun n => a (psi a x n)) atTop (𝓝 0)) :
    Tendsto (fun n => F a (st a x n)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hpsi ε hε
  have hsmall : ∀ n, N0 ≤ n → |a (psi a x n)| < ε := by
    intro n hn
    have := hN0 n hn
    rwa [Real.dist_eq, sub_zero] at this
  have hstep : ∀ n, F a (st a x (n + 1)) = F a (st a x n) + a (psi a x n) := by
    intro n
    rw [← sum_eq, ← sum_eq, sum_range_succ]
  have hs1 : ∀ n, F a (st a x n) ≤ x → 0 ≤ a (psi a x n) := by
    intro n h
    rw [psi_le a x n h]
    exact Nat.nth_mem_of_infinite hpinf _
  have hs2 : ∀ n, x < F a (st a x n) → a (psi a x n) < 0 := by
    intro n h
    rw [psi_gt a x n h]
    exact Nat.nth_mem_of_infinite hninf _
  have inv : ∀ n, N0 ≤ n → |F a (st a x n) - x| < ε → |F a (st a x (n + 1)) - x| < ε := by
    intro n hn h
    have hs := hsmall n hn
    rw [hstep]
    rw [abs_lt] at h hs ⊢
    by_cases hc : F a (st a x n) ≤ x
    · have := hs1 n hc
      constructor <;> linarith
    · have := hs2 n (lt_of_not_ge hc)
      constructor <;> linarith
  obtain ⟨n1, hn1, hF1⟩ := below_often a x hN hNa N0
  have start : ∃ m, N0 ≤ m ∧ |F a (st a x m) - x| < ε := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ j, F a (st a x (n1 + j)) ≤ x := by
      intro j
      induction j with
      | zero => simpa using hF1
      | succ j ih =>
        by_contra hgt
        push Not at hgt
        have h1 := hcon (n1 + (j + 1)) (by omega)
        rw [show n1 + (j + 1) = n1 + j + 1 by omega, hstep] at h1 hgt
        have hs := hsmall (n1 + j) (by omega)
        rw [abs_lt] at hs
        have h2 := hs1 (n1 + j) ih
        have h3 : |F a (st a x (n1 + j)) + a (psi a x (n1 + j)) - x| < ε := by
          rw [abs_lt]
          constructor <;> linarith
        linarith
    obtain ⟨n2, hn2, hF2⟩ := above_often a x hP hPm n1
    have := hall (n2 - n1)
    rw [show n1 + (n2 - n1) = n2 by omega] at this
    linarith
  obtain ⟨m, hm, hFm⟩ := start
  refine ⟨m, fun n hn => ?_⟩
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simpa using hFm
  | succ j ih =>
    rw [← add_assoc]
    exact inv (m + j) (by omega) (ih (by omega))

end RRProof

open RRProof

theorem OMA.solution : type_of% @OMA.S_mo_475995.main := by
  intro a hconv hna x
  obtain ⟨L, hL⟩ := hconv
  have hpinf := pos_inf a L hL hna
  have hninf := neg_inf a L hL hna
  have hP := pa_unbdd a L hL hna
  have hN := nb_unbdd a L hL hna
  have hPm : Monotone (fun m => ∑ k ∈ Finset.range m, a (pa a k)) := by
    apply monotone_nat_of_le_succ
    intro m
    show ∑ k ∈ Finset.range m, a (pa a k) ≤ ∑ k ∈ Finset.range (m + 1), a (pa a k)
    rw [Finset.sum_range_succ]
    have : 0 ≤ a (pa a m) := Nat.nth_mem_of_infinite hpinf m
    linarith
  have hNa : Antitone (fun m => ∑ k ∈ Finset.range m, a (nb a k)) := by
    apply antitone_nat_of_succ_le
    intro m
    show ∑ k ∈ Finset.range (m + 1), a (nb a k) ≤ ∑ k ∈ Finset.range m, a (nb a k)
    rw [Finset.sum_range_succ]
    have : a (nb a m) < 0 := Nat.nth_mem_of_infinite hninf m
    linarith
  have hinj := psi_inj a x hpinf hninf
  refine ⟨psi a x, ⟨hinj, psi_surj a x hP hN hPm hNa⟩, ?_⟩
  have ha0 : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), a i) Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := h1.sub hL
    rw [sub_self] at h2
    refine h2.congr (fun n => ?_)
    simp [Finset.sum_range_succ]
  have ht : Filter.Tendsto (psi a x) Filter.atTop Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have hpsi : Filter.Tendsto (fun n => a (psi a x n)) Filter.atTop (nhds 0) := ha0.comp ht
  have e : (fun n => ∑ i ∈ Finset.range n, a (psi a x i)) = fun n => F a (st a x n) :=
    funext (sum_eq a x)
  rw [e]
  exact conv a x hpinf hninf hP hN hPm hNa hpsi
