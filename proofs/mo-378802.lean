import OMAStatements.S_mo_378802

open Finset

theorem OMA.binomial_partial_sums (a : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k
      = ∑ k ∈ range (n + 1),
          (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * ∑ j ∈ range (k + 1), a j := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ, ∀ k, A k = ∑ j ∈ range k, a j := ⟨_, fun _ => rfl⟩
  have hA0 : A 0 = 0 := by rw [hA]; simp
  have h1 : ∀ k, a k = A (k + 1) - A k := by
    intro k
    rw [hA, hA, sum_range_succ]
    ring
  have h2 : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * A k
      = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) * A (k + 1) := by
    rw [sum_range_succ', sum_range_succ
      (fun k => (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) * A (k + 1))]
    simp [hA0, Nat.choose_succ_self]
  have h3 : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k
      = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * A (k + 1)
        - ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * A k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [h1 k]
    ring
  rw [h3, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← hA (k + 1), Nat.choose_succ_succ' n k]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  exact OMA.binomial_partial_sums (fun k => θ (k + 1) / ((k : ℂ) + 1) ^ z) n
