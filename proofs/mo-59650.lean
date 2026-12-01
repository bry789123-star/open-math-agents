import OMAStatements.S_mo_59650

open OMA.S_mo_59650

namespace OMA.Sol59650

def osum {m n : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (m + n)) (Fin (m + n)) (ZMod 2) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

lemma map_orthSum {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (orthSum A B).map (Int.cast : ℤ → ZMod 2) =
      osum (A.map (Int.cast : ℤ → ZMod 2)) (B.map (Int.cast : ℤ → ZMod 2)) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [orthSum, osum]

lemma osum_triple {m n : ℕ} (P A P' : Matrix (Fin m) (Fin m) (ZMod 2))
    (Q B Q' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (osum P Q).transpose * osum A B * osum P' Q' =
      osum (P.transpose * A * P') (Q.transpose * B * Q') := by
  simp only [osum, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

lemma osum_mul {m n : ℕ} (P P' : Matrix (Fin m) (Fin m) (ZMod 2))
    (Q Q' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    osum P Q * osum P' Q' = osum (P * P') (Q * Q') := by
  simp only [osum, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma osum_one {m n : ℕ} :
    osum (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp [osum, Matrix.fromBlocks_one]

def P1 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 1, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

def Q1 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

def X4 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0]

lemma P1Q1 : P1 * Q1 = 1 := by
  decide

lemma E8map : (-CartanMatrix.E₈).map (Int.cast : ℤ → ZMod 2) =
    !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 1, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0] := by
  decide

lemma E8block : P1.transpose * (-CartanMatrix.E₈).map (Int.cast : ℤ → ZMod 2) * P1 = X4 := by
  rw [E8map]
  decide

lemma Hmap : H.map (Int.cast : ℤ → ZMod 2) = !![0, 1; 1, 0] := by
  decide

set_option maxHeartbeats 20000000 in
lemma final : osum (osum X4 X4) (osum (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (osum (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) !![0, 1; 1, 0])) =
    elevenH.map (Int.cast : ℤ → ZMod 2) := by
  decide

end OMA.Sol59650

open OMA.Sol59650 in
theorem OMA.solution : type_of% @OMA.S_mo_59650.main := by
  refine ⟨osum (osum P1 P1) (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)), ?_, ?_⟩
  · apply Matrix.isUnit_det_of_right_inverse
      (B := osum (osum Q1 Q1) (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)))
    rw [osum_mul, osum_mul, P1Q1, Matrix.mul_one, osum_one, osum_one]
  · rw [K3form, map_orthSum, map_orthSum, map_orthSum, map_orthSum, Hmap, osum_triple,
      osum_triple, E8block, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact final
