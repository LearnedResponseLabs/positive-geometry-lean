/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.PairCompression
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma matrix_eq_of_reindex {α ι κ : Type*} (e : κ ≃ ι) {A B : Matrix ι ι α}
    (h : A.submatrix e e = B.submatrix e e) : A = B := by
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  exact congrFun (congrFun h a) b

lemma lift_pair_frame {n : ℕ} (A U : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (B V : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (τ : ℕ → ℝ)
    (hU : Orthonormal U) (hV : Orthonormal V) (hBV : B*V = V*pairBlock n τ)
    (hC : (U.transpose*A*U).submatrix (pairSplit n) (pairSplit n) =
      Matrix.fromBlocks (!![0,s;-s,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 B) :
    ∃ W : Matrix (Fin (n+2)) (Fin (n+2)) ℝ,
      Orthonormal W ∧ A*W = W*pairBlock (n+2) (prependPair s τ) := by
  classical
  let T : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 V
  let S := T.submatrix (pairSplit n).symm (pairSplit n).symm
  have hT : T.transpose*T = 1 := by
    simp [T, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, show V.transpose*V=1 from hV,
      Matrix.fromBlocks_one]
  have hS : S.transpose*S = 1 := by
    calc
      _ = (T.transpose*T).submatrix (pairSplit n).symm (pairSplit n).symm := by
        rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      _ = 1 := by rw [hT]; simp
  have hSsub : S.submatrix (pairSplit n) (pairSplit n) = T := by
    ext i j
    simp [S, Matrix.submatrix_apply]
  have hCS : (U.transpose*A*U)*S = S*pairBlock (n+2) (prependPair s τ) := by
    apply matrix_eq_of_reindex (pairSplit n)
    rw [← Matrix.submatrix_mul_equiv (U.transpose*A*U) S (pairSplit n) (pairSplit n) (pairSplit n),
      ← Matrix.submatrix_mul_equiv S (pairBlock (n+2) (prependPair s τ)) (pairSplit n) (pairSplit n) (pairSplit n),
      hC, hSsub, pairBlock_split]
    simp [T, Matrix.fromBlocks_multiply, hBV]
  have hUt : U*U.transpose=1 := mul_eq_one_comm.mp hU
  refine ⟨U*S,?_,?_⟩
  · change (U*S).transpose*(U*S)=1
    calc
      _ = S.transpose * (U.transpose*U) * S := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hU,Matrix.mul_one,hS]
  · calc
      A*(U*S) = U*((U.transpose*A*U)*S) := by
        simp only [← Matrix.mul_assoc, hUt, Matrix.one_mul]
      _ = _ := by rw [hCS]; simp only [Matrix.mul_assoc]

end CyclicPoint.Layer8
