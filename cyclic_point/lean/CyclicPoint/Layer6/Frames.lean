/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n m : ℕ}

@[simp] lemma normSq_ones (n : ℕ) : Layer1.normSq (ones n) = n := by
  simp [Layer1.normSq, ones]

@[simp] lemma weightedSign_ones (n : ℕ) : weightedSign (ones n) = signMatrix n := by
  ext i j
  simp [weightedSign, ones, Matrix.diagonal_mul, Matrix.mul_diagonal]

@[simp] lemma coefficient_ones {n k : ℕ} (I : Bases n k) : coefficient (ones n) I = 1 := by
  simp [coefficient, ones]

theorem karp_even_frame (h : 2*m ≤ n) :
    (firstColumns (evenFourier n) h).transpose = Real.sqrt (2 / n) • karp (2*m) n := by
  ext a j
  have ha := a.isLt
  have hz : ¬ (n % 2 = 1 ∧ a.val + 1 = n) := by omega
  simp [firstColumns, evenFourier, karp, Matrix.transpose_apply, Matrix.submatrix_apply, hz]

theorem karp_odd_frame (h : 2*m ≤ n-1) :
    (lineFrame (ones n) (firstColumns (oddFourier n) h)).transpose =
      Matrix.diagonal (fun a : Fin (2*m+1) => if a.val = 0 then 1 / Real.sqrt n else Real.sqrt (2 / n)) *
        karp (2*m+1) n := by
  ext a j
  refine Fin.cases ?_ (fun b => ?_) a
  · simp [lineFrame, Matrix.transpose_apply, Matrix.diagonal_mul, karp, ones]
  · have hb := b.isLt
    have hz : ¬ (n % 2 = 0 ∧ b.val + 2 = n) := by omega
    have hp : (b.val + 1) % 2 = 1 ↔ b.val % 2 = 0 := by omega
    simp [lineFrame, firstColumns, oddFourier, Matrix.transpose_apply,
      Matrix.diagonal_mul, Matrix.submatrix_apply, karp, hz, hp]
end CyclicPoint.Layer6
