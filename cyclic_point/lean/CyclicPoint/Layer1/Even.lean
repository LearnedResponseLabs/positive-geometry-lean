/- SPDX-License-Identifier: Apache-2.0
Algebraic and integral-order parts of the even-minor development. -/
import CyclicPoint.Layer1.Border
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {n r : ℕ}
theorem emptyMinor (x y : Fin 0 → ℤ) : (orderedSign x y).det = 1 :=
  Matrix.det_isEmpty

theorem diagonalScaling (M : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (I J : Bases n r) :
    compound (Matrix.diagonal s * M * Matrix.diagonal s) I J =
      minorScale s I * minorScale s J * compound M I J := by
  unfold compound minorScale
  have hm : (Matrix.diagonal s * M * Matrix.diagonal s).submatrix (TP.index I) (TP.index J) =
      Matrix.of (fun a b => s (TP.index I a) *
        (M.submatrix (TP.index I) (TP.index J)) a b * s (TP.index J b)) := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hm]
  exact det_row_column_scale _ _ _

theorem scalePositive (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (I : Bases n r) :
    0 < minorScale s I := by
  exact Finset.prod_pos (fun a _ => hs (TP.index I a))

theorem evenSymmetric (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (he : Even r) (I J : Bases n r) :
    compound M I J = compound M J I := by
  unfold compound
  have hm : (M.submatrix (TP.index I) (TP.index J)).transpose =
      -(M.submatrix (TP.index J) (TP.index I)) := by
    ext a b
    exact congrFun (congrFun hM (TP.index J a)) (TP.index I b)
  rw [← Matrix.det_transpose, hm, Matrix.det_neg]
  simp [he.neg_one_pow]

theorem endpointVertices (I J : Bases n r) (h : r = 0 ∨ r = n) : I = J := by
  apply Subtype.ext
  rcases h with h | h
  · have hi : I.1 = ∅ := Finset.card_eq_zero.mp (I.2.trans h)
    have hj : J.1 = ∅ := Finset.card_eq_zero.mp (J.2.trans h)
    exact hi.trans hj.symm
  · have hi : I.1 = Finset.univ := Finset.eq_univ_of_card I.1 (by simpa using I.2.trans h)
    have hj : J.1 = Finset.univ := Finset.eq_univ_of_card J.1 (by simpa using J.2.trans h)
    exact hi.trans hj.symm

lemma perturbBounds (x y : Fin r → ℤ) (e : Fin r → Bool) (b : Fin r) :
    3*y b-1 ≤ perturbed x y e b ∧ perturbed x y e b ≤ 3*y b+1 := by
  unfold perturbed
  split_ifs <;> omega

lemma perturbSign (x y : Fin r → ℤ) (e : Fin r → Bool) (a b : Fin r)
    (hne : x a ≠ y b) :
    signEntry (3*x a) (perturbed x y e b) = signEntry (x a) (y b) := by
  have hb := perturbBounds x y e b
  unfold signEntry
  split_ifs <;> first | rfl | omega

theorem perturbOrder (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (e : Fin r → Bool) :
    StrictMono (fun a => 3 * x a) ∧ StrictMono (perturbed x y e) ∧
    (∀ a b, 3 * x a ≠ perturbed x y e b) ∧
    (∀ a b, x a ≠ y b →
      signEntry (3 * x a) (perturbed x y e b) = signEntry (x a) (y b)) := by
  refine ⟨?_, ?_, ?_, perturbSign x y e⟩
  · intro a b h
    have hh := hx h
    change 3*x a < 3*x b
    omega
  · intro a b h
    have hh := hy h
    have ha := perturbBounds x y e a
    have hb := perturbBounds x y e b
    omega
  · intro a b
    by_cases h : ∃ c, x c = y b
    · simp only [perturbed, h, if_true]
      split_ifs <;> omega
    · have hne : x a ≠ y b := fun hh => h ⟨a,hh⟩
      simp only [perturbed, h, if_false, add_zero]
      omega
end CyclicPoint.Layer1
