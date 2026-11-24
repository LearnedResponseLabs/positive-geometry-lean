/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Algebra
noncomputable section
namespace CyclicPoint.Layer3

theorem compound_mul {n r : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Layer1.compound (r:=r) (A*B) = Layer1.compound A * Layer1.compound B := by
  ext I J
  have h : (A*B).submatrix (TP.index I) (TP.index J) =
      A.submatrix (TP.index I) id * B.submatrix id (TP.index J) := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [Layer1.compound, h, cauchyBinet_bases]
  rfl

theorem compound_transpose {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Layer1.compound (r:=r) A.transpose = (Layer1.compound A).transpose := by
  ext I J
  change (A.transpose.submatrix (TP.index I) (TP.index J)).det =
    (A.submatrix (TP.index J) (TP.index I)).det
  exact Matrix.det_transpose _

theorem compound_one (n r : ℕ) :
    Layer1.compound (r:=r) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  classical
  ext I J
  by_cases he : I = J
  · subst J
    have hi : Function.Injective (TP.index I) :=
      Subtype.val_injective.comp (I.1.orderIsoOfFin I.2).injective
    have h : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (TP.index I) (TP.index I) = 1 := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.one_apply, hi.eq_iff]
    simp [Layer1.compound, h]
  · have hn : ¬ I.1 ⊆ J.1 := by
      intro h
      apply he
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le h (by rw [I.2, J.2])
    obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp hn
    let a : Fin r := (I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩
    have ha : TP.index I a = i :=
      congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨i, hi⟩)
    have hz : ∀ b, ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (TP.index I) (TP.index J)) a b = 0 := by
      intro b
      have hne : i ≠ TP.index J b := by
        intro hh
        apply hj
        rw [hh]
        exact (J.1.orderIsoOfFin J.2 b).property
      simp [Matrix.submatrix_apply, Matrix.one_apply, ha, hne]
    have hd := Matrix.det_eq_zero_of_row_eq_zero a hz
    simpa [Layer1.compound, Matrix.one_apply, he] using hd

theorem compound_orthogonal {n r : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) :
    (Layer1.compound (r:=r) U).transpose * Layer1.compound U = 1 := by
  rw [← compound_transpose, ← compound_mul, hU, compound_one]

end CyclicPoint.Layer3
