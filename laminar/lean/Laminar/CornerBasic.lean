/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerDefs
import Laminar.CornerModel
import Laminar.Geometry
import Laminar.SectionAffine

/-! # Laminar, layer 6 (batch 4): determinants of labelled points

`det4` is the `3 × 3` determinant of the differences, `orient` is `det4` of the labelled points, and the general
position hypothesis makes `orient` of four distinct labels nonzero. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

lemma det4_eq_det3 (p q r s : Fin 3 → ℝ) : det4 p q r s = det3 (q - p) (r - p) (s - p) := by
  simp [det4, homog, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove, det3, detR]
  ring

lemma orient_eq_det4 (X : Config n 3) (a b c d : Fin n) :
    orient X ![a, b, c, d] = det4 (X a) (X b) (X c) (X d) := by
  have : X ∘ ![a, b, c, d] = ![X a, X b, X c, X d] := by
    funext i; fin_cases i <;> rfl
  simp only [orient, this, det4]

lemma orient_eq_det3 (X : Config n 3) (a b c d : Fin n) :
    orient X ![a, b, c, d] = det3 (X b - X a) (X c - X a) (X d - X a) := by
  rw [orient_eq_det4, det4_eq_det3]

lemma orient_ne_zero_of_injective (X : Config n 3) (hgp : GeneralPosition X) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orient X ![a, b, c, d] ≠ 0 := by
  have hinj : Function.Injective ![a, b, c, d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_injective _ hinj
  exact (generalPosition_iff_orient_ne_zero hn X).mp hgp _ hinj

lemma gp_ne (X : Config n 3) (hgp : GeneralPosition X) {u v : Fin n} (huv : u ≠ v) : X u ≠ X v := by
  have h := hgp {u, v} (by
    calc ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ ≤ 3 + 1 := by norm_num)
  have hinj := h.injective
  intro hX
  have := @hinj ⟨u, by simp⟩ ⟨v, by simp⟩ hX
  exact huv (congrArg Subtype.val this)

end Laminar
