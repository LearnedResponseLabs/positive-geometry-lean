/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecBook
import Laminar.CornerCrossThm

noncomputable section
open scoped Matrix
namespace Laminar

def posSecD {m : ℕ} (X : Config (m + 4) 3) (i : ℕ) : ℝ :=
  orient X ![0, posSecPage m i, posSecPage m (i + 1), posSecPage m (i + 2)] -
    orient X ![Fin.last (m + 3), posSecPage m i, posSecPage m (i + 1), posSecPage m (i + 2)]

lemma posSecD_pos {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    {i : ℕ} (hi : i + 2 < m + 2) : 0 < posSecD X i := by
  have hD := posSec_data X hpos
  have ha := hD.alpha_pos hi
  have hb := hD.beta_neg hi
  rw [posSec_bookSign X hpos, one_mul] at ha hb
  exact sub_pos.mpr (lt_trans hb ha)

lemma posSecF_eq {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    {i : ℕ} (hi : i + 2 < m + 2) (t : ℝ) :
    bookF X 0 (Fin.last (m + 3)) (posSecPage m) i (i + 1) (i + 2) t =
      (-1 : ℝ) ^ i * posSecD X i *
        (t - bookT X 0 (Fin.last (m + 3)) (posSecPage m) i) := by
  have hd := ne_of_gt (posSecD_pos X hpos hi)
  unfold bookF
  rw [posSec_bookSign X hpos, mul_one, det4_edge]
  simp only [← orient_eq_det4]
  rw [orient_swap_last X 0, orient_swap_last X (Fin.last (m + 3))]
  unfold bookT
  change (-1 : ℝ) ^ (i + 1 + 1) * ((1 - t) * -_ + t * -_) =
    (-1 : ℝ) ^ i * posSecD X i * (t - _ / posSecD X i)
  rw [pow_add, pow_add]
  field_simp
  simp only [posSecD]
  ring

lemma posSecF_zero {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (hm : 1 ≤ m) (t : ℝ) :
    (0 < bookF X 0 (Fin.last (m + 3)) (posSecPage m) 0 1 2 t ↔
      bookT X 0 (Fin.last (m + 3)) (posSecPage m) 0 < t) ∧
    (bookF X 0 (Fin.last (m + 3)) (posSecPage m) 0 1 2 t < 0 ↔
      t < bookT X 0 (Fin.last (m + 3)) (posSecPage m) 0) := by
  rw [posSecF_eq X hpos (by omega)]
  have hd := posSecD_pos X hpos (i := 0) (by omega)
  simp only [pow_zero, one_mul]
  constructor
  · rw [mul_pos_iff_of_pos_left hd, sub_pos]
  · simp [mul_neg_iff, hd, not_lt.mpr hd.le, sub_neg]

lemma posSecF_one {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (hm : 2 ≤ m) (t : ℝ) :
    (0 < bookF X 0 (Fin.last (m + 3)) (posSecPage m) 1 2 3 t ↔
      t < bookT X 0 (Fin.last (m + 3)) (posSecPage m) 1) ∧
    (bookF X 0 (Fin.last (m + 3)) (posSecPage m) 1 2 3 t < 0 ↔
      bookT X 0 (Fin.last (m + 3)) (posSecPage m) 1 < t) := by
  rw [posSecF_eq X hpos (by omega)]
  have hd := posSecD_pos X hpos (i := 1) (by omega)
  simp only [pow_one, neg_one_mul, neg_mul, neg_pos, neg_neg_iff_pos, one_mul]
  constructor
  · simp [mul_neg_iff, hd, not_lt.mpr hd.le, sub_neg]
  · rw [mul_pos_iff_of_pos_left hd, sub_pos]

lemma posSecF_two {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (hm : 3 ≤ m) (t : ℝ) :
    0 < bookF X 0 (Fin.last (m + 3)) (posSecPage m) 2 3 4 t ↔
      bookT X 0 (Fin.last (m + 3)) (posSecPage m) 2 < t := by
  rw [posSecF_eq X hpos (by omega)]
  have hd := posSecD_pos X hpos (i := 2) (by omega)
  norm_num only [even_two, Even.neg_pow, one_pow, one_mul]
  rw [mul_pos_iff_of_pos_left hd, sub_pos]

lemma posSec_triple_three {i j k : ℕ} (h : BookTriple 3 i j k) :
    i = 0 ∧ j = 1 ∧ k = 2 := by
  unfold BookTriple at h
  omega

lemma posSec_triple_four {i j k : ℕ} (h : BookTriple 4 i j k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
  simp only [BookTriple, Nat.odd_iff] at h
  omega

end Laminar
