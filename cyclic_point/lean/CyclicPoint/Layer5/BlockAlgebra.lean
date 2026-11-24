/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Charts
import CyclicPoint.Layer4
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

def blockSum (D : OrderedBlocks n q) (w : Fin n → ℝ) (a : Fin q) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => D.block j = a), w j

def blockLift (D : OrderedBlocks n q) (w : Fin n → ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  fun a j => if D.block j = a then w j else 0

lemma collisionMatrix_mul (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) :
    collisionMatrix D Y w = Y * blockLift D w := by
  ext i j
  simp only [Matrix.mul_apply, blockLift, collisionMatrix, mul_ite, mul_zero]
  simp [eq_comm, mul_comm]

lemma blockLift_gram (D : OrderedBlocks n q) (w : Fin n → ℝ) :
    blockLift D w * (blockLift D w).transpose = Matrix.diagonal (blockSum D (fun j => w j ^ 2)) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockLift, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp only [blockSum, Finset.sum_filter, pow_two]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro j _
    by_cases ha : D.block j = a
    · have hb : D.block j ≠ b := by simpa [ha] using hab
      simp [ha, hab]
    · simp [ha]

lemma blockLift_one (D : OrderedBlocks n q) (w : Fin n → ℝ) :
    (blockLift D w).mulVec (fun _ => 1) = blockSum D w := by
  ext a
  simp [Matrix.mulVec, dotProduct, blockLift, blockSum, Finset.sum_filter]

lemma sign_block (D : OrderedBlocks n q) (i j : Fin n) (hne : D.block i ≠ D.block j) :
    signMatrix n i j = signMatrix q (D.block i) (D.block j) := by
  have he : i < j ↔ D.block i < D.block j := by
    constructor
    · intro h; exact lt_of_le_of_ne (D.monotone h.le) hne
    · intro h; by_contra hh; exact (not_le_of_gt h) (D.monotone (le_of_not_gt hh))
  have he' : j < i ↔ D.block j < D.block i := by
    constructor
    · intro h; exact lt_of_le_of_ne (D.monotone h.le) hne.symm
    · intro h; by_contra hh; exact (not_le_of_gt h) (D.monotone (le_of_not_gt hh))
  simp [signMatrix, he, he']

lemma blockLift_entry (D : OrderedBlocks n q) (w : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin q) :
    (blockLift D w * M * (blockLift D w).transpose) a b =
      ∑ i ∈ Finset.univ.filter (fun i => D.block i = a),
        ∑ j ∈ Finset.univ.filter (fun j => D.block j = b), w i * M i j * w j := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockLift, Finset.sum_filter]
  simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : D.block i = a <;> simp [hi, mul_assoc]

lemma blockLift_sign (D : OrderedBlocks n q) (w : Fin n → ℝ) :
    blockLift D w * signMatrix n * (blockLift D w).transpose = weightedSign (blockSum D w) := by
  ext a b
  by_cases hab : a = b
  · subst b
    have hsk : (blockLift D w * signMatrix n * (blockLift D w).transpose).transpose =
        -(blockLift D w * signMatrix n * (blockLift D w).transpose) := by
      simp [Matrix.transpose_mul, Layer1.signSkew, Matrix.mul_assoc]
    have hh := congrFun (congrFun hsk a) a
    have hz : (blockLift D w * signMatrix n * (blockLift D w).transpose) a a = 0 := by
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hh
      linarith
    rw [hz]
    simp [weightedSign, Matrix.diagonal_mul, Matrix.mul_diagonal, signMatrix]
  · rw [blockLift_entry]
    simp only [weightedSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => D.block i = a),
          ∑ j ∈ Finset.univ.filter (fun j => D.block j = b), w i * signMatrix q a b * w j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        rw [sign_block D i j (by simpa [hi',hj'] using hab), hi', hj']
      _ = _ := by simp only [blockSum, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

lemma gram_collision (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) :
    collisionMatrix D Y w * (collisionMatrix D Y w).transpose =
      Y * Matrix.diagonal (blockSum D (fun j => w j ^ 2)) * Y.transpose := by
  rw [collisionMatrix_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (blockLift D w), blockLift_gram]

lemma numerator_collision (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) :
    (PG.total (bases n k) (TP.maxMinor (collisionMatrix D Y w)))^2 =
      (∑ J : Bases q k, coefficient (blockSum D w) J * plucker Y J)^2 := by
  have he : collisionMatrix D Y w * signMatrix n * (collisionMatrix D Y w).transpose =
      Y * weightedSign (blockSum D w) * Y.transpose := by
    rw [collisionMatrix_mul, Matrix.transpose_mul]
    calc
      _ = Y * (blockLift D w * signMatrix n * (blockLift D w).transpose) * Y.transpose := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [blockLift_sign]
  have ho : (collisionMatrix D Y w).mulVec (fun _ => 1) = Y.mulVec (blockSum D w) := by
    rw [collisionMatrix_mul, ← Matrix.mulVec_mulVec, blockLift_one]
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨m,hm⟩ := hk
    have hk : k = 2*m := by omega
    clear hm
    subst k
    rw [Layer4.even_numerator_unweighted, he, Layer4.even_numerator]
  · obtain ⟨m,hm⟩ := hk
    have hk : k = 2*m+1 := by omega
    clear hm
    subst k
    rw [Layer4.odd_numerator_unweighted, he, ho, Layer4.odd_numerator]

lemma squares_gram (X : Matrix (Fin k) (Fin n) ℝ) :
    PG.squares (bases n k) (TP.maxMinor X) = (X * X.transpose).det := by
  classical
  rw [gram_plucker]
  unfold PG.squares bases
  rw [Finset.sum_subtype (p := fun I : Finset (Fin n) => I.card = k) _ (by intro I; simp)]
  apply Finset.sum_congr rfl
  intro I _
  simp only [TP.maxMinor, dif_pos I.property, plucker]

lemma part_collision (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) :
    part (collisionMatrix D Y w) =
      (∑ J : Bases q k, coefficient (blockSum D w) J * plucker Y J)^2 /
        (Y * Matrix.diagonal (blockSum D (fun j => w j ^ 2)) * Y.transpose).det := by
  unfold part PG.participation
  rw [numerator_collision, squares_gram, gram_collision]

end CyclicPoint.Layer5
