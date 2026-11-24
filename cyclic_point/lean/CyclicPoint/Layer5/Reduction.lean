/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Averaging
import CyclicPoint.Layer5.OddOptimization
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma mean_eq_self (D : OrderedBlocks n q) (w : Fin n → ℝ)
    (hw : ∀ i j, D.block i = D.block j → w i = w j) : blockMean D w = w := by
  funext j
  change PG.mean (Finset.univ.filter (fun i => D.block i = D.block j)) w = w j
  apply PG.mean_of_constant _ _ ⟨j,by simp⟩
  intro i hi
  exact hw i j (Finset.mem_filter.mp hi).2

lemma positive_scale_columns (Y : Matrix (Fin k) (Fin q) ℝ) (hY : PositiveMaximal Y)
    (c : Fin q → ℝ) (hc : ∀ a, 0 < c a) : PositiveMaximal (Y * Matrix.diagonal c) := by
  intro J
  have he : (Y * Matrix.diagonal c).submatrix id (TP.index J) =
      Y.submatrix id (TP.index J) * Matrix.diagonal (c ∘ TP.index J) := by
    ext i j; simp [Matrix.mul_diagonal]
  rw [plucker, he, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_pos (hY J) (Finset.prod_pos (fun i _ => hc _))

lemma mean_unreduce (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ)
    (hY : PositiveMaximal Y) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ Z : Matrix (Fin k) (Fin q) ℝ, PositiveMaximal Z ∧
      collisionMatrix D Y (blockMean D w) = unreduce D Z := by
  let c := fun a => blockSum D w a / (blockSize D a : ℝ)
  let Z := Y * Matrix.diagonal (fun a => c a * blockWeights D a)
  refine ⟨Z, positive_scale_columns Y hY _ (fun a => mul_pos
    (div_pos (blockSum_pos D w hw a) (Nat.cast_pos.mpr (blockSize_pos D a))) (blockWeights_pos D a)), ?_⟩
  ext i j
  change blockMean D w j * Y i (D.block j) = (Y * Matrix.diagonal (fun a => c a * blockWeights D a)) i (D.block j) / _
  rw [Matrix.mul_diagonal]
  dsimp [c]
  rw [mean_block]
  field_simp [(blockWeights_pos D (D.block j)).ne']
  <;> ring

lemma collision_reduce (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q)
    (X : Matrix (Fin k) (Fin n) ℝ) (hX : CollisionCell D X) :
    ∃ Z : Matrix (Fin k) (Fin q) ℝ, PositiveMaximal Z ∧
      part X ≤ weightedPart (blockWeights D) Z ∧
      (part X = weightedPart (blockWeights D) Z → X = unreduce D Z) := by
  obtain ⟨Y,w,hY,hw,rfl⟩ := (collisionCell_iff D hk hkq X).mp hX
  obtain ⟨Z,hZ,he⟩ := mean_unreduce D Y hY w hw
  obtain ⟨_,hle,heq⟩ := blockAveraging D hk hkq Y hY w hw
  refine ⟨Z,hZ,?_,?_⟩
  · simpa only [he, unreduce_part] using hle
  · intro hh
    have hc := heq.mp (by simpa only [he, unreduce_part] using hh)
    rw [mean_eq_self D w hc] at he
    exact he

lemma collision_assemble (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q)
    (Z₀ : Matrix (Fin k) (Fin q) ℝ) (hZ₀ : PositiveMaximal Z₀)
    (hopt : ∀ Z, PositiveMaximal Z → weightedPart (blockWeights D) Z ≤ weightedPart (blockWeights D) Z₀ ∧
      (weightedPart (blockWeights D) Z = weightedPart (blockWeights D) Z₀ ↔ SamePlane Z Z₀)) :
    CollisionCell D (unreduce D Z₀) ∧
    ∀ X, CollisionCell D X → part X ≤ part (unreduce D Z₀) ∧
      (part X = part (unreduce D Z₀) ↔ SamePlane X (unreduce D Z₀)) := by
  have hX₀ := unreduce_cell D hkq Z₀ hZ₀
  refine ⟨hX₀,fun X hX => ?_⟩
  obtain ⟨Z,hZ,hle,he⟩ := collision_reduce D hk hkq X hX
  obtain ⟨hbound,heq⟩ := hopt Z hZ
  constructor
  · rw [unreduce_part]
    exact hle.trans hbound
  · constructor
    · intro hh
      rw [unreduce_part] at hh
      have hv : part X = weightedPart (blockWeights D) Z := le_antisymm hle (hh ▸ hbound)
      rw [he hv]
      exact (unreduce_samePlane D Z Z₀).mpr (heq.mp (hv.symm.trans hh))
    · intro hsame
      exact samePlane_part X _ (cell_fullRank D hkq X hX) (cell_fullRank D hkq _ hX₀) hsame

lemma orient_positive (Q : Matrix (Fin q) (Fin k) ℝ) (hk : 0 < k) (hs : OneStrictSign Q) :
    ∃ Z : Matrix (Fin k) (Fin q) ℝ, PositiveMaximal Z ∧
      ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det ≠ 0 ∧ Z = R * Q.transpose := by
  classical
  rcases hs with hp | hn
  · refine ⟨Q.transpose, ?_, 1, by simp, by simp⟩
    simpa only [PositiveMaximal, plucker_transpose] using hp
  · let a : Fin k := ⟨0,hk⟩
    let R : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => if i = a then -1 else 1)
    have hd : R.det = -1 := by
      rw [Matrix.det_diagonal]
      simp
    refine ⟨R * Q.transpose, ?_, R, by rw [hd]; norm_num, rfl⟩
    intro I
    rw [rowChangeMinor, hd, plucker_transpose]
    exact mul_pos_of_neg_of_neg (by norm_num) (hn I)
end CyclicPoint.Layer5
