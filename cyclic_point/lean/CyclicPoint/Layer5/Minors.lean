/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Defs
import CyclicPoint.Endpoint
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

theorem separated_strictMono {D : OrderedBlocks n q} {I : Bases n k} (h : Separated D I) :
    StrictMono (fun a => D.block (TP.index I a)) :=
  (D.monotone.comp (index_strictMono I).monotone).strictMono_of_injective (fun a b => h a b)

theorem collision_minor (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) (I : Bases n k) :
    plucker (collisionMatrix D Y w) I = if Separated D I then
      (∏ a, w (TP.index I a)) * (Y.submatrix id (fun a => D.block (TP.index I a))).det else 0 := by
  classical
  have he : (collisionMatrix D Y w).submatrix id (TP.index I) =
      Y.submatrix id (fun a => D.block (TP.index I a)) * Matrix.diagonal (w ∘ TP.index I) := by
    ext a b
    simp [collisionMatrix, Matrix.mul_diagonal, mul_comm]
  rw [plucker, he, Matrix.det_mul, Matrix.det_diagonal]
  by_cases h : Separated D I
  · simp [h, Function.comp_def, mul_comm]
  · rw [if_neg h]
    obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp h
    have hz : (Y.submatrix id (fun a => D.block (TP.index I a))).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro i
      simp [hab]
    rw [hz, zero_mul]

/-- The sorted image of an increasing injection, with its original enumeration. -/
def imageBasis {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f) : Bases b a :=
  ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp⟩

lemma index_imageBasis {a b : ℕ} (f : Fin a → Fin b) (hf : StrictMono f) :
    TP.index (imageBasis f hf.injective) = f := by
  exact (Finset.orderEmbOfFin_unique (imageBasis f hf.injective).2
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hf).symm

lemma collisionMatrix_cell (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ)
    (hY : PositiveMaximal Y) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    CollisionCell D (collisionMatrix D Y w) := by
  intro I
  constructor
  · intro h
    rw [collision_minor, if_pos h]
    apply mul_pos (Finset.prod_pos (fun a _ => hw _))
    have hmono := separated_strictMono h
    have hp := hY (imageBasis _ hmono.injective)
    simpa only [plucker, index_imageBasis _ hmono] using hp
  · intro h
    rw [collision_minor, if_neg h]

lemma blockSize_pos (D : OrderedBlocks n q) (a : Fin q) : 0 < blockSize D a := by
  obtain ⟨j,hj⟩ := D.onto a
  exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩

lemma blockWeights_pos (D : OrderedBlocks n q) (a : Fin q) : 0 < blockWeights D a :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockSize_pos D a))

theorem unreduce_cell (D : OrderedBlocks n q) (hkq : k ≤ q) (Z : Matrix (Fin k) (Fin q) ℝ)
    (hZ : PositiveMaximal Z) : CollisionCell D (unreduce D Z) := by
  have he : unreduce D Z = collisionMatrix D Z (fun j => (blockWeights D (D.block j))⁻¹) := by
    ext i j
    simp [unreduce, collisionMatrix, div_eq_mul_inv, mul_comm]
  rw [he]
  exact collisionMatrix_cell D Z hZ _ (fun j => inv_pos.mpr (blockWeights_pos D _))

lemma blockMean_pos (D : OrderedBlocks n q) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (j : Fin n) :
    0 < blockMean D w j := by
  apply div_pos _ (Nat.cast_pos.mpr (blockSize_pos D _))
  apply Finset.sum_pos
  · intro i hi; exact hw i
  · exact ⟨j, by simp⟩

end CyclicPoint.Layer5
