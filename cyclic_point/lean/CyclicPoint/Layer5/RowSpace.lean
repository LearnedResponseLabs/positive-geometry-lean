/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Minors
import CyclicPoint.Layer3.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
open scoped BigOperators
open Matrix
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma samePlane_range (Z W : Matrix (Fin k) (Fin q) ℝ) :
    SamePlane Z W ↔ LinearMap.range Z.vecMulLinear = LinearMap.range W.vecMulLinear := by
  simp only [range_vecMulLinear, Matrix.row_def, SamePlane]

lemma rowSpace_mul (R : Matrix (Fin k) (Fin k) ℝ) (W : Matrix (Fin k) (Fin q) ℝ) :
    Submodule.span ℝ (Set.range (R * W)) ≤ Submodule.span ℝ (Set.range W) := by
  have hr (A : Matrix (Fin k) (Fin q) ℝ) : Submodule.span ℝ (Set.range A) = LinearMap.range A.vecMulLinear := by
    simpa only [Matrix.row_def] using (range_vecMulLinear A).symm
  rw [hr, hr]
  rintro x ⟨v, rfl⟩
  exact ⟨v ᵥ* R, by simp [Matrix.vecMul_vecMul]⟩

lemma samePlane_rowChange (W : Matrix (Fin k) (Fin q) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : R.det ≠ 0) : SamePlane (R * W) W := by
  apply le_antisymm (rowSpace_mul R W)
  have he : R⁻¹ * (R * W) = W := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR), Matrix.one_mul]
  simpa only [he] using rowSpace_mul R⁻¹ (R * W)

theorem samePlane_iff_rowChange (Z W : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W) :
    SamePlane Z W ↔ ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det ≠ 0 ∧ Z = R * W := by
  constructor
  · intro h
    have hz : ∀ i, Z i ∈ LinearMap.range W.vecMulLinear := by
      rw [range_vecMulLinear, Matrix.row_def, ← h]
      intro i
      exact Submodule.subset_span ⟨i,rfl⟩
    choose rows hR using hz
    let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of rows
    have he : Z = R * W := by
      ext i j
      exact congrFun (hR i) j |>.symm
    refine ⟨R, ?_, he⟩
    apply isUnit_iff_ne_zero.mp
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
    intro u v huv
    change u ᵥ* R = v ᵥ* R at huv
    apply hZ
    change u ᵥ* Z = v ᵥ* Z
    rw [he, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, huv]
  · rintro ⟨R,hR,rfl⟩
    exact samePlane_rowChange W R hR

lemma samePlane_part (Z W : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W)
    (h : SamePlane Z W) : part Z = part W := by
  obtain ⟨R,hR,rfl⟩ := (samePlane_iff_rowChange Z W hZ hW).mp h
  exact rowChangePart W R hR

/-- Pullback along the block map, divided by the positive block norm. -/
def blockLinear (D : OrderedBlocks n q) : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z j := z (D.block j) / blockWeights D (D.block j)
  map_add' := by intros; ext j; simp [add_div]
  map_smul' := by intros; ext j; simp [mul_div_assoc]

lemma blockLinear_injective (D : OrderedBlocks n q) : Function.Injective (blockLinear D) := by
  intro z w h
  ext a
  obtain ⟨j,rfl⟩ := D.onto a
  have hh := congrFun h j
  exact (div_left_inj' (blockWeights_pos D _).ne').mp hh

theorem unreduce_samePlane (D : OrderedBlocks n q) (Z W : Matrix (Fin k) (Fin q) ℝ) :
    SamePlane (unreduce D Z) (unreduce D W) ↔ SamePlane Z W := by
  have he (A : Matrix (Fin k) (Fin q) ℝ) :
      Submodule.span ℝ (Set.range (unreduce D A)) =
        Submodule.map (blockLinear D) (Submodule.span ℝ (Set.range A)) := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℝ) (Set.range_comp (blockLinear D) (fun i => A i))
  rw [SamePlane, he, he]
  exact (Submodule.map_injective_of_injective (blockLinear_injective D)).eq_iff

end CyclicPoint.Layer5
