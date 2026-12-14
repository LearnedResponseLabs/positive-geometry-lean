/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionDefs

noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

lemma section_linear_dot (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (x : Fin k → ℝ) :
    f x = (fun j => f (Pi.single j 1)) ⬝ᵥ x := by
  classical
  have hx : x = ∑ j : Fin k, x j • Pi.single j 1 := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma section_affine_dot (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x : Fin k → ℝ) :
    h x = (fun j => h.linear (Pi.single j 1)) ⬝ᵥ x + h 0 := by
  calc
    h x = h.linear x + h 0 := congrFun h.decomp x
    _ = _ := by rw [section_linear_dot]

theorem separable_iff_strictlySeparates (X : Config n k) (col : Fin n → Bool) :
    Separable X col ↔ ∃ h : (Fin k → ℝ) →ᵃ[ℝ] ℝ, StrictlySeparates X h col := by
  constructor
  · rintro ⟨a, b, hab⟩
    let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => a ⬝ᵥ x
        map_add' := fun x y => dotProduct_add a x y
        map_smul' := by intro r x; simp [dotProduct_smul] }
    refine ⟨f.toAffineMap + AffineMap.const ℝ (Fin k → ℝ) b, ?_⟩
    intro i
    exact hab i
  · rintro ⟨h, hs⟩
    refine ⟨fun j => h.linear (Pi.single j 1), h 0, ?_⟩
    intro i
    simpa only [← section_affine_dot] using hs i

lemma crossPt_eq_lineMap (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ) :
    crossPt h x y = AffineMap.lineMap x y (h x / (h x - h y)) := by
  simp [crossPt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]

lemma crossPt_zero (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ)
    (hne : h x ≠ h y) : h (crossPt h x y) = 0 := by
  rw [crossPt_eq_lineMap, h.apply_lineMap]
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul]
  field_simp [sub_ne_zero.mpr hne]
  <;> ring

lemma crossPt_mem_openSegment (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ)
    (hx : 0 < h x) (hy : h y < 0) : crossPt h x y ∈ openSegment ℝ x y := by
  rw [crossPt_eq_lineMap]
  apply lineMap_mem_openSegment
  constructor
  · exact div_pos hx (by linarith)
  · exact (div_lt_one (by linarith : 0 < h x - h y)).mpr (by linarith)

end Laminar
