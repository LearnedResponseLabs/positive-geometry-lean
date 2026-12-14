/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecDefs
import Laminar.CornerBasic

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}

lemma posSec_affine_vanishing (f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (p x : Fin 3 → ℝ)
    (hf : f p = 0) : f x = f.linear (x - p) := by
  simpa only [vsub_eq_sub, hf, sub_zero] using (f.linearMap_vsub x p).symm

theorem throughPlane_plucker (X : Config n 3) (p : Fin 3 → ℝ) (f : Fin 3 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    (hf : ∀ r, f r p = 0) (i j k : Fin n) :
    Matrix.det (Matrix.of fun r s => f r (X (![i, j, k] s))) =
      Matrix.det (Matrix.of fun r s => (f r).linear (Pi.single s 1)) * det4 p (X i) (X j) (X k) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := fun r s => (f r).linear (Pi.single s 1)
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun r s => (X (![i, j, k] s) - p) r
  have hmat : (Matrix.of fun r s => f r (X (![i, j, k] s))) = L * D := by
    ext r s
    rw [Matrix.of_apply, posSec_affine_vanishing (f r) p _ (hf r), section_linear_dot]
    rfl
  have hdet : D.det = det4 p (X i) (X j) (X k) := by
    rw [Matrix.det_fin_three D, det4_eq_det3]
    simp [D, det3, detR]
    ring
  rw [hmat, Matrix.det_mul, hdet]
  rfl

def posSecCoordinate (p : Fin 3 → ℝ) (r : Fin 3) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj r).toAffineMap - AffineMap.const ℝ (Fin 3 → ℝ) (p r)

lemma posSec_coordinate_mem (X : Config n 3) (p : Fin 3 → ℝ) (r : Fin 3) :
    (fun i => (X i - p) r) ∈ throughPlane X p := by
  apply Submodule.subset_span
  refine ⟨posSecCoordinate p r, ?_, ?_⟩ <;> simp [posSecCoordinate]

lemma posSec_through_span (X : Config n 3) (p : Fin 3 → ℝ) :
    throughPlane X p = Submodule.span ℝ (Set.range (fun r i => (X i - p) r)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨f, hf, rfl⟩
    have he : (fun i => f (X i)) =
        ∑ r : Fin 3, f.linear (Pi.single r 1) • (fun i => (X i - p) r) := by
      ext i
      rw [posSec_affine_vanishing f p _ hf, section_linear_dot]
      simp [dotProduct, Finset.sum_apply]
    rw [he]
    exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    exact posSec_coordinate_mem X p r

lemma posSec_coordinate_det (X : Config n 3) (p : Fin 3 → ℝ) (i j k : Fin n) :
    Matrix.det (Matrix.of fun r s => (X (![i, j, k] s) - p) r) = det4 p (X i) (X j) (X k) := by
  rw [Matrix.det_fin_three, det4_eq_det3]
  simp [det3, detR]
  ring

theorem throughPlane_tp (X : Config n 3) (hpos : AllPositive X) (hn : 3 ≤ n) (p : Fin 3 → ℝ)
    (hp : ∀ i j k : Fin n, i < j → j < k → 0 < det4 p (X i) (X j) (X k)) :
    Module.finrank ℝ (throughPlane X p) = 3 ∧
      ∃ w : Fin 3 → Fin n → ℝ, (∀ r, w r ∈ throughPlane X p) ∧
        ∀ i j k : Fin n, i < j → j < k → 0 < Matrix.det (Matrix.of fun r s => w r (![i, j, k] s)) := by
  let w : Fin 3 → Fin n → ℝ := fun r i => (X i - p) r
  have hminor (i j k : Fin n) (hij : i < j) (hjk : j < k) :
      0 < Matrix.det (Matrix.of fun r s => w r (![i, j, k] s)) := by
    rw [show (Matrix.of fun r s => w r (![i, j, k] s)) =
      (Matrix.of fun r s => (X (![i, j, k] s) - p) r) from rfl, posSec_coordinate_det]
    exact hp i j k hij hjk
  refine ⟨?_, w, posSec_coordinate_mem X p, hminor⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  let E : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v s => v (![i, j, k] s)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hind : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp E
    exact Matrix.linearIndependent_rows_of_det_ne_zero
      (ne_of_gt (hminor i j k (by change (0 : ℕ) < 1; omega) (by change (1 : ℕ) < 2; omega)))
  rw [posSec_through_span]
  exact finrank_span_eq_card hind

end Laminar
