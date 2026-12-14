/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCaps

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- A linear pairing equal to one cuts out a proper affine subspace. -/
lemma dual_volume_hyperplane (a : Fin k → ℝ) :
    volume {z : Fin k → ℝ | ∑ i, z i * a i = 1} = 0 := by
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, z i * a i
      map_add' := by intro z w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro t z; simp [mul_assoc, Finset.mul_sum] }
  let A : AffineSubspace ℝ (Fin k → ℝ) := (affineSpan ℝ ({1} : Set ℝ)).comap L.toAffineMap
  have hA : A ≠ ⊤ := by
    intro he
    have hz : (0 : Fin k → ℝ) ∈ A := by rw [he]; trivial
    simpa [A, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton, L] using hz
  have he : (A : Set (Fin k → ℝ)) = {z | ∑ i, z i * a i = 1} := by
    ext z
    simp [A, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton, L]
  rw [← he]
  exact Measure.addHaar_affineSubspace volume A hA

lemma dual_polar_insert (S : Set (Fin k → ℝ)) (v x : Fin k → ℝ) :
    polarAt (insert v S) x = polarAt S x ∩ {z | ∑ i, z i * (v i - x i) ≤ 1} := by
  ext z
  simp [polarAt, and_comm]

/-- The cap-removal volume identity in barycentric support coordinates. -/
lemma dual_volume_cap (S : Set (Fin k → ℝ)) (y : Fin (k+1) → Fin k → ℝ)
    (x : Fin k → ℝ) (hD : (homog y).det ≠ 0) (q : Fin (k+1))
    (hq : bary y x q < 0) (hpos : ∀ i, i ≠ q → 0 < bary y x i)
    (hy : ∀ i, i ≠ q → y i ∈ S)
    (hS : ∀ p ∈ S, bary y p q ≤ 0 ∧ ∀ i, i ≠ q → 0 ≤ bary y p i)
    (hx : x ∈ interior (convexHull ℝ S)) :
    dualVolume (convexHull ℝ (insert (y q) S)) x =
      dualVolume (convexHull ℝ S) x + simplexForm y x := by
  let P := polarAt S x
  let N := polarAt (insert (y q) S) x
  let R := dualSlackRegion y x
  have hcap : P ∩ {z | 1 ≤ ∑ j, z j * (y q j - x j)} = R :=
    dual_cap_eq_region S y x hD q hq hpos hy hS
  have hN : N = P ∩ {z | ∑ j, z j * (y q j - x j) ≤ 1} := dual_polar_insert S (y q) x
  have hRsub : R ⊆ P := hcap ▸ Set.inter_subset_left
  have hNsub : N ⊆ P := hN ▸ Set.inter_subset_left
  have hPtop : volume P ≠ ⊤ := by
    have := volume_polarAt_lt_top S x hx
    rw [polarAt_convexHull] at this
    exact this.ne
  have hRtop : volume R ≠ ⊤ := ne_top_of_le_ne_top hPtop (measure_mono hRsub)
  have hNtop : volume N ≠ ⊤ := ne_top_of_le_ne_top hPtop (measure_mono hNsub)
  have hRm : MeasurableSet R := by
    apply (dual_isClosed_cornerSimplex k).measurableSet.preimage
    fun_prop
  have hunion : N ∪ R = P := by
    rw [hN, ← hcap]
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases le_total (∑ j, z j * (y q j - x j)) 1 with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
  have hnull : volume (N ∩ R) = 0 := by
    apply measure_mono_null _ (dual_volume_hyperplane (fun j => y q j - x j))
    intro z hz
    have hn := hz.1
    have hr := hz.2
    rw [hN] at hn
    rw [← hcap] at hr
    exact le_antisymm hn.2 hr.2
  have hvol : volume P = volume N + volume R := by
    have h := measure_union_add_inter (μ := volume) N hRm
    rw [hunion, hnull, add_zero] at h
    exact h
  have hreal : (volume P).toReal = (volume N).toReal + (volume R).toReal := by
    rw [hvol, ENNReal.toReal_add hNtop hRtop]
  have hμ : ∀ i, bary y x i ≠ 0 := by
    intro i
    by_cases hi : i = q
    · simpa [hi] using hq.ne
    · exact (hpos i hi).ne'
  have hsf : simplexForm y x < 0 := by
    rw [simplexForm_eq_bary]
    apply one_div_neg.mpr
    apply mul_neg_of_pos_of_neg (abs_pos.mpr hD)
    change ∏ i, bary y x i < 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
    exact mul_neg_of_pos_of_neg (Finset.prod_pos fun i hi => hpos i (Finset.mem_erase.mp hi).1) hq
  have hr := dual_signed_slack_volume y x hD hμ
  rw [abs_of_neg hsf] at hr
  change (k.factorial : ℝ) * (volume R).toReal = -simplexForm y x at hr
  rw [dualVolume, dualVolume, polarAt_convexHull, polarAt_convexHull]
  change (k.factorial : ℝ) * (volume N).toReal = (k.factorial : ℝ) * (volume P).toReal + _
  nlinarith

end Laminar
