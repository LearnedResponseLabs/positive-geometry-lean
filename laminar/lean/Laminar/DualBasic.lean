/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualDefs

noncomputable section
open scoped Matrix Topology
open Finset MeasureTheory
namespace Laminar
variable {n k : ℕ}

/-- Each polar constraint is a closed half-space. -/
theorem dual_isClosed_polarAt (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) :
    IsClosed (polarAt S x) := by
  unfold polarAt
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem polarAt_convexHull (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) :
    polarAt (convexHull ℝ S) x = polarAt S x := by
  ext z
  constructor
  · intro hz p hp
    exact hz p (subset_convexHull ℝ S hp)
  · intro hz p hp
    refine convexHull_min (t := {p | ∑ i, z i * (p i - x i) ≤ 1}) (fun p hp => hz p hp) ?_ hp
    intro a ha b hb t s ht hs hts
    change ∑ i, z i * ((t • a + s • b) i - x i) ≤ 1
    have he : (∑ i, z i * ((t • a + s • b) i - x i)) =
        t * (∑ i, z i * (a i - x i)) + s * (∑ i, z i * (b i - x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = t * (z i * (a i - x i)) + s * (z i * (b i - x i)) +
          z i * x i * (t + s - 1) := by ring
        _ = _ := by rw [hts]; ring
    rw [he]
    calc
      _ ≤ t * 1 + s * 1 := add_le_add (mul_le_mul_of_nonneg_left ha ht)
        (mul_le_mul_of_nonneg_left hb hs)
      _ = 1 := by linarith

/-- Coordinate probes give a bound even when the original set is infinite. -/
theorem dual_polarAt_isBounded (S : Set (Fin k → ℝ)) (x : Fin k → ℝ)
    (hx : x ∈ interior (convexHull ℝ S)) :
    Bornology.IsBounded (polarAt (convexHull ℝ S) x) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 / r, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  have hp : x + Pi.single i (r / 2) ∈ convexHull ℝ S := by
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have hm : x + Pi.single i (-(r / 2)) ∈ convexHull ℝ S := by
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_neg]
    rw [abs_of_pos (by positivity)]
    linarith
  have hp' := hz _ hp
  have hm' := hz _ hm
  simp only [Pi.add_apply, add_sub_cancel_left] at hp' hm'
  simp [Pi.single_apply, mul_ite] at hp' hm'
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ hr).mpr
    nlinarith
  · apply (le_div_iff₀ hr).mpr
    nlinarith

theorem volume_polarAt_lt_top (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) (hx : x ∈ interior (convexHull ℝ S)) :
    volume (polarAt (convexHull ℝ S) x) < ⊤ := by
  exact (dual_polarAt_isBounded S x hx).measure_lt_top

/-- A finite hull's polar contains a neighborhood of zero, at every base point. -/
theorem dual_polarAt_mem_nhds (X : Config n k) (x : Fin k → ℝ) :
    polarAt (hull X) x ∈ 𝓝 (0 : Fin k → ℝ) := by
  let U : Set (Fin k → ℝ) := {z | ∀ j, ∑ i, z i * (X j i - x i) < 1}
  have hU : IsOpen U := by
    dsimp [U]
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : Fin k → ℝ) ∈ U := by simp [U]
  apply Filter.mem_of_superset (hU.mem_nhds h0)
  intro z hz
  rw [hull, polarAt_convexHull]
  intro p hp
  obtain ⟨j, rfl⟩ := hp
  exact (hz j).le

theorem dualVolume_pos (X : Config n k) (x : Fin k → ℝ) (hx : x ∈ interior (hull X)) :
    0 < dualVolume (hull X) x := by
  unfold dualVolume
  apply mul_pos (by exact_mod_cast Nat.factorial_pos k)
  apply ENNReal.toReal_pos (ne_of_gt ?_) (ne_of_lt ?_)
  · exact MeasureTheory.Measure.measure_pos_of_mem_nhds volume (dual_polarAt_mem_nhds X x)
  · exact volume_polarAt_lt_top (Set.range X) x hx

end Laminar
