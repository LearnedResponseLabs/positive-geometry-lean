/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityBasic
import Laminar.FisherExit

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fiberDensity_seed_sum (μ : Fin 2 → ℝ) : ∑ i, seedBary μ i = 1 := by
  simp [seedBary, Fin.sum_univ_succ] <;> ring

lemma fiberDensity_seed_nonneg (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) :
    ∀ i, 0 ≤ seedBary μ i := by
  rcases hμ with ⟨h0,h1,h2⟩
  intro i
  fin_cases i <;> simp [seedBary] <;> linarith

lemma fiberDensity_orient_sum (w : Fin 4 → ℝ) :
    ∑ j, orientW w j = w 0 - sinkWeight w := by
  simp [orientW, sinkWeight, Fin.sum_univ_succ]
  ring

lemma fiberDensity_ratio_le (w lam : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 0) :
    exitRatio w lam ≤ lam i / w i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma fiberDensity_ratio_eq_iff (w lam : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 0) :
    lam i / w i = exitRatio w lam ↔ ∀ j, j ≠ 0 → lam i / w i ≤ lam j / w j := by
  constructor
  · intro h j hj
    rw [h]
    exact fiberDensity_ratio_le w lam j hj
  · intro h
    exact le_antisymm (le_min (h 1 (by decide)) (le_min (h 2 (by decide)) (h 3 (by decide))))
      (fiberDensity_ratio_le w lam i hi)

lemma fiberDensity_exit_domain (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) :
    0 ≤ exitRatio w (seedBary μ) ∧
      0 < 1 + (∑ j, orientW w j) * exitRatio w (seedBary μ) := by
  have hn := fiberDensity_seed_nonneg μ hμ
  have hr : 0 ≤ exitRatio w (seedBary μ) :=
    le_min (div_nonneg (hn 1) (hw 1).le)
      (le_min (div_nonneg (hn 2) (hw 2).le) (div_nonneg (hn 3) (hw 3).le))
  refine ⟨hr, ?_⟩
  have hb (i : Fin 4) (hi : i ≠ 0) : exitRatio w (seedBary μ) * w i ≤ seedBary μ i :=
    (le_div_iff₀ (hw i)).mp (fiberDensity_ratio_le w (seedBary μ) i hi)
  by_cases hz : exitRatio w (seedBary μ) = 0
  · simp [hz]
  · have hp := mul_pos (hw 0) (lt_of_le_of_ne hr (Ne.symm hz))
    have hb1 := hb 1 (by decide)
    have hb2 := hb 2 (by decide)
    have hb3 := hb 3 (by decide)
    rw [fiberDensity_orient_sum]
    change exitRatio w (seedBary μ) * w 1 ≤ μ 0 at hb1
    change exitRatio w (seedBary μ) * w 2 ≤ μ 1 at hb2
    change exitRatio w (seedBary μ) * w 3 ≤ 1-μ 0-μ 1 at hb3
    dsimp [sinkWeight]
    nlinarith

lemma fiberDensity_rho_exit (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) :
    rho (∑ j, orientW w j) (exitTime w (seedBary μ)) = exitRatio w (seedBary μ) := by
  exact fisher_rho_inverse _ _ (fiberDensity_exit_domain w hw μ hμ).2

lemma fiberDensity_exp_exit (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) :
    Real.exp (-(∑ j, orientW w j) * exitTime w (seedBary μ)) =
      1 / (1 + (∑ j, orientW w j) * exitRatio w (seedBary μ)) := by
  apply (eq_div_iff (ne_of_gt (fiberDensity_exit_domain w hw μ hμ).2)).mpr
  simpa only [fiberDensity_rho_exit w hw μ hμ] using
    fisher_rho_identity (∑ j, orientW w j) (exitTime w (seedBary μ))

lemma fiberDensity_flow_exit (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (i : Fin 4) :
    fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i =
      (seedBary μ i + orientW w i * exitRatio w (seedBary μ)) /
        (1 + (∑ j, orientW w j) * exitRatio w (seedBary μ)) := by
  simp only [fisherFlow, fiberDensity_rho_exit w hw μ hμ, fiberDensity_exp_exit w hw μ hμ]
  ring

lemma fiberDensity_flow_exit_nonneg (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (i : Fin 4) :
    0 ≤ fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i := by
  rw [fiberDensity_flow_exit w hw μ hμ]
  apply div_nonneg _ (fiberDensity_exit_domain w hw μ hμ).2.le
  by_cases hi : i = 0
  · subst i
    simpa [seedBary, orientW] using mul_nonneg (hw 0).le (fiberDensity_exit_domain w hw μ hμ).1
  · have hb := (le_div_iff₀ (hw i)).mp (fiberDensity_ratio_le w (seedBary μ) i hi)
    rw [orientW, if_neg hi]
    nlinarith

lemma fiberDensity_flow_exit_zero (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (i : Fin 4) (hi : i ≠ 0) :
    fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i = 0 ↔
      ∀ j, j ≠ 0 → seedBary μ i / w i ≤ seedBary μ j / w j := by
  rw [fiberDensity_flow_exit w hw μ hμ, div_eq_zero_iff]
  simp only [ne_of_gt (fiberDensity_exit_domain w hw μ hμ).2, or_false]
  rw [← fiberDensity_ratio_eq_iff w (seedBary μ) i hi,
    div_eq_iff (ne_of_gt (hw i)), orientW, if_neg hi]
  constructor <;> intro h <;> nlinarith

lemma fiberDensity_exit_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (μ : Fin 2 → ℝ) :
    bary y (exitPoint y w μ) = fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) := by
  funext i
  exact fisher_bary_combination y hy _
    ((fisherFlow_solution (orientW w) (seedBary μ)).2.2 (fiberDensity_seed_sum μ) _) i

theorem seed_exit (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (μ : Fin 2 → ℝ) (h0 : 0 < μ 0) (h1 : 0 < μ 1)
    (h2 : μ 0 + μ 1 < 1) :
    0 < exitTime w (seedBary μ) ∧
      (∀ t, 0 < t → t < exitTime w (seedBary μ) → ∀ i, 0 < fisherFlow (orientW w) (seedBary μ) t i) ∧
      ∀ i, (fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i = 0 ↔
        i ≠ 0 ∧ ∀ j, j ≠ 0 → seedBary μ i / w i ≤ seedBary μ j / w j) := by
  have hμ : μ ∈ paramTriangle := ⟨h0.le,h1.le,h2.le⟩
  let S := ∑ j, orientW w j
  let r := exitRatio w (seedBary μ)
  let T := exitTime w (seedBary μ)
  have hr : 0 < r := by
    apply lt_min (div_pos h0 (hw 1))
    exact lt_min (div_pos h1 (hw 2)) (div_pos (by change 0 < 1-μ 0-μ 1; linarith) (hw 3))
  have hT : rho S T = r := fiberDensity_rho_exit w hw μ hμ
  have hzero : rho S 0 = 0 := by simp [rho]
  have hTpos : 0 < T := (fisher_rho_strictMono S).lt_iff_lt.mp (by rw [hzero,hT]; exact hr)
  have hsource (t : ℝ) (ht : 0 < t) : 0 < fisherFlow (orientW w) (seedBary μ) t 0 := by
    have hp : 0 < rho S t := by rw [← hzero]; exact fisher_rho_strictMono S ht
    change 0 < Real.exp (-S*t) * (0 + w 0 * rho S t)
    exact mul_pos (Real.exp_pos _) (by simpa using mul_pos (hw 0) hp)
  refine ⟨hTpos, ?_, ?_⟩
  · intro t ht hlt i
    by_cases hi : i = 0
    · subst i
      exact hsource t ht
    · have ht' : rho S t < r := by rw [← hT]; exact fisher_rho_strictMono S hlt
      have hh : rho S t * w i < seedBary μ i :=
        (lt_div_iff₀ (hw i)).mp (ht'.trans_le (fiberDensity_ratio_le w (seedBary μ) i hi))
      unfold fisherFlow
      apply mul_pos (Real.exp_pos _)
      change 0 < seedBary μ i + orientW w i * rho S t
      rw [orientW, if_neg hi]
      nlinarith
  · intro i
    by_cases hi : i = 0
    · subst i
      have hp := hsource T hTpos
      exact ⟨fun hz => ((ne_of_gt hp) hz).elim, fun h => (h.1 rfl).elim⟩
    · simpa [hi] using fiberDensity_flow_exit_zero w hw μ hμ i hi

theorem exitPoint_mem_sinkFace_iff (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (i : Fin 4) (hi : i ≠ 0) :
    exitPoint y w μ ∈ sinkFace y i ↔ sectionPoint y 0 μ ∈ catchment y w i := by
  have hn := fiberDensity_seed_nonneg μ hμ
  simp only [sinkFace, Set.mem_setOf_eq, fiberDensity_exit_bary y hy,
    fiberDensity_flow_exit_nonneg w hw μ hμ, implies_true, true_and,
    fiberDensity_flow_exit_zero w hw μ hμ i hi, catchment, seedBary_eq_bary y hy μ, hn]

end Laminar
