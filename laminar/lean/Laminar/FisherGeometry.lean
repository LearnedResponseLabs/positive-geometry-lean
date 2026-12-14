/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherBary
import Laminar.FormsBasic

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_bary_mix (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (x z : Fin 3 → ℝ) (a b : ℝ) (hab : a + b = 1) (i : Fin 4) :
    bary y (a • x + b • z) i = a * bary y x i + b * bary y z i := by
  have hc : ∑ j, (a * bary y x j + b * bary y z j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      fisher_bary_sum y hy x, fisher_bary_sum y hy z, mul_one, mul_one, hab]
  have hp : (∑ j, (a * bary y x j + b * bary y z j) • y j) = a • x + b • z := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      fisher_bary_reconstruct y hy]
  rw [← hp]
  exact fisher_bary_combination y hy _ hc i

lemma fisher_bary_hull (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (x : Fin 3 → ℝ) : x ∈ convexHull ℝ (Set.range y) ↔ ∀ i, 0 ≤ bary y x i := by
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw, hs, he⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination s y w hs] at he
    let c : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
    have hc : ∑ i, c i = 1 := by simpa [c] using hs
    have hp : ∑ i, c i • y i = x := by simpa [c, ite_smul] using he
    intro i
    rw [← hp, fisher_bary_combination y hy c hc i]
    dsimp [c]
    split_ifs with hi
    · exact hw i hi
    · exact le_rfl
  · intro hx
    exact mem_convexHull_of_exists_fintype (bary y x) y hx (fisher_bary_sum y hy x)
      (fun i => Set.mem_range_self i) (fisher_bary_reconstruct y hy x)

theorem xstar_not_mem (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (hS : ∑ j, orientW w j ≠ 0) :
    ∑ i, (orientW w i / ∑ j, orientW w j) • y i ∉ convexHull ℝ (Set.range y) := by
  intro hm
  have hc : ∑ i, orientW w i / ∑ j, orientW w j = 1 := by
    rw [← Finset.sum_div, div_self hS]
  have hh := (fisher_bary_hull y hy _).mp hm
  simp only [fisher_bary_combination y hy _ hc] at hh
  rcases lt_or_gt_of_ne hS with hn | hp
  · have h := hh 0
    have : orientW w 0 / ∑ j, orientW w j < 0 :=
      div_neg_of_pos_of_neg (by simpa [orientW] using hw 0) hn
    linarith
  · have h := hh 1
    have : orientW w 1 / ∑ j, orientW w j < 0 :=
      div_neg_of_neg_of_pos (by simpa [orientW] using neg_neg_of_pos (hw 1)) hp
    linarith

lemma fisher_slack_combination (a : Fin 4 → Fin 3 → ℝ) (b c : Fin 4 → ℝ)
    (y : Fin 4 → Fin 3 → ℝ) (hc : ∑ i, c i = 1) (i : Fin 4) :
    slack a b i (∑ j, c j • y j) = ∑ j, c j * slack a b i (y j) := by
  simp only [slack, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]

lemma fisher_slack_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) (x : Fin 3 → ℝ) (i : Fin 4) :
    slack a b i x = slack a b i (y i) * bary y x i := by
  calc
    slack a b i x = ∑ j, bary y x j * slack a b i (y j) := by
      conv_lhs => rw [← fisher_bary_reconstruct y hy x]
      exact fisher_slack_combination a b _ y (fisher_bary_sum y hy x) i
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        rw [(hab i).2 j hji, mul_zero]
      · simp

/- The log algebra adapts `Laminar.tetrahedron_barrier` from an earlier Apache-2.0
formalization in the same project. Its scalar density
parameter is 1 / |det (homog y)| here; the geometric slack bridge is new. -/
theorem barrier_one_eq_log_simplexForm (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) :
    ∃ C : ℝ, ∀ x, (∀ i, 0 < bary y x i) →
      barrier a b (fun _ => 1) x = Real.log (simplexForm y x) + C := by
  refine ⟨Real.log |(homog y).det| - ∑ i, Real.log (slack a b i (y i)), ?_⟩
  intro x hx
  have hk : ∀ i, slack a b i (y i) ≠ 0 := fun i => ne_of_gt (hab i).1
  have hl : ∀ i, bary y x i ≠ 0 := fun i => ne_of_gt (hx i)
  have hp : (∏ i, bary y x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hl i)
  rw [simplexForm_eq_bary]
  change barrier a b (fun _ => 1) x = Real.log (1 / (|(homog y).det| * ∏ i, bary y x i)) + _
  simp only [barrier, one_mul, fisher_slack_bary y hy a b hab x,
    Real.log_mul (hk _) (hl _), Finset.sum_add_distrib,
    Real.log_div one_ne_zero (mul_ne_zero (abs_ne_zero.mpr hy) hp), Real.log_one,
    Real.log_mul (abs_ne_zero.mpr hy) hp, Real.log_prod (fun i _ => hl i)]
  ring

end Laminar
