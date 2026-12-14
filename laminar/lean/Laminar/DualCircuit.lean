/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualBary
import Laminar.DualCapMeasure
import Laminar.FisherBary
import Laminar.FormsTriangulation

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

/-- The accepted barycentric hull criterion extends verbatim to every dimension. -/
lemma dual_bary_hull (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (x : Fin k → ℝ) : x ∈ convexHull ℝ (Set.range y) ↔ ∀ i, 0 ≤ bary y x i := by
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,w,hw,hs,he⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination s y w hs] at he
    let c : Fin (k+1) → ℝ := fun i => if i ∈ s then w i else 0
    have hc : ∑ i, c i = 1 := by simpa [c] using hs
    have hp : ∑ i, c i • y i = x := by simpa [c, ite_smul] using he
    intro i
    rw [← hp, fisher_bary_combination y hD c hc i]
    dsimp [c]
    split_ifs with hi
    · exact hw i hi
    · exact le_rfl
  · intro hx
    exact mem_convexHull_of_exists_fintype (bary y x) y hx (forms_bary_sum y x hD)
      (fun i => Set.mem_range_self i) (forms_bary_point y x hD)

lemma dual_bary_mix (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (x z : Fin k → ℝ) (a b : ℝ) (hab : a+b=1) (i : Fin (k+1)) :
    bary y (a • x + b • z) i = a * bary y x i + b * bary y z i := by
  have hc : ∑ j, (a * bary y x j + b * bary y z j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      fisher_bary_sum y hD x, fisher_bary_sum y hD z, mul_one, mul_one, hab]
  have hp : (∑ j, (a * bary y x j + b * bary y z j) • y j) = a • x + b • z := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      fisher_bary_reconstruct y hD x, fisher_bary_reconstruct y hD z]
  rw [← hp, fisher_bary_combination y hD _ hc i]

lemma dual_bary_vertex (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (i j : Fin (k+1)) : bary y (y j) i = if i=j then 1 else 0 := by
  rw [fisher_bary_cramer]
  change Matrix.cramer (homog y).transpose ((homog y) j) i / _ = _
  rw [Matrix.cramer_transpose_row_self]
  by_cases h : i=j <;> simp [Pi.single_apply,h,hD]

/-- General position and genericity turn a closed-simplex membership into an interior membership. -/
lemma dual_omit_interior (X : Config (k+2) k) (hgp : GeneralPosition X)
    (x : Fin k → ℝ) (hgen : Generic X x) (a : Fin (k+2))
    (hx : x ∈ convexHull ℝ (Set.range (X ∘ a.succAbove))) :
    x ∈ interior (convexHull ℝ (Set.range (X ∘ a.succAbove))) := by
  have hD : (homog (X ∘ a.succAbove)).det ≠ 0 :=
    (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _ (Fin.succAbove_right_injective)
  apply dual_simplex_interior _ _ hD
  have hb := (dual_bary_hull _ hD x).mp hx
  intro i
  have hn : bary (X ∘ a.succAbove) x i ≠ 0 :=
    div_ne_zero (forms_generic_update X x hgen _ (Fin.succAbove_right_injective) i) hD
  exact lt_of_le_of_ne (hb i) (Ne.symm hn)

/-- Circuit coefficients give the barycentric coordinates of an omitted point. -/
lemma dual_omitted_bary (X : Config (k+2) k) (c : Fin (k+2) → ℝ)
    (hc0 : ∑ i, c i = 0) (hcX : ∑ i, c i • X i = 0)
    (a : Fin (k+2)) (hca : c a ≠ 0) (hD : (homog (X ∘ a.succAbove)).det ≠ 0)
    (j : Fin (k+1)) : bary (X ∘ a.succAbove) (X a) j = -c (a.succAbove j) / c a := by
  have hsum : ∑ i : Fin (k+1), c (a.succAbove i) = -c a := by
    rw [Fin.sum_univ_succAbove c a] at hc0
    linarith
  have hp : ∑ i : Fin (k+1), c (a.succAbove i) • X (a.succAbove i) = -c a • X a := by
    rw [Fin.sum_univ_succAbove (fun i => c i • X i) a] at hcX
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_right hcX
  let w : Fin (k+1) → ℝ := fun i => -c (a.succAbove i) / c a
  have hw : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_neg_distrib, hsum, neg_neg]
    exact div_self hca
  have hpoint : ∑ i, w i • (X ∘ a.succAbove) i = X a := by
    ext t
    have hpt := congrFun hp t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
    simp only [w, Function.comp_apply, div_eq_mul_inv]
    calc
      _ = -(c a)⁻¹ * (∑ i, c (a.succAbove i) * X (a.succAbove i) t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hpt]; field_simp
  rw [← hpoint, fisher_bary_combination _ hD w hw j]

end Laminar
