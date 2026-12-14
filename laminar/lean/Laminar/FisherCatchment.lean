/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherGeometry

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_bary_vertex (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (i j : Fin 4) :
    bary y (y j) i = if i = j then 1 else 0 := by
  rw [fisher_bary_cramer]
  change Matrix.cramer (homog y).transpose ((homog y) j) i / _ = _
  rw [Matrix.cramer_transpose_row_self]
  by_cases h : i = j <;> simp [Pi.single_apply, h, hy]

lemma fisher_sinkWeight_pos (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) : 0 < sinkWeight w := by
  dsimp [sinkWeight]
  linarith [hw 1, hw 2, hw 3]

lemma fisher_catchPoint_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 4) :
    bary y (catchPoint y w) i = if i = 0 then 0 else w i / sinkWeight w := by
  let c : Fin 4 → ℝ := fun j => if j = 0 then 0 else w j / sinkWeight w
  have hc : ∑ j, c j = 1 := by
    have hn := ne_of_gt (fisher_sinkWeight_pos w hw)
    simp only [sinkWeight] at hn
    simp [c, Fin.sum_univ_succ, ← add_div, sinkWeight, ← add_assoc, hn]
  have hp : ∑ j, c j • y j = catchPoint y w := by
    simp [c, Fin.sum_univ_succ, catchPoint, add_assoc]
  rw [← hp, fisher_bary_combination y hy c hc]

lemma fisher_catchment_convex (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (i : Fin 4) : Convex ℝ (catchment y w i) := by
  intro x hx z hz u v hu hv huv
  constructor
  · intro j
    rw [fisher_bary_mix y hy x z u v huv]
    exact add_nonneg (mul_nonneg hu (hx.1 j)) (mul_nonneg hv (hz.1 j))
  · intro j hj
    simp only [fisher_bary_mix y hy x z u v huv, add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j hj) hu)
      (mul_le_mul_of_nonneg_left (hz.2 j hj) hv)

lemma fisher_catchment_vertex (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin 4) (hij : i ≠ j) :
    y j ∈ catchment y w i := by
  constructor
  · intro k
    rw [fisher_bary_vertex y hy]
    split_ifs <;> positivity
  · intro k hk
    rw [fisher_bary_vertex y hy, fisher_bary_vertex y hy, if_neg hij, zero_div]
    apply div_nonneg _ (hw k).le
    split_ifs <;> positivity

lemma fisher_catchment_point (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 4) (hi : i ≠ 0) :
    catchPoint y w ∈ catchment y w i := by
  constructor
  · intro j
    rw [fisher_catchPoint_bary y hy w hw]
    split_ifs
    · exact le_rfl
    · exact (div_pos (hw j) (fisher_sinkWeight_pos w hw)).le
  · intro j hj
    rw [fisher_catchPoint_bary y hy w hw, fisher_catchPoint_bary y hy w hw,
      if_neg hi, if_neg hj]
    have h1 : w i / sinkWeight w / w i = 1 / sinkWeight w := by field_simp [ne_of_gt (hw i), ne_of_gt (hw j)]
    have h2 : w j / sinkWeight w / w j = 1 / sinkWeight w := by field_simp [ne_of_gt (hw i), ne_of_gt (hw j)]
    rw [h1, h2]

lemma fisher_sum_four {E : Type*} [AddCommMonoid E] (f : Fin 4 → E)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f 0 + f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [Fin.sum_univ_succ] <;> abel

theorem catchment_eq_hull (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    catchment y w i = convexHull ℝ {y 0, catchPoint y w, y j, y k} := by
  apply Set.Subset.antisymm
  · intro x hx
    let r := bary y x i / w i
    have hr : 0 ≤ r := div_nonneg (hx.1 i) (hw i).le
    have hW := fisher_sinkWeight_pos w hw
    have hri : r * w i = bary y x i := div_mul_cancel₀ _ (ne_of_gt (hw i))
    have hnon (l) (hl : l ≠ 0) : 0 ≤ bary y x l - w l * r := by
      have hh := (le_div_iff₀ (hw l)).mp (hx.2 l hl)
      dsimp [r]
      nlinarith
    have hsum := fisher_bary_sum y hy x
    rw [fisher_sum_four _ i j k hi hj hk hij hik hjk] at hsum
    have hw_sum : sinkWeight w = w i + w j + w k := by
      have hh := fisher_sum_four w i j k hi hj hk hij hik hjk
      simp [Fin.sum_univ_succ] at hh
      dsimp [sinkWeight]
      linarith
    have hq : catchPoint y w = (w i / sinkWeight w) • y i +
        (w j / sinkWeight w) • y j + (w k / sinkWeight w) • y k := by
      have hh := fisher_sum_four (fun l => (w l / sinkWeight w) • y l) i j k hi hj hk hij hik hjk
      simp [Fin.sum_univ_succ] at hh
      unfold catchPoint
      simpa [add_assoc] using hh
    let cs : Fin 4 → ℝ := ![bary y x 0, sinkWeight w * r, bary y x j - w j * r, bary y x k - w k * r]
    let vs : Fin 4 → Fin 3 → ℝ := ![y 0, catchPoint y w, y j, y k]
    apply mem_convexHull_of_exists_fintype cs vs
    · intro l
      fin_cases l
      · exact hx.1 0
      · exact mul_nonneg hW.le hr
      · exact hnon j hj
      · exact hnon k hk
    · simp [cs, Fin.sum_univ_succ]
      rw [hw_sum]
      linarith
    · intro l
      fin_cases l <;> simp [vs]
    · calc
        _ = ∑ l, bary y x l • y l := by
          rw [fisher_sum_four (fun l => bary y x l • y l) i j k hi hj hk hij hik hjk]
          simp [cs, vs, Fin.sum_univ_succ, hq]
          ext m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hW, ne_of_gt (hw i)]
          dsimp [r]
          field_simp [ne_of_gt (hw i)]
          <;> ring
        _ = x := fisher_bary_reconstruct y hy x
  · apply convexHull_min _ (fisher_catchment_convex y hy w i)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fisher_catchment_vertex y hy w hw i 0 hi
    · exact fisher_catchment_point y hy w hw i hi
    · exact fisher_catchment_vertex y hy w hw i j hij
    · exact fisher_catchment_vertex y hy w hw i k hik

end Laminar
