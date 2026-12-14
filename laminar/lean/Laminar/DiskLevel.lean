/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskDefs

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma diskLevel_convex (X : Config n 3) (T : Finset (Fin n)) (c : Fin n → Bool) :
    Convex ℝ (tileLevel X T c) := by
  rintro x ⟨w, hw, hw1, hwc, rfl⟩ y ⟨v, hv, hv1, hvc, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * w i + b * v i, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact add_nonneg (mul_nonneg ha (hw i hi)) (mul_nonneg hb (hv i hi))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv1, mul_one, hab]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwc, hvc]
    nlinarith
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma disk_midpoint_level (X : Config n 3) {T : Finset (Fin n)} {c : Fin n → Bool}
    {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hca : c a = true) (hcb : c b = false) :
    midpoint ℝ (X a) (X b) ∈ tileLevel X T c := by
  classical
  have hab : a ≠ b := by intro he; rw [he, hcb] at hca; contradiction
  refine ⟨fun i => (if i = a then (1 / 2 : ℝ) else 0) + (if i = b then 1 / 2 else 0), ?_, ?_, ?_, ?_⟩
  · intro i hi
    positivity
  · simp [Finset.sum_add_distrib, ha, hb]
    <;> norm_num
  · simp [Finset.sum_add_distrib, ha, hb, hca, hcb]
  · simp [add_smul, Finset.sum_add_distrib, ha, hb, midpoint_eq_smul_add]

/-- The level-set hull identity also holds on arbitrary finite faces. -/
lemma diskLevel_hull (X : Config n 3) (T : Finset (Fin n)) (c : Fin n → Bool) :
    tileLevel X T c = convexHull ℝ (mixedMidpoints X T c) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨w, hw, hw1, hwc, rfl⟩
    let P := T.filter fun a => c a = true
    let N := T.filter fun a => c a = false
    have hPsum : ∑ a ∈ P, w a = 1 / 2 := hwc
    have hNsum : ∑ b ∈ N, w b = 1 / 2 := by
      have hh := Finset.sum_filter_add_sum_filter_not T (fun a => c a = true) w
      simp only [Bool.not_eq_true] at hh
      change (∑ a ∈ P, w a) + (∑ b ∈ N, w b) = _ at hh
      linarith
    let m : Fin n × Fin n → ℝ := fun ab => 4 * w ab.1 * w ab.2
    let q : Fin n × Fin n → Fin 3 → ℝ := fun ab => midpoint ℝ (X ab.1) (X ab.2)
    have hm : ∀ ab ∈ P ×ˢ N, 0 ≤ m ab := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact mul_nonneg (mul_nonneg (by norm_num) (hw a (Finset.mem_filter.mp ha).1))
        (hw b (Finset.mem_filter.mp hb).1)
    have hm1 : ∑ ab ∈ P ×ˢ N, m ab = 1 := by
      simp only [m, Finset.sum_product, ← Finset.mul_sum, hNsum, ← Finset.sum_mul, hPsum]
      norm_num
    have hq : ∀ ab ∈ P ×ˢ N, q ab ∈ convexHull ℝ (mixedMidpoints X T c) := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact subset_convexHull ℝ _ ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, rfl⟩
    have he : (∑ ab ∈ P ×ˢ N, m ab • q ab) = ∑ a ∈ T, w a • X a := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product]
      have term (a b : Fin n) : m (a,b) * q (a,b) j =
          (2 * w a * X a j) * w b + (2 * w a) * (w b * X b j) := by
        simp [m, q, midpoint_eq_smul_add]
        <;> ring
      simp_rw [term, Finset.sum_add_distrib, ← Finset.mul_sum, hNsum,
        ← Finset.sum_mul]
      rw [show (∑ a ∈ P, 2 * w a) = 1 by rw [← Finset.mul_sum, hPsum]; norm_num]
      simp only [one_mul]
      have hh := Finset.sum_filter_add_sum_filter_not T (fun a => c a = true) (fun a => w a * X a j)
      simp only [Bool.not_eq_true] at hh
      change (∑ a ∈ P, w a * X a j) + (∑ b ∈ N, w b * X b j) = _ at hh
      rw [← hh]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [← he]
    exact (convex_convexHull ℝ _).sum_mem hm hm1 hq
  · apply convexHull_min _ (diskLevel_convex X T c)
    rintro q ⟨a,ha,b,hb,hca,hcb,rfl⟩
    exact disk_midpoint_level X ha hb hca hcb

end Laminar
