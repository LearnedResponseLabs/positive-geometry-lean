/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionAffine

noncomputable section
open scoped BigOperators
namespace Laminar
variable {n k : ℕ}

lemma section_map_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (v : ι → Fin k → ℝ) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    h (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * h (v i) := by
  have hh := s.map_affineCombination v w hw h
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Function.comp_apply, smul_eq_mul] using hh

lemma planeSection_convex (X : Config n k) (S : Finset (Fin n))
    (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Convex ℝ (planeSection X S h) := by
  exact (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage h)

lemma section_sum_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) {M : Type*} [AddCommMonoid M] (v : ι → M) :
    (∑ i ∈ Finset.univ.filter (fun i => 0 < f i), v i) +
      (∑ i ∈ Finset.univ.filter (fun i => f i < 0), v i) = ∑ i, v i := by
  have he : Finset.univ.filter (fun i => f i < 0) =
      Finset.univ.filter (fun i => ¬ 0 < f i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨not_lt_of_ge ∘ le_of_lt, fun hi => lt_of_le_of_ne (le_of_not_gt hi) (hf i)⟩
  rw [he]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Algebraic crossing decomposition of a finite convex combination on a plane. -/
lemma section_sum_crossings {ι : Type*} [Fintype ι]
    (v : ι → Fin k → ℝ) (w : ι → ℝ) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hz : ∀ i, h (v i) ≠ 0) (hzero : ∑ i, w i * h (v i) = 0) :
    (∑ i, w i • v i) ∈ convexHull ℝ
      {q | ∃ a b, 0 < h (v a) ∧ h (v b) < 0 ∧ q = crossPt h (v a) (v b)} := by
  classical
  let P := Finset.univ.filter (fun i => 0 < h (v i))
  let N := Finset.univ.filter (fun i => h (v i) < 0)
  let W := ∑ i ∈ P, w i * h (v i)
  have hP : ∀ i ∈ P, 0 < h (v i) := by simp [P]
  have hN : ∀ i ∈ N, h (v i) < 0 := by simp [N]
  have hbalance : (∑ i ∈ N, w i * h (v i)) = -W := by
    have hp := section_sum_partition (fun i => h (v i)) hz (fun i => w i * h (v i))
    change W + (∑ i ∈ N, w i * h (v i)) = _ at hp
    linarith
  have hW : 0 < W := by
    have hnon : 0 ≤ W := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i) (hP i hi).le)
    by_contra hnot
    have hWeq : W = 0 := le_antisymm (le_of_not_gt hnot) hnon
    have hpzero : ∀ i ∈ P, w i * h (v i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw i) (hP i hi).le)).mp hWeq
    have hnzero : ∀ i ∈ N, w i * h (v i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i) (hN i hi).le)).mp
        (by rw [hbalance, hWeq, neg_zero])
    have hall : ∀ i, w i = 0 := by
      intro i
      rcases lt_or_gt_of_ne (hz i) with hi | hi
      · exact (mul_eq_zero.mp (hnzero i (by simp [N, hi]))).resolve_right (hz i)
      · exact (mul_eq_zero.mp (hpzero i (by simp [P, hi]))).resolve_right (hz i)
    simp [hall] at hw1
  have hmass : (∑ i ∈ P, w i) + (∑ i ∈ N, w i) = 1 := by
    rw [section_sum_partition (fun i => h (v i)) hz w, hw1]
  let c : ι × ι → ℝ := fun ab => w ab.1 * w ab.2 * (h (v ab.1) - h (v ab.2)) / W
  let z : ι × ι → Fin k → ℝ := fun ab => crossPt h (v ab.1) (v ab.2)
  have hc : ∀ ab ∈ P ×ˢ N, 0 ≤ c ab := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact div_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (by linarith [hP a ha, hN b hb])) hW.le
  have hc1 : ∑ ab ∈ P ×ˢ N, c ab = 1 := by
    simp only [c, Finset.sum_product]
    have hterm : ∀ a b, w a * w b * (h (v a) - h (v b)) / W =
        (w a * h (v a) / W) * w b - (w a / W) * (w b * h (v b)) := by
      intros; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hbalance, ← Finset.sum_mul, ← Finset.sum_div]
    change W / W * (∑ i ∈ N, w i) - ((∑ i ∈ P, w i) / W) * -W = 1
    field_simp
    nlinarith [hmass]
  have hzmem : ∀ ab ∈ P ×ˢ N, z ab ∈ convexHull ℝ
      {q | ∃ a b, 0 < h (v a) ∧ h (v b) < 0 ∧ q = crossPt h (v a) (v b)} := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact subset_convexHull ℝ _ ⟨a,b,hP a ha,hN b hb,rfl⟩
  have heq : (∑ ab ∈ P ×ˢ N, c ab • z ab) = ∑ i, w i • v i := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product]
    have hterm : ∀ a ∈ P, ∀ b ∈ N, c (a,b) * z (a,b) j =
        (w a * v a j / W) * (-(w b * h (v b))) +
          (w a * h (v a) / W) * (w b * v b j) := by
      intro a ha b hb
      have hab : h (v a) - h (v b) ≠ 0 := by linarith [hP a ha, hN b hb]
      dsimp [c,z,crossPt]
      field_simp
      <;> ring
    calc
      (∑ a ∈ P, ∑ b ∈ N, c (a,b) * z (a,b) j) =
          ∑ a ∈ P, ∑ b ∈ N, ((w a * v a j / W) * (-(w b * h (v b))) +
          (w a * h (v a) / W) * (w b * v b j)) := by
            apply Finset.sum_congr rfl; intro a ha
            apply Finset.sum_congr rfl; intro b hb
            exact hterm a ha b hb
      _ = (∑ a ∈ P, w a * v a j) + (∑ b ∈ N, w b * v b j) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
          hbalance, neg_neg, ← Finset.sum_mul, ← Finset.sum_div]
        change (∑ a ∈ P, w a * v a j) / W * W + W / W * (∑ b ∈ N, w b * v b j) = _
        field_simp
      _ = ∑ i, w i * v i j := section_sum_partition (fun i => h (v i)) hz _
  rw [← heq]
  exact (convex_convexHull ℝ _).sum_mem hc hc1 hzmem

/-- The section of the hull of finitely many points by a hyperplane through none of them is the hull of the crossings
of the segments joining points on opposite sides. -/
theorem planeSection_eq_convexHull_crossings (X : Config n k) (S : Finset (Fin n)) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ i ∈ S, h (X i) ≠ 0) :
    planeSection X S h =
      convexHull ℝ {q | ∃ a ∈ S, ∃ b ∈ S, 0 < h (X a) ∧ h (X b) < 0 ∧ q = crossPt h (X a) (X b)} := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hh⟩
    obtain ⟨ι, hi, w, v, hw, hw1, hv, hvx⟩ := mem_convexHull_iff_exists_fintype.mp hx
    letI := hi
    choose lab hlS hlv using hv
    have hzv : ∀ i, h (v i) ≠ 0 := by
      intro i
      rw [← hlv i]
      exact hz _ (hlS i)
    have hzero : ∑ i, w i * h (v i) = 0 := by
      rw [← section_map_sum Finset.univ w v h hw1, hvx, hh]
    rw [← hvx]
    apply convexHull_mono (s := {q | ∃ a b, 0 < h (v a) ∧ h (v b) < 0 ∧
      q = crossPt h (v a) (v b)}) ?_ (section_sum_crossings v w h hw hw1 hzv hzero)
    rintro q ⟨a,b,ha,hb,hq⟩
    exact ⟨lab a, hlS a, lab b, hlS b, by simpa [hlv] using ha,
      by simpa [hlv] using hb, by simpa [hlv] using hq⟩
  · apply convexHull_min _ (planeSection_convex X S h)
    rintro q ⟨a,ha,b,hb,hpa,hnb,rfl⟩
    refine ⟨?_, crossPt_zero h (X a) (X b) (by linarith)⟩
    exact (convex_convexHull ℝ (X '' (S : Set (Fin n)))).segment_subset
      (subset_convexHull ℝ _ ⟨a,ha,rfl⟩) (subset_convexHull ℝ _ ⟨b,hb,rfl⟩)
      (openSegment_subset_segment ℝ (X a) (X b) (crossPt_mem_openSegment h (X a) (X b) hpa hnb))

end Laminar
