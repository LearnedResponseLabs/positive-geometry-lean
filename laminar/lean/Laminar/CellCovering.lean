/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellAvoidance
import Laminar.CellCounting
noncomputable section
open scoped Matrix
namespace Laminar
variable {k : ℕ}

lemma hull_weights (X : Config (k+2) k) {y : Fin k → ℝ} (hy : y ∈ hull X) :
    ∃ w : Fin (k+2) → ℝ, (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 ∧ ∑ m, w m • X m = y := by
  classical
  refine convexHull_min (t := {y | ∃ w : Fin (k+2) → ℝ, (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 ∧
    ∑ m, w m • X m = y}) ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun m => if m = i then 1 else 0, ?_, ?_, ?_⟩
    · intro m; dsimp only; split_ifs <;> norm_num
    · simp
    · simp
  · rintro x ⟨w, hw, hw1, hwx⟩ y ⟨v, hv, hv1, hvy⟩ a b ha hb hab
    refine ⟨fun m => a * w m + b * v m, fun m => add_nonneg (mul_nonneg ha (hw m))
      (mul_nonneg hb (hv m)), ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv1, hab]
    · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwx, hvy]

lemma weighted_mem_child (X : Config (k+2) k) (w : Fin (k+2) → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hw1 : ∑ m, w m = 1) {a : Fin (k+2)} (ha : w a = 0) :
    ∑ m, w m • X m ∈ convexHull ℝ (X '' {m | m ≠ a}) := by
  classical
  have hs : ∑ m ∈ Finset.univ.erase a, w m = 1 := by
    rw [Finset.sum_erase _ ha, hw1]
  have hx : ∑ m ∈ Finset.univ.erase a, w m • X m = ∑ m, w m • X m :=
    Finset.sum_erase _ (by rw [ha, zero_smul])
  rw [← hx]
  apply (convex_convexHull ℝ _).sum_mem (fun m _ => hw m) hs
  intro m hm
  exact subset_convexHull ℝ _ ⟨m, (Finset.mem_erase.mp hm).1, rfl⟩

/-- Shifting weights until one of two positive coordinates vanishes covers the hull. -/
lemma covers_of_two_positive (X : Config (k+2) k) {i j : Fin (k+2)} (hij : i ≠ j)
    (c : Fin (k+2) → ℝ) (hc0 : ∑ m, c m = 0) (hcX : ∑ m, c m • X m = 0)
    (hi : 0 < c i) (hj : 0 < c j) (hrest : ∀ m, m ≠ i → m ≠ j → c m ≤ 0) :
    hull X = convexHull ℝ (X '' {m | m ≠ j}) ∪ convexHull ℝ (X '' {m | m ≠ i}) := by
  classical
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨w, hw, hw1, hwy⟩ := hull_weights X hy
    let t := min (w i / c i) (w j / c j)
    let v := fun m => w m - t * c m
    have ht : 0 ≤ t := le_min (div_nonneg (hw i) hi.le) (div_nonneg (hw j) hj.le)
    have hv (m) : 0 ≤ v m := by
      change 0 ≤ w m - t * c m
      apply sub_nonneg.mpr
      by_cases hmi : m = i
      · subst m
        exact (le_div_iff₀ hi).mp (min_le_left _ _)
      by_cases hmj : m = j
      · subst m
        exact (le_div_iff₀ hj).mp (min_le_right _ _)
      exact (mul_nonpos_of_nonneg_of_nonpos ht (hrest m hmi hmj)).trans (hw m)
    have hv1 : ∑ m, v m = 1 := by
      simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum, hc0, hw1]
    have hvy : ∑ m, v m • X m = y := by
      simp [v, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hcX, hwy]
    rw [← hvy]
    rcases le_total (w i / c i) (w j / c j) with h | h
    · right
      apply weighted_mem_child X v hv hv1
      dsimp [v,t]
      rw [min_eq_left h, div_mul_cancel₀ _ hi.ne', sub_self]
    · left
      apply weighted_mem_child X v hv hv1
      dsimp [v,t]
      rw [min_eq_right h, div_mul_cancel₀ _ hj.ne', sub_self]
  · apply Set.union_subset
    all_goals apply convexHull_mono; rintro _ ⟨m, _, rfl⟩; exact ⟨m, rfl⟩

lemma midpoint_not_child (X : Config (k+2) k) {a b m : Fin (k+2)}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) (hs : SplitPair X hbm) :
    AffineMap.lineMap (X a) (X b) (1/2 : ℝ) ∉ convexHull ℝ (X '' {r | r ≠ b}) := by
  obtain ⟨f, hf⟩ := sideForm_affineMap X hbm
  have hfa : f (X a) = 0 := by rw [hf]; exact sideForm_other_label X hbm hab ham
  let g := f (X m) • f
  have hnon : convexHull ℝ (X '' {r | r ≠ b}) ⊆ g ⁻¹' Set.Ici 0 := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrm : r = m
    · subst r
      change 0 ≤ f (X m) * f (X m)
      exact mul_self_nonneg _
    · have hfr : f (X r) = 0 := by rw [hf]; exact sideForm_other_label X hbm hr hrm
      simp [g, hfr]
  intro hy
  have hn := hnon hy
  change 0 ≤ f (X m) * f (AffineMap.lineMap (X a) (X b) (1/2 : ℝ)) at hn
  rw [f.apply_lineMap, hfa] at hn
  have hs' : f (X b) * f (X m) < 0 := by simpa only [hf, SplitPair] using hs
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add, sub_zero, add_zero] at hn
  nlinarith

lemma covers_forces_side (X : Config (k+2) k) (hgp : GeneralPosition X)
    {i j : Fin (k+2)} (hij : i ≠ j) (S : Finset (Fin (k+2)))
    (hi : i ∈ S) (hj : j ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < cellCircuit X a * cellCircuit X b)
    (hcover : hull X = convexHull ℝ (X '' {m | m ≠ j}) ∪ convexHull ℝ (X '' {m | m ≠ i})) :
    {i,j} = S := by
  classical
  have hsub : ({i,j} : Finset _) ⊆ S := by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi,hj]
  apply Finset.Subset.antisymm hsub
  by_contra h
  obtain ⟨m, hm, hmp⟩ := Finset.not_subset.mp h
  have hmij : m ≠ i ∧ m ≠ j := by simpa using hmp
  have hmi := hmij.1
  have hmj := hmij.2
  have hy : AffineMap.lineMap (X i) (X j) (1/2 : ℝ) ∈ hull X := by
    apply (convex_convexHull ℝ (Set.range X)).lineMap_mem
      (subset_convexHull ℝ (Set.range X) ⟨i,rfl⟩)
      (subset_convexHull ℝ (Set.range X) ⟨j,rfl⟩) <;> norm_num
  rw [hcover] at hy
  rcases hy with hy | hy
  · exact midpoint_not_child X hij hmi.symm hmj.symm
      ((splitPair_iff X hgp hmj.symm).mpr (hS j hj m hm hmj.symm)) hy
  · have he : AffineMap.lineMap (X i) (X j) (1/2 : ℝ) =
        AffineMap.lineMap (X j) (X i) (1/2 : ℝ) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [he] at hy
    exact midpoint_not_child X hij.symm hmj.symm hmi.symm
      ((splitPair_iff X hgp hmi.symm).mpr (hS i hi m hm hmi.symm)) hy

theorem split_covers_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j)
    (hs : SplitPair X hij) :
    hull X = convexHull ℝ (X '' {m | m ≠ j}) ∪ convexHull ℝ (X '' {m | m ≠ i}) ↔
      ({i, j} = posSide X ∨ {i, j} = negSide X) := by
  classical
  constructor
  · intro hc
    rcases mul_pos_iff.mp ((splitPair_iff X hgp hij).mp hs) with h | h
    · left
      apply covers_forces_side X hgp hij (posSide X) (by simpa [posSide] using h.1)
        (by simpa [posSide] using h.2) ?_ hc
      intro a ha b hb _
      exact mul_pos (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · right
      apply covers_forces_side X hgp hij (negSide X) (by simpa [negSide] using h.1)
        (by simpa [negSide] using h.2) ?_ hc
      intro a ha b hb _
      exact mul_pos_of_neg_of_neg (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro hc
    obtain ⟨hc0,hcX⟩ := circuit_relation X id
    change ∑ m, cellCircuit X m = 0 at hc0
    change ∑ m, cellCircuit X m • X m = 0 at hcX
    rcases hc with hc | hc
    · have hi : 0 < cellCircuit X i := by
        have : i ∈ posSide X := hc ▸ (by simp)
        exact (Finset.mem_filter.mp this).2
      have hj : 0 < cellCircuit X j := by
        have : j ∈ posSide X := hc ▸ (by simp)
        exact (Finset.mem_filter.mp this).2
      apply covers_of_two_positive X hij (cellCircuit X) hc0 hcX hi hj
      intro m hmi hmj
      have : m ∉ posSide X := by rw [← hc]; simp [hmi,hmj]
      simpa [posSide] using this
    · have hi : cellCircuit X i < 0 := by
        have : i ∈ negSide X := hc ▸ (by simp)
        exact (Finset.mem_filter.mp this).2
      have hj : cellCircuit X j < 0 := by
        have : j ∈ negSide X := hc ▸ (by simp)
        exact (Finset.mem_filter.mp this).2
      apply covers_of_two_positive X hij (fun m => -cellCircuit X m)
        (by simp [hc0]) (by simp [neg_smul, Finset.sum_neg_distrib, hcX])
        (neg_pos.mpr hi) (neg_pos.mpr hj)
      intro m hmi hmj
      have : m ∉ negSide X := by rw [← hc]; simp [hmi,hmj]
      simpa [negSide] using this
end Laminar
