/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar

/-! # Layer 6, batch 3: kernel-checked negative controls

Each control drops one hypothesis of the frozen statements and checks that the conclusion then fails.

* `B1` drops the balance: for the constant colouring the level set is empty, so it is not a disk.
* `G1` drops general position: four coincident points make one tile whose level set is a point.
* `S1` drops the stacking: two tiles of the moment curve, one with negative and one with positive third coordinate,
  have a disconnected level set.

The other controls of this batch (`G2`, `S2`, `R1`) are exact finite computations made outside this library. -/

namespace Laminar.Layer6cControls

open Laminar

/-- The closed unit disk of the plane is not empty and has two distinct points. -/
lemma closedBall_two_points :
    ∃ x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, x ≠ y := by
  refine ⟨⟨0, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
  intro h
  have := congrArg (fun z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => (z : EuclideanSpace ℝ (Fin 2)) 0) h
  simp at this

/-- **B1.** For the constant colouring the weights of a tile on the labels coloured `true` sum to `1`, never `1/2`:
the level set is empty and cannot be homeomorphic to the closed disk. -/
theorem B1 {n : ℕ} (X : Config n 3) (K : Finset (Finset (Fin n))) :
    levelDisk X K (fun _ => true) = ∅ ∧
      ¬ Nonempty (levelDisk X K (fun _ => true) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hE : levelDisk X K (fun _ => true) = ∅ := by
    ext x
    simp only [levelDisk, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
    rintro ⟨T, -, w, -, hw1, hwc, -⟩
    simp only [Finset.filter_true_of_mem, implies_true] at hwc
    linarith
  refine ⟨hE, ?_⟩
  rintro ⟨e⟩
  exact (Set.eq_empty_iff_forall_notMem.mp hE) _ (e.symm ⟨0, by simp⟩).2

/-- Four coincident points, one tile. -/
def coincident : Config 4 3 := fun _ => 0

/-- The colouring `true` on `0, 1`. -/
def twoOne (i : Fin 4) : Bool := decide (i ∈ ({0, 1} : Finset (Fin 4)))

/-- **G1.** Four coincident points satisfy every hypothesis of the frozen statements except general position, and
the level set is a point, which is not homeomorphic to the closed disk. -/
theorem G1 : Stacking coincident Finset.univ {Finset.univ} ∧ Balanced {Finset.univ} twoOne ∧
    ¬ GeneralPosition coincident ∧ levelDisk coincident {Finset.univ} twoOne = {0} ∧
    ¬ Nonempty (levelDisk coincident {Finset.univ} twoOne ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hL : levelDisk coincident {Finset.univ} twoOne = {0} := by
    ext x
    simp only [levelDisk, Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, -, -, -, rfl⟩
      simp [coincident]
    · rintro rfl
      refine ⟨fun i => if i = 0 ∨ i = 2 then 1 / 2 else 0, ?_, ?_, ?_, ?_⟩
      · intro i _; dsimp only; split_ifs <;> norm_num
      · simp [Fin.sum_univ_four]; norm_num
      · simp (config := {decide := true}) [twoOne, Finset.sum_filter, Fin.sum_univ_four]
      · simp [coincident]
  refine ⟨Stacking.simplex (by simp), by unfold Balanced; decide, ?_, hL, ?_⟩
  · intro hgp
    have h := (hgp Finset.univ (by simp)).injective
    have : (⟨0, by simp⟩ : (Finset.univ : Finset (Fin 4))) = ⟨1, by simp⟩ := h (by simp [coincident])
    simp at this
  · rintro ⟨e⟩
    obtain ⟨x, y, hxy⟩ := closedBall_two_points
    apply hxy
    apply e.symm.injective
    apply Subtype.ext
    have hx := (Set.ext_iff.mp hL _).mp (e.symm x).2
    have hy := (Set.ext_iff.mp hL _).mp (e.symm y).2
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]

/-- The parameters of the moment curve. -/
def tcoord : Fin 8 → ℝ
  | 0 => -4
  | 1 => -3
  | 2 => -2
  | 3 => -1
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4

/-- The moment curve at `t = -4, -3, -2, -1, 1, 2, 3, 4`. -/
def momentCurve : Config 8 3 := fun i j => tcoord i ^ (j.val + 1)

lemma momentCurve_two (i : Fin 8) : momentCurve i 2 = tcoord i ^ 3 := rfl

/-- Two tiles, the first with negative and the second with positive third coordinate. -/
def splitK : Finset (Finset (Fin 8)) := {{0, 1, 2, 3}, {4, 5, 6, 7}}

/-- The colouring `true` on `0, 1, 4, 5`. -/
def fourColour (i : Fin 8) : Bool := decide (i ∈ ({0, 1, 4, 5} : Finset (Fin 8)))

lemma moment_level_neg {x : Fin 3 → ℝ} (hx : x ∈ tileLevel momentCurve ({0, 1, 2, 3} : Finset (Fin 8)) fourColour) :
    x 2 < 0 := by
  obtain ⟨w, hw, hw1, -, rfl⟩ := hx
  have h1 : ∑ a ∈ ({0, 1, 2, 3} : Finset (Fin 8)), w a • momentCurve a = fun j => ∑ a ∈ ({0, 1, 2, 3} : Finset (Fin 8)), w a * momentCurve a j := by
    ext j; simp [Finset.sum_apply]
  rw [h1]
  have : ∑ a ∈ ({0, 1, 2, 3} : Finset (Fin 8)), w a * momentCurve a 2 ≤ ∑ a ∈ ({0, 1, 2, 3} : Finset (Fin 8)), w a * (-1) := by
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (hw a ha)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num [momentCurve_two, tcoord]
  rw [← Finset.sum_mul, hw1] at this
  linarith

lemma moment_level_pos {x : Fin 3 → ℝ} (hx : x ∈ tileLevel momentCurve ({4, 5, 6, 7} : Finset (Fin 8)) fourColour) :
    0 < x 2 := by
  obtain ⟨w, hw, hw1, -, rfl⟩ := hx
  have h1 : ∑ a ∈ ({4, 5, 6, 7} : Finset (Fin 8)), w a • momentCurve a = fun j => ∑ a ∈ ({4, 5, 6, 7} : Finset (Fin 8)), w a * momentCurve a j := by
    ext j; simp [Finset.sum_apply]
  rw [h1]
  have : ∑ a ∈ ({4, 5, 6, 7} : Finset (Fin 8)), w a * 1 ≤ ∑ a ∈ ({4, 5, 6, 7} : Finset (Fin 8)), w a * momentCurve a 2 := by
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (hw a ha)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num [momentCurve_two, tcoord]
  rw [← Finset.sum_mul, hw1] at this
  linarith

set_option maxRecDepth 10000 in
/-- **S1.** Without the stacking, two tiles on opposite sides of the plane `z = 0` have a disconnected level set. -/
theorem S1 : Balanced splitK fourColour ∧
    ¬ Nonempty (levelDisk momentCurve splitK fourColour ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨by unfold Balanced; decide, ?_⟩
  rintro ⟨e⟩
  haveI : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have hpre : IsPreconnected (levelDisk momentCurve splitK fourColour) := by
    have h1 : IsPreconnected (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      isPreconnected_univ
    have h2 := h1.image (fun z => ((e.symm z : levelDisk momentCurve splitK fourColour) : Fin 3 → ℝ))
      (continuous_subtype_val.comp e.symm.continuous).continuousOn
    have h3 : (fun z => ((e.symm z : levelDisk momentCurve splitK fourColour) : Fin 3 → ℝ)) '' Set.univ =
        levelDisk momentCurve splitK fourColour := by
      rw [Set.image_univ]
      have : Set.range (fun z => ((e.symm z : levelDisk momentCurve splitK fourColour) : Fin 3 → ℝ)) =
          Set.range (Subtype.val : levelDisk momentCurve splitK fourColour → Fin 3 → ℝ) :=
        (e.symm.surjective.range_comp (Subtype.val : levelDisk momentCurve splitK fourColour → Fin 3 → ℝ))
      rw [this, Subtype.range_coe]
    rwa [h3] at h2
  have hT1 : ({0, 1, 2, 3} : Finset (Fin 8)) ∈ splitK := by simp [splitK]
  have hT2 : ({4, 5, 6, 7} : Finset (Fin 8)) ∈ splitK := by simp [splitK]
  have hcover : levelDisk momentCurve splitK fourColour ⊆ {x | x 2 < 0} ∪ {x | 0 < x 2} := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hx
    simp only [splitK, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Or.inl (moment_level_neg hxT)
    · exact Or.inr (moment_level_pos hxT)
  have p1 : midpoint ℝ (momentCurve 0) (momentCurve 2) ∈ levelDisk momentCurve splitK fourColour :=
    tileLevel_subset_levelDisk momentCurve hT1 fourColour
      (disk_midpoint_level momentCurve (by simp) (by simp) (by decide) (by decide))
  have p2 : midpoint ℝ (momentCurve 4) (momentCurve 6) ∈ levelDisk momentCurve splitK fourColour :=
    tileLevel_subset_levelDisk momentCurve hT2 fourColour
      (disk_midpoint_level momentCurve (by simp) (by simp) (by decide) (by decide))
  have n1 : (midpoint ℝ (momentCurve 0) (momentCurve 2)) 2 < 0 := by
    simp [midpoint_eq_smul_add, momentCurve_two, tcoord]; norm_num
  have n2 : 0 < (midpoint ℝ (momentCurve 4) (momentCurve 6)) 2 := by
    simp [midpoint_eq_smul_add, momentCurve_two, tcoord]; norm_num
  have hU : IsOpen {x : Fin 3 → ℝ | x 2 < 0} := isOpen_lt (continuous_apply 2) continuous_const
  have hV : IsOpen {x : Fin 3 → ℝ | 0 < x 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hdis : Disjoint {x : Fin 3 → ℝ | x 2 < 0} {x : Fin 3 → ℝ | 0 < x 2} := by
    rw [Set.disjoint_left]; intro x h1 h2; exact lt_asymm (show x 2 < 0 from h1) (show 0 < x 2 from h2)
  have hsub := hpre.subset_left_of_subset_union hU hV hdis hcover ⟨_, p1, n1⟩
  have := hsub p2
  exact absurd this (not_lt.mpr n2.le)

end Laminar.Layer6cControls
