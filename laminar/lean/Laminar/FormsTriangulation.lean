/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsFlip
import Laminar.CellCovering
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_omit_exists (X : Config (k + 2) k) (c : Fin (k + 2) → ℝ)
    (hc0 : ∑ m, c m = 0) (hcX : ∑ m, c m • X m = 0)
    (hc : ∃ i, 0 < c i) (x : Fin k → ℝ) (hx : x ∈ hull X) :
    ∃ j, 0 < c j ∧ x ∈ convexHull ℝ (X '' {m | m ≠ j}) := by
  classical
  obtain ⟨w, hw, hw1, hwx⟩ := hull_weights X hx
  let S := Finset.univ.filter fun m => 0 < c m
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun m => w m / c m) hS
  have hcj : 0 < c j := (Finset.mem_filter.mp hj).2
  let t := w j / c j
  have ht : 0 ≤ t := div_nonneg (hw j) hcj.le
  let v := fun m => w m - t * c m
  have hv (m) : 0 ≤ v m := by
    apply sub_nonneg.mpr
    by_cases hm : 0 < c m
    · exact (le_div_iff₀ hm).mp (hmin m (by simp [S, hm]))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hm)).trans (hw m)
  have hv1 : ∑ m, v m = 1 := by
    simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum, hc0, hw1]
  have hvx : ∑ m, v m • X m = x := by
    simp [v, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hcX, hwx]
  refine ⟨j, hcj, ?_⟩
  rw [← hvx]
  apply weighted_mem_child X v hv hv1
  dsimp [v, t]
  rw [div_mul_cancel₀ _ hcj.ne', sub_self]

lemma forms_split_no_overlap (X : Config (k + 2) k) (x : Fin k → ℝ) (hx : Generic X x)
    {i j : Fin (k + 2)} (hij : i ≠ j) (hs : SplitPair X hij)
    (hi : x ∈ convexHull ℝ (X '' {m | m ≠ i}))
    (hj : x ∈ convexHull ℝ (X '' {m | m ≠ j})) : False := by
  obtain ⟨f, hf⟩ := sideForm_affineMap X hij
  have hs' : f (X i) * f (X j) < 0 := by simpa only [hf, SplitPair] using hs
  let g := f (X j) • f
  have hp : convexHull ℝ (X '' {m | m ≠ i}) ⊆ g ⁻¹' Set.Ici 0 := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
    rintro _ ⟨m, hm, rfl⟩
    by_cases hmj : m = j
    · subst m; change 0 ≤ f (X j) * f (X j); exact mul_self_nonneg _
    · have hz : f (X m) = 0 := by rw [hf]; exact sideForm_other_label X hij hm hmj
      change 0 ≤ f (X j) * f (X m)
      simp [hz]
  have hn : convexHull ℝ (X '' {m | m ≠ j}) ⊆ g ⁻¹' Set.Iic 0 := by
    apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g)
    rintro _ ⟨m, hm, rfl⟩
    by_cases hmi : m = i
    · subst m; change f (X j) * f (X i) ≤ 0; nlinarith
    · have hz : f (X m) = 0 := by rw [hf]; exact sideForm_other_label X hij hmi hm
      change f (X j) * f (X m) ≤ 0
      simp [hz]
  have hz : f (X j) * f x = 0 := le_antisymm (hn hj) (hp hi)
  have hb : f (X j) ≠ 0 := by intro hb; simp [hb] at hs'
  have hfx : f x = 0 := (mul_eq_zero.mp hz).resolve_left hb
  have hgeneric : sideForm X hij x ≠ 0 :=
    hx (othersOf hij) ((Finset.univ \ {i, j}).orderEmbOfFin (card_others hij)).injective
  exact hgeneric ((hf x).symm.trans hfx)

theorem circuit_triangulation (X : Config (k + 2) k) (hgp : GeneralPosition X) (x : Fin k → ℝ) (hx : Generic X x)
    (hxX : x ∈ hull X) :
    (∃! j, j ∈ posSide X ∧ x ∈ convexHull ℝ (X '' {m | m ≠ j})) ∧
      ∃! j, j ∈ negSide X ∧ x ∈ convexHull ℝ (X '' {m | m ≠ j}) := by
  obtain ⟨hc0, hcX⟩ := circuit_relation X id
  change ∑ m, cellCircuit X m = 0 at hc0
  change ∑ m, cellCircuit X m • X m = 0 at hcX
  obtain ⟨p, hp⟩ := posSide_nonempty X hgp
  obtain ⟨n, hn⟩ := negSide_nonempty X hgp
  obtain ⟨i, hi, hix⟩ := forms_omit_exists X (cellCircuit X) hc0 hcX
    ⟨p, (Finset.mem_filter.mp hp).2⟩ x hxX
  obtain ⟨j, hj, hjx⟩ := forms_omit_exists X (fun m => -cellCircuit X m)
    (by simp [hc0]) (by simp [neg_smul, Finset.sum_neg_distrib, hcX])
    ⟨n, neg_pos.mpr (Finset.mem_filter.mp hn).2⟩ x hxX
  constructor
  · refine ⟨i, ⟨by simpa [posSide] using hi, hix⟩, ?_⟩
    rintro l ⟨hl, hlx⟩
    by_contra hli
    exact forms_split_no_overlap X x hx hli
      ((splitPair_iff X hgp hli).mpr (mul_pos (Finset.mem_filter.mp hl).2 hi)) hlx hix
  · refine ⟨j, ⟨by simpa [negSide] using hj, hjx⟩, ?_⟩
    rintro l ⟨hl, hlx⟩
    by_contra hlj
    exact forms_split_no_overlap X x hx hlj
      ((splitPair_iff X hgp hlj).mpr (mul_pos_of_neg_of_neg (Finset.mem_filter.mp hl).2 (neg_pos.mp hj))) hlx hjx
end Laminar
