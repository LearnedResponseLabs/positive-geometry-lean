/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskIntersection
import Laminar.DiskBallDefs

/-! # Laminar, layer 6 (batch 3): barycentric coordinates of a tile

In general position the four labels of a tile are an affine basis of `ℝ³`. Its coordinates are continuous affine
functions `tw`, and a point of the tile's level set `tileLevel X T c` is determined by them. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma tile_span (X : Config n 3) (hgp : GeneralPosition X) (T : Finset (Fin n)) (hT : T.card = 4) :
    affineSpan ℝ (Set.range (fun a : T => X a)) = ⊤ := by
  have hI := hgp T (by omega)
  exact hI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hT)

/-- The affine basis of `ℝ³` formed by the labels of a tile. -/
def tileBasis (X : Config n 3) (hgp : GeneralPosition X) (T : Finset (Fin n)) (hT : T.card = 4) :
    AffineBasis T ℝ (Fin 3 → ℝ) :=
  ⟨fun a : T => X a, hgp T (by omega), tile_span X hgp T hT⟩

/-- The barycentric coordinate of the label `i` of the tile `T` (and `0` for the other labels). -/
def tw (X : Config n 3) (hgp : GeneralPosition X) (T : Finset (Fin n)) (hT : T.card = 4) (i : Fin n)
    (y : Fin 3 → ℝ) : ℝ :=
  if h : i ∈ T then (tileBasis X hgp T hT).coord ⟨i, h⟩ y else 0

section
variable (X : Config n 3) (hgp : GeneralPosition X) {T : Finset (Fin n)} (hT : T.card = 4)

lemma tw_coe (i : T) (y : Fin 3 → ℝ) : tw X hgp T hT i y = (tileBasis X hgp T hT).coord i y := by
  simp [tw, i.2]

lemma tw_of_notMem {i : Fin n} (hi : i ∉ T) (y : Fin 3 → ℝ) : tw X hgp T hT i y = 0 := by
  simp [tw, hi]

lemma tw_continuous (i : Fin n) : Continuous (tw X hgp T hT i) := by
  by_cases hi : i ∈ T
  · have : tw X hgp T hT i = fun y => (tileBasis X hgp T hT).coord ⟨i, hi⟩ y := by
      ext y; simp [tw, hi]
    rw [this]
    exact AffineMap.continuous_of_finiteDimensional _
  · have : tw X hgp T hT i = fun _ => 0 := by ext y; simp [tw, hi]
    rw [this]; exact continuous_const

lemma tw_sum (y : Fin 3 → ℝ) : ∑ i ∈ T, tw X hgp T hT i y = 1 := by
  have := (tileBasis X hgp T hT).sum_coord_apply_eq_one y
  rw [← this, ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun i _ => tw_coe X hgp hT i y

lemma tw_comb (y : Fin 3 → ℝ) : y = ∑ i ∈ T, tw X hgp T hT i y • X i := by
  have := (tileBasis X hgp T hT).linear_combination_coord_eq_self y
  rw [← Finset.sum_coe_sort T]
  conv_lhs => rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [tw_coe X hgp hT i y]; rfl

lemma tw_eq_of_comb {w : Fin n → ℝ} (hw : ∑ i ∈ T, w i = 1) {y : Fin 3 → ℝ}
    (hy : y = ∑ i ∈ T, w i • X i) : ∀ i ∈ T, tw X hgp T hT i y = w i := by
  intro i hi
  have hw' : (Finset.univ : Finset T).sum (fun j : T => w j) = 1 := by
    rw [Finset.sum_coe_sort T w]; exact hw
  have := (tileBasis X hgp T hT).coord_apply_combination_of_mem (Finset.mem_univ ⟨i, hi⟩) hw'
  rw [tw_coe X hgp hT ⟨i, hi⟩ y, ← this]
  congr 1
  rw [hy, Finset.affineCombination_eq_linear_combination _ _ _ hw', ← Finset.sum_coe_sort T]
  rfl

lemma mem_tileLevel_iff (c : Fin n → Bool) (y : Fin 3 → ℝ) :
    y ∈ tileLevel X T c ↔ (∀ i ∈ T, 0 ≤ tw X hgp T hT i y) ∧
      ∑ i ∈ T.filter (fun a => c a = true), tw X hgp T hT i y = 1 / 2 := by
  constructor
  · rintro ⟨w, hw0, hw1, hwc, hy⟩
    have := tw_eq_of_comb X hgp hT hw1 hy
    refine ⟨fun i hi => by rw [this i hi]; exact hw0 i hi, ?_⟩
    rw [← hwc]
    exact Finset.sum_congr rfl fun i hi => this i (Finset.mem_filter.mp hi).1
  · rintro ⟨h0, hc⟩
    exact ⟨fun i => tw X hgp T hT i y, h0, tw_sum X hgp hT y, hc, tw_comb X hgp hT y⟩

end

end Laminar
