/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionHull
import Laminar.StackFacesGraph
import Laminar.StackFill

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma StrictlySeparates.ne_zero {X : Config n k} {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    {col : Fin n → Bool} (hs : StrictlySeparates X h col) (i : Fin n) : h (X i) ≠ 0 := by
  cases he : col i with
  | false => exact ne_of_lt ((hs i).2 he)
  | true => exact ne_of_gt ((hs i).1 he)

lemma StrictlySeparates.pos_iff {X : Config n k} {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    {col : Fin n → Bool} (hs : StrictlySeparates X h col) (i : Fin n) :
    0 < h (X i) ↔ col i = true := by
  cases he : col i with
  | false => simp only [Bool.false_eq_true, iff_false]; linarith [(hs i).2 he]
  | true => exact iff_of_true ((hs i).1 he) rfl

lemma StrictlySeparates.neg_iff {X : Config n k} {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    {col : Fin n → Bool} (hs : StrictlySeparates X h col) (i : Fin n) :
    h (X i) < 0 ↔ col i = false := by
  cases he : col i with
  | false => exact iff_of_true ((hs i).2 he) rfl
  | true => simp only [Bool.true_eq_false, iff_false]; linarith [(hs i).1 he]

lemma tile_section_hull (X : Config n k) (T : Finset (Fin n))
    {col : Fin n → Bool} {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h col) :
    planeSection X T h = convexHull ℝ (tileCorners X T col h) := by
  rw [planeSection_eq_convexHull_crossings X T h (fun i _ => hs.ne_zero i)]
  congr 1
  ext q
  simp only [tileCorners, Set.mem_setOf_eq, hs.pos_iff, hs.neg_iff]

/-- The section of the hull is the convex hull of the crossings of the mixed tile edges. -/
theorem section_eq_convexHull_corners (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    planeSection X Finset.univ h = convexHull ℝ (sectionCorners X K col h) := by
  obtain ⟨Sp, _, hf⟩ := stacking_fill X hgp hK
  apply Set.Subset.antisymm
  · rintro q ⟨hq,hqzero⟩
    rw [← hf] at hq
    obtain ⟨T,hT,hqT⟩ := Set.mem_iUnion₂.mp hq
    have hqin : q ∈ planeSection X T h := ⟨hqT,hqzero⟩
    rw [tile_section_hull X T hs] at hqin
    apply convexHull_mono ?_ hqin
    rintro q ⟨a,ha,b,hb,hca,hcb,rfl⟩
    exact ⟨a,b,hca,hcb,⟨T,hT,ha,hb⟩,rfl⟩
  · apply convexHull_min _ (planeSection_convex X Finset.univ h)
    rintro q ⟨a,b,ha,hb,⟨T,hT,haT,hbT⟩,rfl⟩
    have hc : crossPt h (X a) (X b) ∈ tileCorners X T col h := ⟨a,haT,b,hbT,ha,hb,rfl⟩
    have hi := subset_convexHull ℝ _ hc
    rw [← tile_section_hull X T hs] at hi
    exact ⟨convexHull_mono (Set.image_mono (by simp)) hi.1,hi.2⟩

/-- A face of a finite labelled hull has a strict affine separator from the remaining labels. -/
lemma hullFace_separable (X : Config n k) {F : Finset (Fin n)}
    (hF : HullFaceIn X Finset.univ F) : Separable X (fun i => decide (i ∈ F)) := by
  classical
  obtain ⟨_, g, hg, hp⟩ := hF
  obtain ⟨r, hr⟩ := stackFaces_perturb X g (AffineMap.const ℝ _ (-1)) hp
  apply (separable_iff_strictlySeparates X _).mpr
  refine ⟨AffineMap.const ℝ _ 1 - r • g, ?_⟩
  intro i
  constructor
  · intro hi
    have him : i ∈ F := of_decide_eq_true hi
    change 0 < 1 - r * g (X i)
    rw [hg i him]
    norm_num
  · intro hi
    have him : i ∉ F := of_decide_eq_false hi
    have hh := hr i (Finset.mem_univ i) him
    change 0 < -1 + r * g (X i) at hh
    change 1 - r * g (X i) < 0
    linarith

/-- **`prop:realizations`(b), the spine half (LTC-22).** The colouring of a spine is separable in every realization. -/
theorem spine_separable (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {a b : Fin n} (hab : IsSpine K a b) :
    Separable X fun i => decide (i = a ∨ i = b) := by
  classical
  have hcard := stacking_card X hK
  have hlower := stacking_card_lower X hK
  obtain ⟨T,hT⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
  have hf := (stackFaces_stacking_pairs X (by omega) hgp hK a b).mpr ⟨T,hT,hab.2 T hT⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hullFace_separable X hf

end Laminar
