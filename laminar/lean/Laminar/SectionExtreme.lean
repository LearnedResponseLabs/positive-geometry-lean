/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionStack

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma section_segment_unique (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) {x y q : Fin k → ℝ}
    (hne : h x ≠ h y) (hq : q ∈ segment ℝ x y) (hz : h q = 0) :
    q = crossPt h x y := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hq
  rw [affine_combo h x y a b hab] at hz
  have hb : b = h x / (h x - h y) := (eq_div_iff (sub_ne_zero.mpr hne)).mpr (by nlinarith [congrArg (fun t => t * h x) hab])
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossPt, Pi.sub_apply]
  rw [← hb]
  nlinarith [congrArg (fun t => t * x j) hab]

lemma section_form_cross_zero (g h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ)
    (hx : g x = 0) (hy : g y = 0) : g (crossPt h x y) = 0 := by
  rw [crossPt_eq_lineMap, g.apply_lineMap, hx, hy]
  simp

lemma section_openSegment_zero (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) {x y q : Fin k → ℝ}
    (hx : 0 ≤ g x) (hy : 0 ≤ g y) (hq : q ∈ openSegment ℝ x y) (hz : g q = 0) :
    g x = 0 ∧ g y = 0 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hq
  rw [affine_combo g x y a b hab] at hz
  constructor <;> nlinarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]

lemma hullFace_cross_extreme (X : Config n k) {S : Finset (Fin n)} {a b : Fin n}
    (hF : HullFaceIn X S {a,b}) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (ha : 0 < h (X a)) (hb : h (X b) < 0) :
    crossPt h (X a) (X b) ∈ (planeSection X S h).extremePoints ℝ := by
  classical
  obtain ⟨hFS,g,hg,hp⟩ := hF
  have hnon : ∀ c ∈ S, 0 ≤ g (X c) := by
    intro c hc
    by_cases hcf : c ∈ ({a,b} : Finset (Fin n))
    · exact (hg c hcf).ge
    · exact (hp c hc hcf).le
  have hcut : ∀ q ∈ convexHull ℝ (X '' (S : Set (Fin n))), g q = 0 →
      q ∈ segment ℝ (X a) (X b) := by
    intro q hq hz
    have hh := hull_zero_cut X S g hnon hq hz
    have hf : S.filter (fun c => g (X c) = 0) ⊆ ({a,b} : Finset (Fin n)) := by
      intro c hc
      obtain ⟨hc,hcg⟩ := Finset.mem_filter.mp hc
      by_contra hcf
      linarith [hp c hc hcf]
    have hm := labels_hull_mono X hf hh
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair] using hm
  have hqseg := openSegment_subset_segment ℝ (X a) (X b) (crossPt_mem_openSegment h (X a) (X b) ha hb)
  have hqzero := section_form_cross_zero g h (X a) (X b) (hg a (by simp)) (hg b (by simp))
  refine ⟨⟨?_,crossPt_zero h (X a) (X b) (by linarith)⟩,?_⟩
  · exact (convex_convexHull ℝ (X '' (S : Set (Fin n)))).segment_subset
      (subset_convexHull ℝ _ ⟨a,hFS (by simp),rfl⟩)
      (subset_convexHull ℝ _ ⟨b,hFS (by simp),rfl⟩) hqseg
  · intro x hx y hy hxy
    have hgxy := section_openSegment_zero g (hull_nonneg_form X S g hnon x hx.1)
      (hull_nonneg_form X S g hnon y hy.1) hxy hqzero
    exact section_segment_unique h (by linarith) (hcut x hx.1 hgxy.1) hx.2

/-- The section is strictly convex: every corner is an extreme point. -/
theorem sectionCorners_extreme (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    sectionCorners X K col h ⊆ (planeSection X Finset.univ h).extremePoints ℝ := by
  rintro q ⟨a,b,ha,hb,he,rfl⟩
  exact hullFace_cross_extreme X
    ((stackFaces_stacking_pairs X (by omega) hgp hK a b).mpr he) h ((hs a).1 ha) ((hs b).2 hb)

lemma tileCorners_extreme (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) {T : Finset (Fin n)} (hT : T ∈ K) :
    tileCorners X T col h ⊆ (planeSection X T h).extremePoints ℝ := by
  classical
  rintro q ⟨a,ha,b,hb,hca,hcb,rfl⟩
  apply hullFace_cross_extreme X _ h ((hs a).1 hca) ((hs b).2 hcb)
  exact hullFace_small X hgp (stacking_tile_card X hK T hT).le
    (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb)

end Laminar
