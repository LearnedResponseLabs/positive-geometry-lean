/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionExtreme
import Laminar.ColourBridge
import Laminar.ColourMixed

noncomputable section
namespace Laminar
variable {n k : ℕ}

def sectionMixedPairs (K : Finset (Finset (Fin n))) (col : Fin n → Bool) : Set (Fin n × Fin n) :=
  {p | col p.1 = true ∧ col p.2 = false ∧ ∃ T ∈ K, p.1 ∈ T ∧ p.2 ∈ T}

lemma sectionCorners_image (X : Config n k) (K : Finset (Finset (Fin n))) (col : Fin n → Bool)
    (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    sectionCorners X K col h = (fun p => crossPt h (X p.1) (X p.2)) '' sectionMixedPairs K col := by
  ext q
  constructor
  · rintro ⟨a,b,ha,hb,he,hq⟩
    exact ⟨(a,b),⟨ha,hb,he⟩,hq.symm⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
    exact ⟨a,b,ha,hb,he,rfl⟩

lemma section_pair_eq_of_cross_eq (X : Config n k) {S : Finset (Fin n)} {a b c d : Fin n}
    (hF : HullFaceIn X S {a,b}) (hc : c ∈ S) (hd : d ∈ S)
    {col : Fin n → Bool} {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h col)
    (ha : col a = true) (hb : col b = false) (hct : col c = true) (hdf : col d = false)
    (heq : crossPt h (X a) (X b) = crossPt h (X c) (X d)) : a = c ∧ b = d := by
  classical
  obtain ⟨_,g,hg,hp⟩ := hF
  have hn : ∀ i ∈ S, 0 ≤ g (X i) := by
    intro i hi
    by_cases hm : i ∈ ({a,b} : Finset (Fin n))
    · exact (hg i hm).ge
    · exact (hp i hi hm).le
  have hz := section_form_cross_zero g h (X a) (X b) (hg a (by simp)) (hg b (by simp))
  rw [heq] at hz
  have hzcd := section_openSegment_zero g (hn c hc) (hn d hd)
    (crossPt_mem_openSegment h (X c) (X d) ((hs c).1 hct) ((hs d).2 hdf)) hz
  have hcm : c ∈ ({a,b} : Finset (Fin n)) := by
    by_contra hn; linarith [hp c hc hn]
  have hdm : d ∈ ({a,b} : Finset (Fin n)) := by
    by_contra hn; linarith [hp d hd hn]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcm hdm
  constructor
  · rcases hcm with he | he
    · exact he.symm
    · rw [he,hb] at hct; contradiction
  · rcases hdm with he | he
    · rw [he,ha] at hdf; contradiction
    · exact he.symm

lemma section_cross_injOn (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K)
    {col : Fin n → Bool} {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h col) :
    Set.InjOn (fun p : Fin n × Fin n => crossPt h (X p.1) (X p.2)) (sectionMixedPairs K col) := by
  rintro ⟨a,b⟩ ⟨ha,hb,he⟩ ⟨c,d⟩ ⟨hc,hd,_⟩ heq
  obtain ⟨hac,hbd⟩ := section_pair_eq_of_cross_eq X
    ((stackFaces_stacking_pairs X (by omega) hgp hK a b).mpr he)
    (Finset.mem_univ c) (Finset.mem_univ d) hs ha hb hc hd heq
  exact Prod.ext hac hbd

lemma sectionMixedPairs_ncard (K : Finset (Finset (Fin n))) (col : Fin n → Bool) :
    (sectionMixedPairs K col).ncard =
      {e : Finset (Fin n) | e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∃ a ∈ e, ∃ b ∈ e, col a ≠ col b}.ncard := by
  classical
  apply Set.ncard_congr (fun p _ => ({p.1,p.2} : Finset (Fin n)))
  · rintro ⟨a,b⟩ ⟨ha,hb,T,hT,haT,hbT⟩
    have hne : a ≠ b := by intro he; rw [he,hb] at ha; contradiction
    refine ⟨by simp [hne],⟨T,hT,by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro haT hbT⟩,a,by simp,b,by simp,?_⟩
    simp [ha,hb]
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb,_⟩ ⟨hc,hd,_⟩ he
    have ham : a = c ∨ a = d := by
      have hm : a ∈ ({c,d} : Finset (Fin n)) := he ▸ (by simp)
      simpa using hm
    have hbm : b = c ∨ b = d := by
      have hm : b ∈ ({c,d} : Finset (Fin n)) := he ▸ (by simp)
      simpa using hm
    apply Prod.ext
    · rcases ham with he | he
      · exact he
      · rw [he,hd] at ha; contradiction
    · rcases hbm with he | he
      · rw [he,hc] at hb; contradiction
      · exact he
  · rintro e ⟨he,⟨T,hT,heT⟩,hm⟩
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp he
    have hdiff : col a ≠ col b := by
      intro hh
      obtain ⟨c,hc,d,hd,hcd⟩ := hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> exact hcd (by simp_all)
    cases ha : col a <;> cases hb : col b
    · exact False.elim (hdiff (ha.trans hb.symm))
    · refine ⟨(b,a),⟨hb,ha,T,hT,heT (by simp),heT (by simp)⟩,?_⟩
      exact Finset.pair_comm _ _
    · exact ⟨(a,b),⟨ha,hb,T,hT,heT (by simp),heT (by simp)⟩,rfl⟩
    · exact False.elim (hdiff (ha.trans hb.symm))

/-- The section has `2n − 4` corners. -/
theorem sectionCorners_ncard (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    (sectionCorners X K col h).ncard = 2 * n - 4 := by
  rw [sectionCorners_image, (section_cross_injOn X hgp hK hs).ncard_image, sectionMixedPairs_ncard]
  exact mixed_edge_ncard (tetStack_of_stacking X hgp hK) hb

lemma tileCorners_ncard (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h col)
    {T : Finset (Fin n)} (hT : T ∈ K) : (tileCorners X T col h).ncard = 4 := by
  classical
  let P := T.filter (fun a => col a = true)
  let N := T.filter (fun a => col a = false)
  have heq : tileCorners X T col h =
      (fun p : Fin n × Fin n => crossPt h (X p.1) (X p.2)) '' ((P : Set (Fin n)) ×ˢ (N : Set (Fin n))) := by
    ext q
    constructor
    · rintro ⟨a,ha,b,hb,hca,hcb,hq⟩
      exact ⟨(a,b),⟨Finset.mem_filter.mpr ⟨ha,hca⟩,Finset.mem_filter.mpr ⟨hb,hcb⟩⟩,hq.symm⟩
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨a,(Finset.mem_filter.mp ha).1,b,(Finset.mem_filter.mp hb).1,
        (Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,rfl⟩
  have hsub : ((P : Set (Fin n)) ×ˢ (N : Set (Fin n))) ⊆ sectionMixedPairs K col := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,
      T,hT,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩
  rw [heq, ((section_cross_injOn X hgp hK hs).mono hsub).ncard_image,
    Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [hb.filter_card (tetStack_of_stacking X hgp hK) true hT,
    hb.filter_card (tetStack_of_stacking X hgp hK) false hT]

/-- Every tile meets the plane in the convex quadrilateral spanned by its four crossings. -/
theorem tile_section (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) {T : Finset (Fin n)} (hT : T ∈ K) :
    planeSection X T h = convexHull ℝ (tileCorners X T col h) ∧ (tileCorners X T col h).ncard = 4 ∧
      tileCorners X T col h ⊆ (planeSection X T h).extremePoints ℝ := by
  exact ⟨tile_section_hull X T hs, tileCorners_ncard X hgp hK hb hs hT,
    tileCorners_extreme X hgp hK hs hT⟩

end Laminar
