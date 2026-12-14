/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCycle
import Laminar.SectionCount

noncomputable section
namespace Laminar
variable {n m : ℕ}

lemma disk_cross_symm (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin 3 → ℝ)
    (hne : h x ≠ h y) : crossPt h x y = crossPt h y x := by
  ext j
  simp only [crossPt,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm]
  <;> ring

lemma disk_crossing_data (X : Config n 3) {K : Finset (Finset (Fin n))} {c : Fin n → Bool}
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c)
    {e : Finset (Fin n)} (he : e ∈ mixedEdges K c) {q : Fin 3 → ℝ}
    (hq : ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ q = crossPt h (X a) (X b)) :
    ∃ a b, e = {a,b} ∧ c a = true ∧ c b = false ∧ q = crossPt h (X a) (X b) ∧
      ∃ T ∈ K, a ∈ T ∧ b ∈ T := by
  classical
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := hq
  have heab : e = {a,b} := (Finset.eq_of_subset_of_card_le
    (show ({a,b} : Finset (Fin n)) ⊆ e by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha hb)
    (by rw [he.1,Finset.card_pair hab])).symm
  obtain ⟨u,v,heuv,hu,hv,hT⟩ := disk_mixed_pair_exists he
  rcases disk_pair_eq.mp (heab.symm.trans heuv) with ⟨hau,hbv⟩ | ⟨hav,hbu⟩
  · refine ⟨u,v,heuv,hu,hv,?_,hT⟩
    rw [hau,hbv]
  · refine ⟨u,v,heuv,hu,hv,?_,hT⟩
    rw [hav,hbu]
    exact disk_cross_symm h _ _ (by linarith [(hs u).1 hu,(hs v).2 hv])

lemma disk_crossing_mem (X : Config n 3) {K : Finset (Finset (Fin n))} {c : Fin n → Bool}
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c)
    {e : Finset (Fin n)} (he : e ∈ mixedEdges K c) {q : Fin 3 → ℝ}
    (hq : ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ q = crossPt h (X a) (X b)) :
    q ∈ sectionCorners X K c h := by
  obtain ⟨a,b,_,ha,hb,hq,hT⟩ := disk_crossing_data X hs he hq
  exact ⟨a,b,ha,hb,hT,hq⟩

lemma disk_crossing_injective (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool}
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c)
    (e : Fin m → Finset (Fin n)) (he : Function.Injective e) (hm : ∀ i, e i ∈ mixedEdges K c)
    (q : Fin m → Fin 3 → ℝ)
    (hq : ∀ i, ∃ a ∈ e i, ∃ b ∈ e i, a ≠ b ∧ q i = crossPt h (X a) (X b)) :
    Function.Injective q := by
  intro i j hij
  obtain ⟨a,b,hi,ha,hb,hqi,hT⟩ := disk_crossing_data X hs (hm i) (hq i)
  obtain ⟨d,f,hj,hd,hf,hqj,hT'⟩ := disk_crossing_data X hs (hm j) (hq j)
  have hp : (a,b) = (d,f) := section_cross_injOn X hgp hK hs
    (show (a,b) ∈ sectionMixedPairs K c from ⟨ha,hb,hT⟩)
    (show (d,f) ∈ sectionMixedPairs K c from ⟨hd,hf,hT'⟩) (hqi.symm.trans (hij.trans hqj))
  apply he
  rw [hi,hj,Prod.mk.inj hp |>.1,Prod.mk.inj hp |>.2]

lemma disk_side_forms (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c)
    (e : Fin m → Finset (Fin n)) (he : Function.Injective e) (hm : ∀ i, e i ∈ mixedEdges K c)
    (hf : ∀ i, e i ∪ e (finRotate _ i) ∈ boundaryFaces K)
    (q : Fin m → Fin 3 → ℝ)
    (hq : ∀ i, ∃ a ∈ e i, ∃ b ∈ e i, a ≠ b ∧ q i = crossPt h (X a) (X b)) (i : Fin m) :
    ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, g (q i) = 0 ∧ g (q (finRotate _ i)) = 0 ∧
      ∀ j, j ≠ i → j ≠ finRotate _ i → 0 < g (q j) := by
  classical
  let F := e i ∪ e (finRotate _ i)
  have hF : F ∈ boundaryFaces K := hf i
  obtain ⟨_,_,g,hgz,hgpF⟩ := (stacking_facets X hgp hK F).mpr hF
  have hg0 {j : Fin m} (hej : e j ⊆ F) : g (q j) = 0 := by
    obtain ⟨a,b,heab,ha,hb,hqj,_⟩ := disk_crossing_data X hs (hm j) (hq j)
    rw [hqj]
    exact section_form_cross_zero g h _ _ (hgz a (hej (heab.symm ▸ (by simp))))
      (hgz b (hej (heab.symm ▸ (by simp))))
  refine ⟨g,hg0 Finset.subset_union_left,hg0 Finset.subset_union_right,?_⟩
  intro j hji hjnext
  obtain ⟨a,b,heab,ha,hbb,hqj,_⟩ := disk_crossing_data X hs (hm j) (hq j)
  have hgn : ∀ v, 0 ≤ g (X v) := by
    intro v
    by_cases hv : v ∈ F
    · exact (hgz v hv).ge
    · exact (hgpF v (Finset.mem_univ _) hv).le
  have hqseg := crossPt_mem_openSegment h (X a) (X b) ((hs a).1 ha) ((hs b).2 hbb)
  have hnon : 0 ≤ g (q j) :=
    hull_nonneg_form X Finset.univ g (fun a _ => hgn a) _
      (sectionCorners_extreme X hgp hK hb hs (disk_crossing_mem X hs (hm j) (hq j))).1.1
  apply lt_of_le_of_ne hnon
  intro hz
  have habz := section_openSegment_zero g (hgn a) (hgn b) hqseg (hqj ▸ hz.symm)
  have haF : a ∈ F := by by_contra hh; linarith [hgpF a (Finset.mem_univ _) hh,habz.1]
  have hbF : b ∈ F := by by_contra hh; linarith [hgpF b (Finset.mem_univ _) hh,habz.2]
  have hejF : e j ⊆ F := by rw [heab]; simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro haF hbF
  have hnextne : e (finRotate _ i) ≠ e i := by
    intro hh
    have hcard := hF.1
    change (e i ∪ e (finRotate _ i)).card = 3 at hcard
    rw [hh,Finset.union_self,(hm i).1] at hcard
    contradiction
  obtain ⟨v,_,hv⟩ := disk_facet_partner (tetStack_of_stacking X hgp hK) hb hF (hm i) Finset.subset_union_left
  have hnext := hv (e (finRotate _ i)) ⟨hm _,Finset.subset_union_right,hnextne,rfl⟩
  have hje := hv (e j) ⟨hm j,hejF,(fun hh => hji (he hh)),
    disk_pair_union (hm i).1 (hm j).1 hF.1 Finset.subset_union_left hejF (fun hh => hji (he hh).symm)⟩
  exact hjnext (he (hje.trans hnext.symm))

end Laminar
