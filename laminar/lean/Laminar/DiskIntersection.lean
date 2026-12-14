/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskQuad
import Laminar.StackFill
import Laminar.BisectionContact

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma disk_level_subset_hull (X : Config n 3) (T : Finset (Fin n)) (c : Fin n → Bool) :
    tileLevel X T c ⊆ convexHull ℝ (X '' (T : Set (Fin n))) := by
  rintro x ⟨w,hw,hw1,_,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem hw hw1
    (fun a ha => subset_convexHull ℝ _ ⟨a,ha,rfl⟩)

lemma disk_hull_weights (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    (hS : S.card ≤ 4) {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (X '' (S : Set (Fin n)))) :
    ∃ w : Fin n → ℝ, (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1 ∧ x = ∑ a ∈ S, w a • X a := by
  classical
  have hi : Set.InjOn X (S : Set (Fin n)) := by
    intro a ha b hb he
    exact congrArg Subtype.val ((hgp S hS).injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) he)
  rw [← Finset.coe_image] at hx
  obtain ⟨w,hw,hw1,hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨fun a => w (X a), fun a ha => hw _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩), ?_, ?_⟩
  · simpa only [Finset.sum_image hi] using hw1
  · simpa only [Finset.sum_image hi] using hwx.symm

lemma disk_level_restrict (X : Config n 3) (hgp : GeneralPosition X) {T R : Finset (Fin n)}
    (hT : T.card ≤ 4) (hRT : R ⊆ T) {c : Fin n → Bool} {x : Fin 3 → ℝ}
    (hx : x ∈ tileLevel X T c) (hR : x ∈ convexHull ℝ (X '' (R : Set (Fin n)))) :
    x ∈ tileLevel X R c := by
  classical
  obtain ⟨w,hw,hw1,hwc,hwx⟩ := hx
  obtain ⟨v,hv,hv1,hvx⟩ := disk_hull_weights X hgp ((Finset.card_le_card hRT).trans hT) hR
  let u : Fin n → ℝ := fun i => if i ∈ R then v i else 0
  have hfilter : T.filter (fun i => i ∈ R) = R := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => hRT hi)
  have hfilterc : (T.filter fun i => c i = true).filter (fun i => i ∈ R) = R.filter (fun i => c i = true) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨⟨_,hc⟩,hi⟩ => ⟨hi,hc⟩
    · exact fun ⟨hi,hc⟩ => ⟨⟨hRT hi,hc⟩,hi⟩
  have hu1 : ∑ i ∈ T, u i = 1 := by
    simp only [u, ← Finset.sum_filter, hfilter, hv1]
  have hux : x = ∑ i ∈ T, u i • X i := by
    simpa only [u, ite_smul, zero_smul, ← Finset.sum_filter, hfilter] using hvx
  have hu := disk_weights_unique X hgp hT (hu1.trans hw1.symm) (hux.symm.trans hwx)
  refine ⟨v,hv,hv1,?_,hvx⟩
  calc
    (∑ i ∈ R.filter (fun i => c i = true), v i) = ∑ i ∈ T.filter (fun i => c i = true), u i := by
      simp only [u, ← Finset.sum_filter, hfilterc]
    _ = ∑ i ∈ T.filter (fun i => c i = true), w i :=
      Finset.sum_congr rfl (fun i hi => hu i (Finset.mem_filter.mp hi).1)
    _ = 1 / 2 := hwc

lemma disk_level_mono (X : Config n 3) {R T : Finset (Fin n)} (hRT : R ⊆ T) (c : Fin n → Bool) :
    tileLevel X R c ⊆ tileLevel X T c := by
  rw [diskLevel_hull, diskLevel_hull]
  apply convexHull_mono
  rintro q ⟨a,ha,b,hb,hca,hcb,rfl⟩
  exact ⟨a,hRT ha,b,hRT hb,hca,hcb,rfl⟩

theorem tileLevel_inter (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) {T T' : Finset (Fin n)}
    (hT : T ∈ K) (hT' : T' ∈ K) :
    tileLevel X T c ∩ tileLevel X T' c = convexHull ℝ (mixedMidpoints X (T ∩ T') c) := by
  rw [← diskLevel_hull]
  by_cases he : T = T'
  · subst T'
    simp
  have hc := stacking_tile_card X hK T hT
  have hc' := stacking_tile_card X hK T' hT'
  obtain ⟨Sp,ht,_⟩ := stacking_fill X hgp hK
  have hinter := hull_inter_eq_of_disjoint_interiors X hgp T T' hc.ge hc'.ge
    (tiling_laminar X ht T hT T' hT' he)
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hx'⟩
    apply disk_level_restrict X hgp hc.le Finset.inter_subset_left hx
    rw [← hinter]
    exact ⟨disk_level_subset_hull X T c hx, disk_level_subset_hull X T' c hx'⟩
  · exact Set.subset_inter (disk_level_mono X Finset.inter_subset_left c)
      (disk_level_mono X Finset.inter_subset_right c)

end Laminar
