/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipTriangulation
import Laminar.FlipSides

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma flip_cell_convexPosition (X : Config n k) (hcp : ConvexPosition X)
    (C : Finset (Fin n)) (hC : C.card = k+2) : ConvexPosition (cellConfig X C hC) := by
  intro i hi
  apply hcp (C.orderEmbOfFin hC i)
  apply convexHull_mono (s := cellConfig X C hC '' {j | j ≠ i}) _ hi
  rintro y ⟨j,hj,rfl⟩
  exact ⟨C.orderEmbOfFin hC j,fun h => hj ((C.orderEmbOfFin hC).injective h),rfl⟩

lemma flip_quad_sides (X : Config 4 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X) :
    (posSide X).card = 2 ∧ (negSide X).card = 2 := by
  have := flip_sides_card_ge_two X hgp hcp
  have := flip_sides_card_add X hgp
  omega

lemma flip_quad_complement (X : Config 4 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {p : Finset (Fin 4)} (hp : p ∈ splitPairs X) : Finset.univ \ p ∈ splitPairs X := by
  classical
  obtain ⟨hc,hc'⟩ := flip_quad_sides X hgp hcp
  have he : splitPairs X = {posSide X,negSide X} := by
    have hp : (posSide X).powersetCard 2 = {posSide X} := by
      simpa only [hc] using Finset.powersetCard_self (posSide X)
    have hn : (negSide X).powersetCard 2 = {negSide X} := by
      simpa only [hc'] using Finset.powersetCard_self (negSide X)
    rw [splitPairs_eq X hgp,sameSidePairs,hp,hn]
    simp
  have hs : posSide X ∪ negSide X = Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    have hn := cellCircuit_ne_zero X hgp i
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hd := sides_disjoint X
  rw [he] at hp ⊢
  rcases (show p = posSide X ∨ p = negSide X by simpa using hp) with rfl | rfl
  · have he' : Finset.univ \ posSide X = negSide X := by
      rw [← hs,Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_iff_disjoint.mpr hd.symm
    simp [he']
  · have he' : Finset.univ \ negSide X = posSide X := by
      rw [← hs,Finset.union_sdiff_right]
      exact Finset.sdiff_eq_self_iff_disjoint.mpr hd
    simp [he']

lemma flip_push_pair (X : Config n k) (hgp : GeneralPosition X)
    (C : Finset (Fin n)) (hC : C.card = k+2) {p : Finset (Fin n)} (hpC : p ⊆ C)
    (hp : cellPull C hC p ∈ splitPairs (cellConfig X C hC)) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ p = {x,y} ∧ PairSplits X C x y := by
  classical
  obtain ⟨_,a,b,hab,he,hs⟩ := Finset.mem_filter.mp hp
  have hp' : p = {C.orderEmbOfFin hC a,C.orderEmbOfFin hC b} := by
    rw [← cellPull_image C hC p hpC,he]
    simp
  refine ⟨_,C.orderEmbOfFin_mem hC a,_,C.orderEmbOfFin_mem hC b,
    fun h => hab ((C.orderEmbOfFin hC).injective h),hp',?_⟩
  obtain ⟨g,hz,ha,hb⟩ := (flip_pairSplits_iff _ (cellConfig_gp X hgp C hC) hab).mpr hs
  refine ⟨g,?_,ha,hb⟩
  intro c hc hca hcb
  obtain ⟨i,rfl⟩ : c ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]; exact hc
  exact hz i (Finset.mem_univ _) (fun h => hca (congrArg _ h)) (fun h => hcb (congrArg _ h))

lemma flip_planar_pair_geometry (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (C : Finset (Fin n)) (hC : C.card = 4) {x y : Fin n} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) (hs : PairSplits X C x y) :
    PairCovers X C x y ∧
      Disjoint (interior (convexHull ℝ (X '' ((C.erase x : Finset (Fin n)) : Set (Fin n)))))
        (interior (convexHull ℝ (X '' ((C.erase y : Finset (Fin n)) : Set (Fin n))))) := by
  classical
  obtain ⟨g,hz,hp,hn⟩ := hs
  have hw : SplitWitness X C ∅ (C \ {x,y}) g := by
    refine ⟨Finset.sdiff_subset,?_,?_,⟨x,hx,hp⟩,⟨y,hy,hn⟩,
      fun F hF => False.elim (Finset.notMem_empty F hF)⟩
    · rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff,hx,hy]),
        Finset.card_pair hxy,hC]
    · intro a ha
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at ha
      exact hz a ha.1 ha.2.1 ha.2.2
  have hchild : childPts X C (C \ {x,y}) g = C.erase y := by
    ext a
    rw [childPts_mem_iff X hgp hw]
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨ha,hga⟩
      exact ⟨fun he => by subst a; linarith,ha⟩
    · rintro ⟨hay,ha⟩
      refine ⟨ha,?_⟩
      by_cases hax : a = x
      · subst a; exact hp.le
      · rw [hz a ha hax hay]
  have hchild' : childPts X C (C \ {x,y}) (-g) = C.erase x := by
    ext a
    rw [childPts_mem_iff X hgp (splitWitness_neg X hw)]
    simp only [Finset.mem_erase,AffineMap.coe_neg,Pi.neg_apply,neg_nonneg]
    constructor
    · rintro ⟨ha,hga⟩
      exact ⟨fun he => by subst a; linarith,ha⟩
    · rintro ⟨hax,ha⟩
      refine ⟨ha,?_⟩
      by_cases hay : a = y
      · subst a; exact hn.le
      · rw [hz a ha hax hay]
  have hc := (section_iff_cover X hw).mp (flip_planar_split_section X hgp hcp hw)
  have hd := children_interiors_disjoint X hw
  rw [hchild,hchild'] at hc hd
  exact ⟨hc.symm.trans (Set.union_comm _ _),hd.symm⟩

lemma flip_planar_replace (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    {A B : Finset (Fin n)} (hf : InteriorFace 2 T A B) {x y : Fin n}
    (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (hxy : x ≠ y)
    (hs : PairSplits X (A ∪ B) x y) :
    IsTriangulation X (resplit T A B x y) := by
  classical
  have hC : (A ∪ B).card = 4 := by
    have := Finset.card_union_add_card_inter A B
    have := hf.2.2.2
    omega
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ A
    rw [hf.2.2.2.1] at this
    simpa using this
  have htri := (planar_tiling_iff X hn hgp hcp T).mp ⟨Sp,ht⟩
  obtain ⟨a,b,ha,hb,hab,hA,hB,hD⟩ := flip_face_pair hf
  have hdis := tiling_laminar X ht A hf.1 B hf.2.1 hf.2.2.1
  have hsold := flip_pair_of_complement_disjoint X hgp (A ∪ B) hC ha hb hab
    (by simpa only [← hA,← hB] using hdis)
  have hcovold : convexHull ℝ (X '' ((A ∪ B : Finset (Fin n)) : Set (Fin n))) =
      convexHull ℝ (X '' (A : Set (Fin n))) ∪ convexHull ℝ (X '' (B : Set (Fin n))) := by
    have h := (flip_planar_pair_geometry X hgp hcp _ hC ha hb hab hsold).1
    change _ = (_ : Set _) ∪ _ at h
    simpa only [← hA,← hB,Set.union_comm] using h
  obtain ⟨hcovnew,hdisnew⟩ := flip_planar_pair_geometry X hgp hcp _ hC hx hy hxy hs
  have hcover : convexHull ℝ (X '' (A : Set (Fin n))) ∪ convexHull ℝ (X '' (B : Set (Fin n))) =
      convexHull ℝ (X '' (((A ∪ B).erase x : Finset (Fin n)) : Set (Fin n))) ∪
        convexHull ℝ (X '' (((A ∪ B).erase y : Finset (Fin n)) : Set (Fin n))) :=
    hcovold.symm.trans hcovnew
  have heT : T = insert A (insert B ((T.erase A).erase B)) := by
    ext t
    simp only [Finset.mem_insert,Finset.mem_erase]
    constructor
    · intro hm; by_cases hta : t = A <;> by_cases htb : t = B <;> tauto
    · rintro (rfl | rfl | ⟨_,_,hm⟩); exact hf.1; exact hf.2.1; exact hm
  have hnewold (u : Finset (Fin n)) (hu : u ∈ (T.erase A).erase B)
      (v : Finset (Fin n)) (hv : v ⊆ A ∪ B) :
      Disjoint (interior (convexHull ℝ (X '' (u : Set (Fin n)))))
        (interior (convexHull ℝ (X '' (v : Set (Fin n))))) := by
    obtain ⟨hub,hua,huT⟩ := Finset.mem_erase.mp hu |>.imp_right Finset.mem_erase.mp
    have hclosure (t : Finset (Fin n)) (htT : t ∈ T) :
        closure (interior (convexHull ℝ (X '' (t : Set (Fin n))))) =
          convexHull ℝ (X '' (t : Set (Fin n))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        (gp_hull_interior X hgp t (by rw [htri.1 t htT]))]
      exact ((t.finite_toSet.image X).isCompact_convexHull ℝ).isClosed.closure_eq
    have hdA := (htri.2.2 u huT A hf.1 hua).closure_right isOpen_interior
    have hdB := (htri.2.2 u huT B hf.2.1 hub).closure_right isOpen_interior
    rw [hclosure A hf.1] at hdA
    rw [hclosure B hf.2.1] at hdB
    apply (hdA.union_right hdB).mono_right
    intro z hz
    rw [← hcovold]
    exact labels_hull_mono X hv (interior_subset hz)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [Finset.card_erase_of_mem hx,hC]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [Finset.card_erase_of_mem hy,hC]
    · exact htri.1 u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  · have hfills := htri.2.1
    rw [heT] at hfills
    simpa only [Fills,resplit,Finset.mem_insert,Set.iUnion_iUnion_eq_or_left,
      Set.iUnion_iUnion_eq_left,← Set.union_assoc,← hcover] using hfills
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact False.elim (huv rfl)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hdisnew
      · exact (hnewold _ hv _ (Finset.erase_subset _ _)).symm
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hdisnew.symm
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact False.elim (huv rfl)
      · exact (hnewold _ hv _ (Finset.erase_subset _ _)).symm
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hnewold _ hu _ (Finset.erase_subset _ _)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hnewold _ hu _ (Finset.erase_subset _ _)
      · exact htri.2.2 u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
          v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) huv

theorem planar_flipPairs (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)}
    (hf : InteriorFace 2 T t₁ t₂) :
    flipPairs X T t₁ t₂ = {t₁ ∩ t₂} := by
  classical
  have hC : (t₁ ∪ t₂).card = 2+2 := by
    have := Finset.card_union_add_card_inter t₁ t₂
    have := hf.2.2.2
    omega
  let Y := cellConfig X (t₁ ∪ t₂) hC
  have hYgp := cellConfig_gp X hgp (t₁ ∪ t₂) hC
  have hYcp := flip_cell_convexPosition X hcp (t₁ ∪ t₂) hC
  have he : cellPull (t₁ ∪ t₂) hC (t₁ ∩ t₂) =
      Finset.univ \ cellPull (t₁ ∪ t₂) hC (symmDiff t₁ t₂) := by
    ext i
    have hm := (t₁ ∪ t₂).orderEmbOfFin_mem hC i
    simp only [Finset.mem_union] at hm
    simp only [cellPull,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  have hs : cellPull (t₁ ∪ t₂) hC (t₁ ∩ t₂) ∈ splitPairs Y := by
    rw [he]
    exact flip_quad_complement Y hYgp hYcp (flip_face_current_splits X hgp ht hf hC)
  obtain ⟨x,hx,y,hy,hxy,hpair,hsp⟩ := flip_push_pair X hgp (t₁ ∪ t₂) hC
    (Finset.inter_subset_left.trans Finset.subset_union_left) hs
  have hne : t₁ ∩ t₂ ≠ symmDiff t₁ t₂ := by
    intro he'
    have hc := hf.2.2.2.2.2
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (t₁ ∩ t₂).card by omega)
    have ha' := ha
    rw [he'] at ha'
    simp only [Finset.mem_inter] at ha
    simp only [Finset.mem_symmDiff] at ha'
    tauto
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ t₁
    rw [hf.2.2.2.1] at this
    simpa using this
  have hm : t₁ ∩ t₂ ∈ flipPairs X T t₁ t₂ := by
    refine ⟨x,hx,y,hy,hxy,hpair,hne,?_⟩
    exact (planar_tiling_iff X hn hgp hcp _).mpr
      (flip_planar_replace X hgp hcp ht hf hx hy hxy hsp)
  obtain ⟨hfin,hbound⟩ := flipPairs_le X hgp ht hf hC
  obtain ⟨hc,hc'⟩ := flip_quad_sides Y hYgp hYcp
  change _ + 1 ≤ (posSide Y).card.choose 2 + (negSide Y).card.choose 2 at hbound
  have hbound' : (flipPairs X T t₁ t₂).ncard + 1 ≤ 2 := by
    simpa only [hc,hc',Nat.choose_self,Nat.reduceAdd] using hbound
  have hsub := (Set.ncard_le_one hfin).mp (show (flipPairs X T t₁ t₂).ncard ≤ 1 by omega)
  ext p
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hp => hsub p hp _ hm,fun he' => he' ▸ hm⟩

end Laminar
