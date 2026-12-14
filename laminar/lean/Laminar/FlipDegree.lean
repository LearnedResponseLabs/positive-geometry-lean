/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipQuadrilateral
import Laminar.FlipCounting

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_triangle_inter {A B F : Finset (Fin n)} (hA : A.card = 3) (hB : B.card = 3)
    (hne : A ≠ B) (hF : F.card = 2) (hFA : F ⊆ A) (hFB : F ⊆ B) : A ∩ B = F := by
  have hi : (A ∩ B).card ≤ 2 := by
    by_contra hn
    have he : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hne (Finset.eq_of_subset_of_card_le
      (he ▸ Finset.inter_subset_right) (by omega))
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hFA hFB) (by omega)).symm

lemma flip_split_face (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hn : 3 ≤ n)
    {F : Finset (Fin n)} (hF : F ∈ Sp) :
    ∃ A B, InteriorFace 2 T A B ∧ A ∩ B = F := by
  have hcard := flip_planar_tile_card X hgp hcp ht Reached.root (by simpa using hn)
  obtain ⟨hFc,A,hA,B,hB,hab,hFA,hFB⟩ := tiling_split_carriers X hgp Reached.root ht
    (fun t ht => by rw [hcard t ht]) F hF
  have hi := flip_triangle_inter (hcard A hA) (hcard B hB) hab hFc hFA hFB
  exact ⟨A,B,⟨hA,hB,hab,hcard A hA,hcard B hB,by rw [hi,hFc]⟩,hi⟩

lemma flip_resplit_removed {T : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {x y : Fin n}
    (hA : A ∈ T) (hB : B ∈ T) (hp : A ∩ B = {x,y}) :
    T \ resplit T A B x y = {A,B} := by
  classical
  have hx : x ∈ A ∧ x ∈ B := Finset.mem_inter.mp (hp ▸ (by simp))
  have hy : y ∈ A ∧ y ∈ B := Finset.mem_inter.mp (hp ▸ (by simp))
  have hAx : A ≠ (A ∪ B).erase x := by
    intro he; exact Finset.notMem_erase x _ (he ▸ hx.1)
  have hAy : A ≠ (A ∪ B).erase y := by
    intro he; exact Finset.notMem_erase y _ (he ▸ hy.1)
  have hBx : B ≠ (A ∪ B).erase x := by
    intro he; exact Finset.notMem_erase x _ (he ▸ hx.2)
  have hBy : B ≠ (A ∪ B).erase y := by
    intro he; exact Finset.notMem_erase y _ (he ▸ hy.2)
  ext t
  simp only [Finset.mem_sdiff,resplit,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
  constructor
  · tauto
  · rintro (rfl | rfl) <;> simp_all

lemma flip_same_face_resplit {T : Finset (Finset (Fin n))} {A B U V : Finset (Fin n)}
    {x y a b : Fin n} (he : ({A,B} : Finset (Finset (Fin n))) = {U,V})
    (hp : ({x,y} : Finset (Fin n)) = {a,b}) :
    resplit T A B x y = resplit T U V a b := by
  classical
  have hc : A ∪ B = U ∪ V := by
    have := congrArg (fun S : Finset (Finset (Fin n)) => S.biUnion id) he
    simpa using this
  have hr : (T.erase A).erase B = (T.erase U).erase V := by
    ext t
    have h := Finset.ext_iff.mp he t
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    simp only [Finset.mem_erase]
    tauto
  have hn : ({(A ∪ B).erase x,(A ∪ B).erase y} : Finset (Finset (Fin n))) =
      {(U ∪ V).erase a,(U ∪ V).erase b} := by
    have := congrArg (Finset.image (fun z => (A ∪ B).erase z)) hp
    simpa [hc] using this
  change insert _ (insert _ _) = insert _ (insert _ _)
  simpa only [Finset.insert_union,Finset.singleton_union,Finset.empty_union]
    using congrArg₂ (fun S R : Finset (Finset (Fin n)) => S ∪ R) hn hr

lemma flip_neighbour_for_split (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hn : 3 ≤ n)
    {F : Finset (Fin n)} (hF : F ∈ Sp) :
    ∃ U, FlipAdj X T U ∧
      ∃ A B, InteriorFace 2 T A B ∧ A ∩ B = F ∧ T \ U = {A,B} := by
  classical
  obtain ⟨A,B,hf,hi⟩ := flip_split_face X hgp hcp ht hn hF
  have hm : A ∩ B ∈ flipPairs X T A B := by rw [planar_flipPairs X hgp hcp ht hf]; simp
  obtain ⟨x,hx,y,hy,hxy,hpair,hne,Sp',ht'⟩ := hm
  refine ⟨resplit T A B x y,⟨A,B,x,y,hf,?_,rfl⟩,A,B,hf,hi,?_⟩
  · exact ⟨x,hx,y,hy,hxy,rfl,hpair.symm ▸ hne,Sp',ht'⟩
  · exact flip_resplit_removed hf.1 hf.2.1 hpair

lemma flip_neighbour_unique (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    {A B U V : Finset (Fin n)} (hf : InteriorFace 2 T A B) (hg : InteriorFace 2 T U V)
    (he : A ∩ B = U ∩ V) :
    ({A,B} : Finset (Finset (Fin n))) = {U,V} := by
  classical
  have hu := flip_carriers_unique X hgp hcp Reached.root ht hf.2.2.2.2.2
    hf.1 hf.2.1 hf.2.2.1 Finset.inter_subset_left Finset.inter_subset_right hg.1
    (he ▸ Finset.inter_subset_left)
  have hv := flip_carriers_unique X hgp hcp Reached.root ht hf.2.2.2.2.2
    hf.1 hf.2.1 hf.2.2.1 Finset.inter_subset_left Finset.inter_subset_right hg.2.1
    (he ▸ Finset.inter_subset_right)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [Finset.pair_comm,InteriorFace]

theorem planar_flip_degree (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) :
    {T' | FlipAdj X T T'}.ncard = n - 3 := by
  classical
  by_cases hn : 3 ≤ n
  · have hex := fun F : Sp => flip_neighbour_for_split X hgp hcp ht hn F.property
    let f : Sp → Finset (Finset (Fin n)) := fun F => Classical.choose (hex F)
    have hf (F : Sp) := Classical.choose_spec (hex F)
    have hinj : Function.Injective f := by
      intro F G he
      obtain ⟨_,A,B,hAB,hF,hremF⟩ := hf F
      obtain ⟨_,U,V,hUV,hG,hremG⟩ := hf G
      have hp : ({A,B} : Finset (Finset (Fin n))) = {U,V} := by
        rw [← hremF,← hremG]; exact congrArg (fun Z => T \ Z) he
      have hi : A ∩ B = U ∩ V := by
        have h := congrArg (fun S : Finset (Finset (Fin n)) => S.inf id) hp
        simpa using h
      exact Subtype.ext (hF.symm.trans (hi.trans hG))
    have hrange : {U | FlipAdj X T U} = Set.range f := by
      ext Z
      constructor
      · rintro ⟨A,B,x,y,hAB,hxy,rfl⟩
        have hp : {x,y} = A ∩ B := by
          simpa only [planar_flipPairs X hgp hcp ht hAB,Set.mem_singleton_iff] using hxy
        have hmem := tiling_shared_facet_split X ht hAB.2.2.2.2.2 hAB.1 hAB.2.1
          hAB.2.2.1 Finset.inter_subset_left Finset.inter_subset_right
        let F : Sp := ⟨A ∩ B,hmem⟩
        refine ⟨F,?_⟩
        obtain ⟨hAdj,U,V,hUV,hF,hrem⟩ := hf F
        obtain ⟨U',V',a,b,hUV',hab,he⟩ := hAdj
        have hp' : {a,b} = U' ∩ V' := by
          simpa only [planar_flipPairs X hgp hcp ht hUV',Set.mem_singleton_iff] using hab
        have hrem' := flip_resplit_removed hUV'.1 hUV'.2.1 hp'.symm
        have hpairs : ({U',V'} : Finset (Finset (Fin n))) = {U,V} := by
          rw [← hrem',← he]; exact hrem
        have hi : U' ∩ V' = A ∩ B := by
          have h := congrArg (fun S : Finset (Finset (Fin n)) => S.inf id) hpairs
          have : U' ∩ V' = U ∩ V := by simpa using h
          exact this.trans hF
        change Classical.choose (hex F) = _
        rw [he]
        exact flip_same_face_resplit (flip_neighbour_unique X hgp hcp ht hUV' hAB hi)
          (hp'.trans (hi.trans hp.symm))
      · rintro ⟨F,rfl⟩; exact (hf F).1
    rw [hrange,Set.ncard_range_of_injective hinj,Nat.card_eq_fintype_card,Fintype.card_coe]
    simpa using flip_planar_splits_card X hgp hcp ht Reached.root (by simpa using hn)
  · have he : {U | FlipAdj X T U} = ∅ := by
      ext U
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨A,B,x,y,hf,_⟩
      have := Finset.card_le_univ A
      rw [hf.2.2.2.1,Fintype.card_fin] at this
      omega
    rw [he,Set.ncard_empty]
    omega

end Laminar
