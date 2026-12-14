/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipDegree
import Laminar.FlipFan

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_adj_tiling (X : Config n 2) {T U : Finset (Finset (Fin n))}
    (h : FlipAdj X T U) : ∃ Sp, Tiling X Finset.univ ∅ U Sp := by
  obtain ⟨A,B,x,y,hf,hp,rfl⟩ := h
  obtain ⟨a,ha,b,hb,hab,he,hne,Sp,ht⟩ := hp
  refine ⟨Sp,?_⟩
  have hh := flip_same_face_resplit (T := T) (A := A) (B := B) rfl he
  exact hh.symm ▸ ht

lemma flip_adj_symm (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T U Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (h : FlipAdj X T U) : FlipAdj X U T := by
  classical
  obtain ⟨A,B,x,y,hf,hp,rfl⟩ := h
  have hpair : A ∩ B = {x,y} := by
    simpa only [planar_flipPairs X hgp hcp ht hf,Set.mem_singleton_iff,eq_comm] using hp
  have hc : (A ∪ B).card = 4 := by
    have := Finset.card_union_add_card_inter A B
    have := hf.2.2.2
    omega
  have hxF : x ∈ A ∩ B := by rw [hpair]; simp
  have hyF : y ∈ A ∩ B := by rw [hpair]; simp
  have hx : x ∈ A ∪ B := Finset.subset_union_left (Finset.mem_inter.mp hxF).1
  have hy : y ∈ A ∪ B := Finset.subset_union_left (Finset.mem_inter.mp hyF).1
  have hxy : x ≠ y := by
    intro he
    have hh := hf.2.2.2.2.2
    rw [hpair,he] at hh
    simp at hh
  let N := (A ∪ B).erase x
  let M := (A ∪ B).erase y
  let U := resplit T A B x y
  have hadj : FlipAdj X T U := ⟨A,B,x,y,hf,hp,rfl⟩
  obtain ⟨Sp',hu⟩ := flip_adj_tiling X hadj
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ A
    rw [hf.2.2.2.1] at this
    simpa using this
  have hcards : U.card = T.card := by
    rw [flip_planar_tiles_count X hgp hcp hu Reached.root (by simpa using hn),
      flip_planar_tiles_count X hgp hcp ht Reached.root (by simpa using hn)]
  have hrem : T \ U = {A,B} := flip_resplit_removed hf.1 hf.2.1 hpair
  have hNM : N ≠ M := by
    intro he
    have hm : x ∈ M := by simp [M,hx,hxy]
    rw [← he] at hm
    exact Finset.notMem_erase _ _ hm
  have hadd : U \ T = {N,M} := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht'
      obtain ⟨htU,htT⟩ := Finset.mem_sdiff.mp ht'
      simp only [U,resplit,Finset.mem_insert,Finset.mem_erase] at htU
      simp only [Finset.mem_insert,Finset.mem_singleton,N,M]
      tauto
    · rw [Finset.card_pair hNM,Finset.card_sdiff_comm hcards,hrem,Finset.card_pair hf.2.2.1]
  have hUnion : N ∪ M = A ∪ B := by
    ext c
    simp only [N,M,Finset.mem_union,Finset.mem_erase]
    by_cases hcx : c = x <;> by_cases hcy : c = y <;> simp_all
  obtain ⟨a,b,ha,hb,hab,hA,hB,hD⟩ := flip_face_pair hf
  have hInter : N ∩ M = symmDiff A B := by
    ext c
    have hh := Finset.ext_iff.mp hpair c
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hh
    simp only [N,M,Finset.mem_inter,Finset.mem_erase,Finset.mem_union,Finset.mem_symmDiff]
    tauto
  have hf' : InteriorFace 2 U N M := by
    refine ⟨by simp [U,resplit,N],by simp [U,resplit,M],hNM,?_,?_,?_⟩
    · rw [Finset.card_erase_of_mem hx,hc]
    · rw [Finset.card_erase_of_mem hy,hc]
    · rw [hInter,hD,Finset.card_pair hab]
  have hp' : {a,b} ∈ flipPairs X U N M := by
    rw [planar_flipPairs X hgp hcp hu hf',hInter,hD]
    exact Set.mem_singleton _
  refine ⟨N,M,a,b,hf',hp',?_⟩
  have hr : (U.erase N).erase M = (T.erase A).erase B := by
    ext t
    have h₁ := Finset.ext_iff.mp hrem t
    have h₂ := Finset.ext_iff.mp hadd t
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    simp only [Finset.mem_erase]
    tauto
  rw [resplit,hUnion,← hA,← hB,hr]
  ext t
  simp only [Finset.mem_insert,Finset.mem_erase]
  constructor
  · intro ht'; by_cases hta : t = A <;> by_cases htb : t = B <;> tauto
  · rintro (rfl | rfl | ⟨_,_,ht'⟩); exact hf.2.1; exact hf.1; exact ht'

lemma flip_toward_fan (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (hn : 3 ≤ n) (v : Fin n) (hnot : ¬ ∀ t ∈ T, v ∈ t) :
    ∃ U, FlipAdj X T U ∧ (U.filter (fun t => v ∉ t)).card < (T.filter (fun t => v ∉ t)).card := by
  classical
  obtain ⟨A,hA,hvA⟩ := flip_vertex_carrier X hcp (flip_planar_fills X hgp hcp ht) v
  push_neg at hnot
  obtain ⟨B,hB,hvB⟩ := hnot
  obtain ⟨A,B,hf,hvA,hvB⟩ := flip_mixed_face X hgp hcp Reached.root ht
    (flip_planar_tile_card X hgp hcp ht Reached.root (by simpa using hn))
    (fun t => v ∈ t) hA hB hvA hvB
  have hm : A ∩ B ∈ flipPairs X T A B := by rw [planar_flipPairs X hgp hcp ht hf]; simp
  obtain ⟨x,hx,y,hy,hxy,hpair,hne,Sp',ht'⟩ := hm
  let U := resplit T A B x y
  have hxF : x ∈ A ∩ B := hpair ▸ (by simp)
  have hyF : y ∈ A ∩ B := hpair ▸ (by simp)
  have hvx : v ≠ x := fun he => hvB (he ▸ (Finset.mem_inter.mp hxF).2)
  have hvy : v ≠ y := fun he => hvB (he ▸ (Finset.mem_inter.mp hyF).2)
  have hvN : v ∈ (A ∪ B).erase x := by simp [hvx,hvA]
  have hvM : v ∈ (A ∪ B).erase y := by simp [hvy,hvA]
  refine ⟨U,⟨A,B,x,y,hf,⟨x,hx,y,hy,hxy,rfl,hpair.symm ▸ hne,Sp',ht'⟩,rfl⟩,?_⟩
  have he : U.filter (fun t => v ∉ t) = (T.filter (fun t => v ∉ t)).erase B := by
    ext t
    simp only [U,resplit,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨ht,hvt⟩
      rcases ht with rfl | rfl | ⟨htb,hta,ht⟩
      · exact False.elim (hvt hvN)
      · exact False.elim (hvt hvM)
      · exact ⟨htb,ht,hvt⟩
    · rintro ⟨htb,ht,hvt⟩
      exact ⟨Or.inr (Or.inr ⟨htb,fun he => hvt (he ▸ hvA),ht⟩),hvt⟩
  rw [he]
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hf.2.1,hvB⟩)

lemma flip_reaches_fan (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (hn : 3 ≤ n) (v : Fin n) :
    ∀ {T Sp : Finset (Finset (Fin n))}, Tiling X Finset.univ ∅ T Sp →
      ∃ U Sp', Relation.ReflTransGen (FlipAdj X) T U ∧ Tiling X Finset.univ ∅ U Sp' ∧
        ∀ t ∈ U, v ∈ t := by
  classical
  suffices aux : ∀ m, ∀ {T Sp : Finset (Finset (Fin n))},
      (T.filter (fun t => v ∉ t)).card = m → Tiling X Finset.univ ∅ T Sp →
      ∃ U Sp', Relation.ReflTransGen (FlipAdj X) T U ∧ Tiling X Finset.univ ∅ U Sp' ∧
        ∀ t ∈ U, v ∈ t from fun {_ _} ht => aux _ rfl ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T Sp hm ht
    by_cases hfan : ∀ t ∈ T, v ∈ t
    · exact ⟨T,Sp,Relation.ReflTransGen.refl,ht,hfan⟩
    · obtain ⟨U,hadj,hlt⟩ := flip_toward_fan X hgp hcp ht hn v hfan
      obtain ⟨Sp',hu⟩ := flip_adj_tiling X hadj
      obtain ⟨V,SpV,hpath,hV,hfanV⟩ := ih _ (by omega) rfl hu
      exact ⟨V,SpV,(Relation.ReflTransGen.single hadj).trans hpath,hV,hfanV⟩

lemma flip_path_tiling (X : Config n 2) {T U Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) (h : Relation.ReflTransGen (FlipAdj X) T U) :
    ∃ Sp', Tiling X Finset.univ ∅ U Sp' := by
  induction h with
  | refl => exact ⟨Sp,ht⟩
  | tail _ hUV _ => exact flip_adj_tiling X hUV

lemma flip_path_reverse (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T U Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (h : Relation.ReflTransGen (FlipAdj X) T U) : Relation.ReflTransGen (FlipAdj X) U T := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail U V h hUV ih =>
    obtain ⟨SpU,hu⟩ := flip_path_tiling X ht h
    exact (Relation.ReflTransGen.single (flip_adj_symm X hgp hcp hu hUV)).trans ih

theorem planar_flip_connected (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T T' Sp Sp' : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (ht' : Tiling X Finset.univ ∅ T' Sp') :
    Relation.ReflTransGen (FlipAdj X) T T' := by
  classical
  by_cases hn : 3 ≤ n
  · let v : Fin n := ⟨0,by omega⟩
    obtain ⟨U,SpU,hTU,hU,hfanU⟩ := flip_reaches_fan X hgp hcp hn v ht
    obtain ⟨V,SpV,hTV,hV,hfanV⟩ := flip_reaches_fan X hgp hcp hn v ht'
    have he := flip_fan_unique X hgp hcp hU hV hn v hfanU hfanV
    subst V
    exact hTU.trans (flip_path_reverse X hgp hcp ht' hTV)
  · have hterm : Terminal X Finset.univ ∅ := terminal_of_card_le X ∅ (by simpa using (show n ≤ 3 by omega))
    have he := (flip_tiling_terminal X ht hterm).1
    have he' := (flip_tiling_terminal X ht' hterm).1
    rw [he,he']

end Laminar
