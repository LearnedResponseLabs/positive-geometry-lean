/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualFanAlgebra
import Laminar.FlipConnectivity

noncomputable section
open Finset
namespace Laminar
variable {n : ℕ}

lemma dual_cell_erase_form (X : Config n 2) (C : Finset (Fin n)) (hC : C.card=4)
    (i : Fin 4) (x : Fin 2 → ℝ) :
    tileForm X (C.erase (C.orderEmbOfFin hC i)) x =
      simplexForm (cellConfig X C hC ∘ i.succAbove) x := by
  apply forms_tile_ordered
  · rw [Finset.card_erase_of_mem (C.orderEmbOfFin_mem hC i),hC]
  · intro j
    exact Finset.mem_erase.mpr ⟨fun he => (Fin.succAbove_ne i j) ((C.orderEmbOfFin hC).injective he),
      C.orderEmbOfFin_mem hC _⟩
  · exact (C.orderEmbOfFin hC).strictMono.comp (Fin.strictMono_succAbove i)

lemma dual_cell_generic (X : Config n 2) (C : Finset (Fin n)) (hC : C.card=4)
    (x : Fin 2 → ℝ) (hgen : Generic X x) : Generic (cellConfig X C hC) x := by
  intro f hf
  exact hgen (C.orderEmbOfFin hC ∘ f) ((C.orderEmbOfFin hC).injective.comp hf)

lemma dual_cell_pair_sum (X : Config n 2) (C : Finset (Fin n)) (hC : C.card=4)
    (p : Finset (Fin n)) (hp : p ⊆ C) (x : Fin 2 → ℝ) :
    (∑ j ∈ p,tileForm X (C.erase j) x)=
      ∑ i ∈ cellPull C hC p,simplexForm (cellConfig X C hC ∘ i.succAbove) x := by
  conv_lhs => rw [← cellPull_image C hC p hp]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    exact dual_cell_erase_form X C hC i x
  · intro i _ j _ he
    exact (C.orderEmbOfFin hC).injective he

lemma dual_quad_split_sum (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (C : Finset (Fin n)) (hC : C.card=4) (p q : Finset (Fin n)) (hpC : p ⊆ C) (hqC : q ⊆ C)
    (hp : cellPull C hC p ∈ splitPairs (cellConfig X C hC))
    (hq : cellPull C hC q ∈ splitPairs (cellConfig X C hC))
    (x : Fin 2 → ℝ) (hgen : Generic X x) :
    (∑ j ∈ p,tileForm X (C.erase j) x)=(∑ j ∈ q,tileForm X (C.erase j) x) := by
  let Y := cellConfig X C hC
  have hgpY := cellConfig_gp X hgp C hC
  have hcpY := flip_cell_convexPosition X hcp C hC
  obtain ⟨hpc,hnc⟩ := flip_quad_sides Y hgpY hcpY
  have hs : splitPairs Y={posSide Y,negSide Y} := by
    have hp : (posSide Y).powersetCard 2={posSide Y} := by
      simpa only [hpc] using Finset.powersetCard_self (posSide Y)
    have hn : (negSide Y).powersetCard 2={negSide Y} := by
      simpa only [hnc] using Finset.powersetCard_self (negSide Y)
    rw [splitPairs_eq Y hgpY,sameSidePairs,hp,hn]
    simp
  rw [dual_cell_pair_sum X C hC p hpC,dual_cell_pair_sum X C hC q hqC]
  change cellPull C hC p ∈ splitPairs Y at hp
  change cellPull C hC q ∈ splitPairs Y at hq
  rw [hs] at hp hq
  have he := circuit_flip Y hgpY x (dual_cell_generic X C hC x hgen)
  rcases (show cellPull C hC p=posSide Y ∨ cellPull C hC p=negSide Y by simpa using hp) with hp|hp <;>
    rcases (show cellPull C hC q=posSide Y ∨ cellPull C hC q=negSide Y by simpa using hq) with hq|hq
  all_goals rw [hp,hq]
  all_goals first | exact he | exact he.symm | rfl

lemma dual_flip_sum (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T U Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (hadj : FlipAdj X T U) (z : Fin 2 → ℝ) (hgen : Generic X z) : unionForm X T z=unionForm X U z := by
  classical
  obtain ⟨A,B,x,y,hf,hp,rfl⟩ := hadj
  have hpair : A ∩ B={x,y} := by
    simpa only [planar_flipPairs X hgp hcp ht hf,Set.mem_singleton_iff,eq_comm] using hp
  have hc : (A ∪ B).card=4 := by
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
  obtain ⟨Sp',hu⟩ := flip_adj_tiling X ⟨A,B,x,y,hf,hp,rfl⟩
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ A
    rw [hf.2.2.2.1] at this
    simpa using this
  have hcards : U.card=T.card := by
    rw [flip_planar_tiles_count X hgp hcp hu Reached.root (by simpa using hn),
      flip_planar_tiles_count X hgp hcp ht Reached.root (by simpa using hn)]
  have hrem : T \ U={A,B} := flip_resplit_removed hf.1 hf.2.1 hpair
  have hNM : N ≠ M := by
    intro he
    have hm : x ∈ M := by simp [M,hx,hxy]
    rw [← he] at hm
    exact Finset.notMem_erase _ _ hm
  have hadd : U \ T={N,M} := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht'
      obtain ⟨htU,htT⟩ := Finset.mem_sdiff.mp ht'
      simp only [U,resplit,Finset.mem_insert,Finset.mem_erase] at htU
      simp only [Finset.mem_insert,Finset.mem_singleton,N,M]
      tauto
    · rw [Finset.card_pair hNM,Finset.card_sdiff_comm hcards,hrem,Finset.card_pair hf.2.2.1]
  obtain ⟨a,b,ha,hb,hab,hA,hB,hD⟩ := flip_face_pair hf
  have hpull := flip_face_current_splits X hgp ht hf hc
  have hqpull := (flip_alternative_splits X hgp hc hp).2
  have habsub : ({a,b} : Finset (Fin n)) ⊆ A ∪ B := by simp [Finset.insert_subset_iff,ha,hb]
  have hxysub : ({x,y} : Finset (Fin n)) ⊆ A ∪ B := by simp [Finset.insert_subset_iff,hx,hy]
  rw [hD] at hpull
  have he := dual_quad_split_sum X hgp hcp (A ∪ B) hc {a,b} {x,y}
    habsub hxysub hpull hqpull z hgen
  simp only [Finset.sum_pair hab,Finset.sum_pair hxy,← hA,← hB] at he
  apply Finset.sum_sdiff_eq_sum_sdiff_iff.mp
  rw [hrem,hadd,Finset.sum_pair hf.2.2.1,Finset.sum_pair hNM]
  change tileForm X A z+tileForm X B z=tileForm X N z+tileForm X M z
  dsimp only [N,M]
  linarith

lemma dual_flip_path_sum (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T U Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (hpath : Relation.ReflTransGen (FlipAdj X) T U) (z : Fin 2 → ℝ) (hgen : Generic X z) :
    unionForm X T z=unionForm X U z := by
  induction hpath with
  | refl => rfl
  | @tail V W path step ih =>
    obtain ⟨SpV,hV⟩ := flip_path_tiling X ht path
    exact ih.trans (dual_flip_sum X hgp hcp hV step z hgen)

end Laminar
