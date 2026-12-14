/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.FlowGraph
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def spikeSet {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E)) : Finset (Fin E) :=
  Finset.univ.filter fun q => ∃ k, spikeLabel gs q.val = some k ∧
    k ∈ labelsOdd gs (T.filter fun e => e < q)

def liftEdges {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E)) : Finset (Fin E) :=
  T ∪ spikeSet gs T

lemma move_classification {N : ℕ} (gs : List (Fin (2*N))) (e : ℕ) (he : e < gs.length) :
    EdgeMove gs e ∨ ∃ k, spikeLabel gs e = some k := by
  let g := gs[e]
  have hget : gs[e]? = some g := List.getElem?_eq_getElem he
  by_cases hg : g.val%2=0
  · right
    refine ⟨⟨g.val/2,by have := g.isLt; omega⟩,?_⟩
    simp [spikeLabel,hget,hg]
  · left
    have hg1 : g.val%2=1 := by omega
    simp [EdgeMove,hget,hg1]

lemma spike_not_edge {N : ℕ} (gs : List (Fin (2*N))) (e : ℕ) (k : Fin N)
    (hs : spikeLabel gs e = some k) : ¬ EdgeMove gs e := by
  unfold spikeLabel at hs
  cases h : gs[e]? with
  | none => simp [h] at hs
  | some g =>
    rw [h] at hs
    by_cases hg : g.val%2=0
    · have hn : ¬g.val%2=1 := by omega
      simp [EdgeMove,h,hn]
    · simp [hg] at hs

lemma spikeSet_not_edge {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E))
    (e : Fin E) (he : e ∈ spikeSet gs T) : ¬ EdgeMove gs e.val := by
  obtain ⟨k,hk,_⟩ := (Finset.mem_filter.mp he).2
  exact spike_not_edge gs e.val k hk

lemma edgeMoves_edgeOnly {N E : ℕ} (gs : List (Fin (2*N))) (F : Finset (Fin E)) :
    ∀ e ∈ edgeMoves gs F, EdgeMove gs e.val := by
  intro e he; exact (Finset.mem_filter.mp he).2

lemma edgeMoves_lift {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E))
    (hT : ∀ e ∈ T, EdgeMove gs e.val) : edgeMoves gs (liftEdges gs T) = T := by
  ext e
  simp only [edgeMoves,liftEdges,Finset.mem_filter,Finset.mem_union]
  have heT := hT e
  have hsp := spikeSet_not_edge gs T e
  tauto

lemma mem_spikeSet_of_label {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E))
    (q : Fin E) (k : Fin N) (hs : spikeLabel gs q.val = some k) :
    q ∈ spikeSet gs T ↔ k ∈ labelsOdd gs (T.filter fun e => e < q) := by
  simp [spikeSet,hs]

lemma lift_forced {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E))
    (hT : ∀ e ∈ T, EdgeMove gs e.val) : SpikeForced gs (liftEdges gs T) := by
  intro q k hs
  rw [edgeMoves_lift gs T hT]
  have hqT : q ∉ T := by intro he; exact spike_not_edge gs q.val k hs (hT q he)
  simp only [liftEdges,Finset.mem_union,hqT,false_or,mem_spikeSet_of_label gs T q k hs]

lemma reconstruct_edges {N E : ℕ} (gs : List (Fin (2*N))) (F : Finset (Fin E))
    (hF : ∀ e ∈ F, e.val < gs.length) (hE : E ≤ gs.length) (hf : SpikeForced gs F) :
    F = liftEdges gs (edgeMoves gs F) := by
  ext e
  have he : e.val < gs.length := e.isLt.trans_le hE
  rcases move_classification gs e.val he with hedge | ⟨k,hsp⟩
  · have hnot : e ∉ spikeSet gs (edgeMoves gs F) := by
      intro hs; exact spikeSet_not_edge gs _ e hs hedge
    simp only [liftEdges,Finset.mem_union,hnot,or_false]
    simp only [edgeMoves,Finset.mem_filter,hedge,and_true]
  · have hne := spike_not_edge gs e.val k hsp
    simp only [liftEdges,Finset.mem_union,edgeMoves,Finset.mem_filter,hne,and_false,false_or]
    rw [mem_spikeSet_of_label gs _ e k hsp]
    exact hf e k hsp

lemma edge_spike_disjoint {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E))
    (hT : ∀ e ∈ T, EdgeMove gs e.val) : Disjoint T (spikeSet gs T) := by
  apply Finset.disjoint_left.mpr
  intro e he hs
  exact spikeSet_not_edge gs T e hs (hT e he)

lemma Z_monomials_candidate {N : ℕ} (hN : 2 ≤ N) (gs : List (Fin (2*N))) (S : Finset (Fin N)) :
    Z (buildGraph N gs) (S.image (buildGraph N gs).boundary) = zFormula N gs S := by
  let E := (buildGraph N gs).edgeCount
  have hE : E = gs.length := build_edgeCount N gs
  have hbound (F : Finset (Fin E)) : ∀ e ∈ F, e.val < gs.length := by
    intro e he; exact e.isLt.trans_eq hE
  have completed (F : Finset (Fin E)) (hf : oddVertices (buildGraph N gs) F = S.image (buildGraph N gs).boundary) :
      labelsOdd gs (edgeMoves gs F) = S ∧ SpikeForced gs F := (subgraph_choices hN gs F S).mp hf
  unfold Z zFormula
  apply Finset.sum_bij (fun F _ => edgeMoves gs F)
  · intro F hF
    have hf := (Finset.mem_filter.mp hF).2
    have hc := completed F hf
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨edgeMoves_edgeOnly gs F,hc.1⟩
  · intro F hF F' hF' heq
    have hc := completed F (Finset.mem_filter.mp hF).2
    have hc' := completed F' (Finset.mem_filter.mp hF').2
    rw [reconstruct_edges gs F (hbound F) hE.le hc.2,
      reconstruct_edges gs F' (hbound F') hE.le hc'.2,heq]
  · intro T hT
    obtain ⟨hTedge,hTS⟩ := (Finset.mem_filter.mp hT).2
    let F := liftEdges gs T
    have hFe : edgeMoves gs F = T := edgeMoves_lift gs T hTedge
    have hf : oddVertices (buildGraph N gs) F = S.image (buildGraph N gs).boundary := by
      apply (subgraph_choices hN gs F S).mpr
      exact ⟨hFe ▸ hTS,lift_forced gs T hTedge⟩
    refine ⟨F,?_,hFe⟩
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and,hf]
  · intro F hF
    have hc := completed F (Finset.mem_filter.mp hF).2
    have hre := reconstruct_edges gs F (hbound F) hE.le hc.2
    change (∏ e ∈ F, MvPolynomial.X e) =
      (∏ e ∈ edgeMoves gs F, MvPolynomial.X e) * ∏ e ∈ spikeSet gs (edgeMoves gs F), MvPolynomial.X e
    conv_lhs => rw [hre]
    exact Finset.prod_union (edge_spike_disjoint gs _ (edgeMoves_edgeOnly gs F))

end OG.L4
