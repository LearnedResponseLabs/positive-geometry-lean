/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourConnectivity

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colour_induce_edge_card (K : Finset (Finset (Fin n))) (c : Fin n → Bool) (col : Bool) :
    Nat.card ((monoGraph K c).induce {x | c x = col}).edgeSet = (colourMonoEdges K c col).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  let G := (monoGraph K c).induce {x | c x = col}
  apply Finset.card_bij (fun e _ => e.toFinset.image (fun a : {x // c x = col} => a.val))
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (monoGraph K c).Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp he
      obtain ⟨hab, hcol, T, hT, ha, hb⟩ := monoGraph_adj.mp hadj
      simp only [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton, mem_colourMonoEdges]
      refine ⟨Finset.card_pair hab, ⟨T, hT, by simp [Finset.insert_subset_iff, ha, hb]⟩, ?_⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq] using And.intro a.property b.property
  · intro e he f hf heq
    have hfin : e.toFinset = f.toFinset := Finset.image_injective Subtype.val_injective heq
    apply Sym2.ext
    intro x
    simpa using Finset.ext_iff.mp hfin x
  · intro e he
    obtain ⟨hec, ⟨T, hT, heT⟩, hcol⟩ := mem_colourMonoEdges.mp he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec
    let a' : {x // c x = col} := ⟨a, hcol a (by simp)⟩
    let b' : {x // c x = col} := ⟨b, hcol b (by simp)⟩
    refine ⟨s(a', b'), ?_, ?_⟩
    · apply SimpleGraph.mem_edgeFinset.mpr
      change (monoGraph K c).Adj a b
      exact monoGraph_adj.mpr ⟨hab, a'.property.trans b'.property.symm, T, hT,
        heT (by simp), heT (by simp)⟩
    · simp [Sym2.toFinset_mk_eq, a', b']

theorem mono_isTree {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) (col : Bool) : ((monoGraph K c).induce {a | c a = col}).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨h.mono_connected hc col, ?_⟩
  rw [colour_induce_edge_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h.monoEdges_card hc col

end Laminar
