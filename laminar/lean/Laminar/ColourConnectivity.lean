/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourMonoCounts

noncomputable section
namespace Laminar
variable {n : ℕ}

@[simp] lemma monoGraph_adj {K : Finset (Finset (Fin n))} {c : Fin n → Bool} {a b : Fin n} :
    (monoGraph K c).Adj a b ↔ a ≠ b ∧ c a = c b ∧ ∃ T ∈ K, a ∈ T ∧ b ∈ T := by
  simp only [monoGraph, SimpleGraph.fromRel_adj]
  aesop

lemma monoGraph_mono {K L : Finset (Finset (Fin n))} {c : Fin n → Bool} (hKL : K ⊆ L) :
    monoGraph K c ≤ monoGraph L c := by
  intro a b hab
  obtain ⟨hne, hcol, T, hT, ha, hb⟩ := monoGraph_adj.mp hab
  exact monoGraph_adj.mpr ⟨hne, hcol, T, hKL hT, ha, hb⟩

lemma TetStack.mono_reachable {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (col : Bool)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hca : c a = col) (hcb : c b = col) :
    ((monoGraph K c).induce {x | c x = col}).Reachable ⟨a, hca⟩ ⟨b, hcb⟩ := by
  induction h generalizing a b with
  | @tile T hT =>
    by_cases hab : a = b
    · subst b
      exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      exact monoGraph_adj.mpr ⟨hab, hca.trans hcb.symm, T, by simp, ha, hb⟩
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, hu⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hU (hFU hm))
    have hcK := (balanced_insert_iff.mp hc).1
    have hstack := TetStack.stack h hp hF ⟨U, ⟨hU, hFU⟩, hu⟩
    have hs := hc.filter_card hstack (c p) (Finset.mem_insert_self (insert p F) K)
    simp [Finset.filter_insert, hpF] at hs
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (F.filter fun x => c x = c p).card by omega)
    obtain ⟨hqF, hqc⟩ := Finset.mem_filter.mp hq
    have hqS := h.tile_subset U hU (hFU hqF)
    have hqp : q ≠ p := fun he => hp (he ▸ hqS)
    have hle : (monoGraph K c).induce {x | c x = col} ≤
        (monoGraph (insert (insert p F) K) c).induce {x | c x = col} := by
      intro x y hxy
      exact monoGraph_mono (Finset.subset_insert _ _) hxy
    have old {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hca : c a = col) (hcb : c b = col) :
        ((monoGraph (insert (insert p F) K) c).induce {x | c x = col}).Reachable ⟨a, hca⟩ ⟨b, hcb⟩ :=
      (ih hcK ha hb hca hcb).mono hle
    rcases Finset.mem_insert.mp ha with haeq | haS <;> rcases Finset.mem_insert.mp hb with hbeq | hbS
    · subst a; subst b
      exact SimpleGraph.Reachable.rfl
    · subst a
      have hqcol := hqc.trans hca
      have hpq : ((monoGraph (insert (insert p F) K) c).induce {x | c x = col}).Adj ⟨p, hca⟩ ⟨q, hqcol⟩ :=
        monoGraph_adj.mpr ⟨hqp.symm, hqc.symm, insert p F, by simp, by simp, by simp [hqF]⟩
      exact hpq.reachable.trans (old hqS hbS hqcol hcb)
    · subst b
      have hqcol := hqc.trans hcb
      have hqp' : ((monoGraph (insert (insert p F) K) c).induce {x | c x = col}).Adj ⟨q, hqcol⟩ ⟨p, hcb⟩ :=
        monoGraph_adj.mpr ⟨hqp, hqc, insert p F, by simp, by simp [hqF], by simp⟩
      exact (old haS hqS hca hqcol).trans hqp'.reachable
    · exact old haS hbS hca hcb

lemma TetStack.mono_connected {K : Finset (Finset (Fin n))}
    (h : TetStack Finset.univ K) {c : Fin n → Bool} (hc : Balanced K c) (col : Bool) :
    ((monoGraph K c).induce {x | c x = col}).Connected := by
  obtain ⟨T, hT⟩ := h.nonempty
  have ht := hc.filter_card h col hT
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (T.filter fun x => c x = col).card by omega)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, ?_⟩
  intro b
  exact h.mono_reachable hc col (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_filter.mp ha).2 b.property

end Laminar
