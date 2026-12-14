/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackSeparators

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

abbrev PieceNode (X : Config n k) := {C : Finset (Fin n) // ∃ inh, Piece X C inh}

lemma pieceGraph_adj_iff (X : Config n k) (A B : PieceNode X) :
    (pieceGraph X).Adj A B ↔ A ≠ B ∧
      ∃ σ : Finset (Fin n), SeparatingIn X Finset.univ σ ∧ σ ⊆ A.1 ∧ σ ⊆ B.1 := by
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨σ, hs, hB, hA⟩ := h
      exact ⟨hne, σ, hs, hA, hB⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma separatorTiling_inherited_carrier (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : SeparatorTiling X C inh T Sp) (hF : F ∈ inh) :
    ∃ t ∈ T, F ⊆ t := by
  induction ht with
  | leaf h => exact ⟨_, Finset.mem_singleton_self _, (reached_inherited_supporting X hr F hF).1⟩
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    rcases inherited_child_side X hgp hr hw hF with hside | hside
    · obtain ⟨t, ht, hFt⟩ := ih₁ (Reached.split hr hw)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF, hside⟩))
      exact ⟨t, Finset.mem_union_left _ ht, hFt⟩
    · obtain ⟨t, ht, hFt⟩ := ih₂ (Reached.split hr (splitWitness_neg X hw))
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF, hside⟩))
      exact ⟨t, Finset.mem_union_right _ ht, hFt⟩

lemma separatorTiling_inherited_unique (X : Config n k) (hgp : GeneralPosition X)
    {C F a b : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : SeparatorTiling X C inh T Sp) (hF : F ∈ inh)
    (ha : a ∈ T) (hb : b ∈ T) (hFa : F ⊆ a) (hFb : F ⊆ b) : a = b := by
  induction ht with
  | leaf h => exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  | @split C τ inh T₁ T₂ Sp₁ Sp₂ g hs hw h₁ h₂ ih₁ ih₂ =>
    have hcross : ∀ {a b}, a ∈ T₁ → b ∈ T₂ → F ⊆ a → F ⊆ b → False := by
      intro a b ha hb hFa hFb
      have hsub := subset_both_children X
        (hFa.trans (separatorTiling_tile_subset X h₁ a ha))
        (hFb.trans (separatorTiling_tile_subset X h₂ b hb))
      have hFs := reached_inherited_supporting X hr F hF
      have he : F = τ := Finset.eq_of_subset_of_card_le hsub (by rw [hw.2.1, hFs.2.1])
      exact supporting_not_separating X hgp (he ▸ hFs) hs
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact ih₁ (Reached.split hr hw)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF,
          hFa.trans (separatorTiling_tile_subset X h₁ a ha)⟩)) ha hb
    · exact False.elim (hcross ha hb hFa hFb)
    · exact False.elim (hcross hb ha hFb hFa)
    · exact ih₂ (Reached.split hr (splitWitness_neg X hw))
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF,
          hFa.trans (separatorTiling_tile_subset X h₂ a ha)⟩)) ha hb

lemma separatorTiling_cross_carriers (X : Config n k) (hgp : GeneralPosition X)
    {C τ : Finset (Fin n)} {inh T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hr : SepReached X C inh) (hs : SeparatingIn X C τ)
    (hw : SplitWitness X C inh τ g)
    (h₁ : SeparatorTiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁)
    (h₂ : SeparatorTiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂) :
    ∃ A B : PieceNode X, A.1 ∈ T₁ ∧ B.1 ∈ T₂ ∧ A ≠ B ∧ τ ⊆ A.1 ∧ τ ⊆ B.1 := by
  obtain ⟨a, ha, hτa⟩ := separatorTiling_inherited_carrier X hgp
    (Reached.split (sepReached_reached X hr) hw) h₁ (Finset.mem_insert_self _ _)
  obtain ⟨b, hb, hτb⟩ := separatorTiling_inherited_carrier X hgp
    (Reached.split (sepReached_reached X hr) (splitWitness_neg X hw)) h₂ (Finset.mem_insert_self _ _)
  let A : PieceNode X := ⟨a, separatorTiling_tile_piece X (SepReached.split hr hs hw) h₁ a ha⟩
  let B : PieceNode X := ⟨b, separatorTiling_tile_piece X (SepReached.split hr hs (splitWitness_neg X hw)) h₂ b hb⟩
  refine ⟨A, B, ha, hb, ?_, hτa, hτb⟩
  intro he
  have he' : a = b := congrArg Subtype.val he
  have hsub := subset_both_children X (separatorTiling_tile_subset X h₁ a ha)
    (he'.symm ▸ separatorTiling_tile_subset X h₂ b hb)
  have := Finset.card_le_card hsub
  have := separatorTiling_tile_card X h₁ (child_card_lower X hw) a ha
  have := hw.2.1
  omega

lemma separator_two_pieces (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {σ : Finset (Fin n)} (hσ : SeparatingIn X Finset.univ σ) :
    ∃ A B : PieceNode X, A ≠ B ∧ σ ⊆ A.1 ∧ σ ⊆ B.1 ∧
      ∀ D : PieceNode X, σ ⊆ D.1 → D = A ∨ D = B := by
  obtain ⟨g, hw⟩ := reached_separating_admissible X hgp Reached.root hσ
  obtain ⟨T₁, Sp₁, h₁⟩ := separatorTiling_exists X hgp _ _ (Reached.split Reached.root hw)
  obtain ⟨T₂, Sp₂, h₂⟩ := separatorTiling_exists X hgp _ _ (Reached.split Reached.root (splitWitness_neg X hw))
  obtain ⟨A, B, hA, hB, hne, hσA, hσB⟩ := separatorTiling_cross_carriers X hgp SepReached.root hσ hw h₁ h₂
  refine ⟨A, B, hne, hσA, hσB, ?_⟩
  intro D hσD
  obtain ⟨inhD, hpD⟩ := D.property
  have hm := separatorTiling_piece_mem X hk hgp SepReached.root (SeparatorTiling.split hσ hw h₁ h₂)
    hpD (Finset.subset_univ _)
  rcases Finset.mem_union.mp hm with hm | hm
  · left
    apply Subtype.ext
    exact separatorTiling_inherited_unique X hgp (Reached.split Reached.root hw) h₁
      (Finset.mem_insert_self _ _) hm hA hσD hσA
  · right
    apply Subtype.ext
    exact separatorTiling_inherited_unique X hgp (Reached.split Reached.root (splitWitness_neg X hw)) h₂
      (Finset.mem_insert_self _ _) hm hB hσD hσB

lemma separatorTiling_reachable (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : SepReached X C inh) (ht : SeparatorTiling X C inh T Sp) :
    ∀ A B : PieceNode X, A.1 ∈ T → B.1 ∈ T → (pieceGraph X).Reachable A B := by
  induction ht with
  | leaf h =>
    intro A B hA hB
    have he : A = B := Subtype.ext ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm)
    subst B
    exact SimpleGraph.Reachable.refl _
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    obtain ⟨U, V, hU, hV, hne, hσU, hσV⟩ := separatorTiling_cross_carriers X hgp hr hs hw h₁ h₂
    have hadj : (pieceGraph X).Adj U V := (pieceGraph_adj_iff X U V).mpr
      ⟨hne, _, sepReached_separator_up X hgp hr hs, hσU, hσV⟩
    intro A B hA hB
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hB with hB | hB
    · exact ih₁ (SepReached.split hr hs hw) A B hA hB
    · exact (ih₁ (SepReached.split hr hs hw) A U hA hU).trans
        (hadj.reachable.trans (ih₂ (SepReached.split hr hs (splitWitness_neg X hw)) V B hV hB))
    · exact (ih₂ (SepReached.split hr hs (splitWitness_neg X hw)) A V hA hV).trans
        (hadj.symm.reachable.trans (ih₁ (SepReached.split hr hs hw) U B hU hB))
    · exact ih₂ (SepReached.split hr hs (splitWitness_neg X hw)) A B hA hB

lemma pieceGraph_connected (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (pieceGraph X).Connected := by
  obtain ⟨T, Sp, ht⟩ := separatorTiling_exists X hgp Finset.univ ∅ Reached.root
  have hT : T.Nonempty := Finset.card_pos.mp (by have := separatorTiling_card X hk hgp ht; omega)
  obtain ⟨t, htm⟩ := hT
  let A : PieceNode X := ⟨t, separatorTiling_tile_piece X SepReached.root ht t htm⟩
  letI : Nonempty (PieceNode X) := ⟨A⟩
  refine ⟨?_⟩
  intro B D
  obtain ⟨inhB, hB⟩ := B.property
  obtain ⟨inhD, hD⟩ := D.property
  exact separatorTiling_reachable X hgp SepReached.root ht B D
    (separatorTiling_piece_mem X hk hgp SepReached.root ht hB (Finset.subset_univ _))
    (separatorTiling_piece_mem X hk hgp SepReached.root ht hD (Finset.subset_univ _))

lemma graph_edge_eq_pair {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (A B : V)
    (h : ∀ v ∈ e.1, v = A ∨ v = B) : e.1 = s(A, B) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha := h a (Sym2.mem_mk_left _ _)
    have hb := h b (Sym2.mem_mk_right _ _)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (G.ne_of_adj he rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (G.ne_of_adj he rfl)

lemma pieceGraph_edge_card (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    Nat.card (pieceGraph X).edgeSet ≤ Nat.card {σ : Finset (Fin n) // SeparatingIn X Finset.univ σ} := by
  classical
  let Sep := {σ : Finset (Fin n) // SeparatingIn X Finset.univ σ}
  have witnesses : ∀ e : (pieceGraph X).edgeSet, ∃ σ : Sep, ∀ v ∈ e.1, σ.1 ⊆ v.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ A B =>
      obtain ⟨_, σ, hσ, hσA, hσB⟩ := (pieceGraph_adj_iff X A B).mp he
      refine ⟨⟨σ, hσ⟩, ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  let f : (pieceGraph X).edgeSet → Sep := fun e => (witnesses e).choose
  have hf (e : (pieceGraph X).edgeSet) : ∀ v ∈ e.1, (f e).1 ⊆ v.1 := (witnesses e).choose_spec
  apply Nat.card_le_card_of_injective f
  intro e₁ e₂ he
  obtain ⟨A, B, _, _, _, hAB⟩ := separator_two_pieces X hk hgp (f e₁).property
  have h1 : e₁.1 = s(A, B) := graph_edge_eq_pair (pieceGraph X) e₁ A B
    (fun v hv => hAB v (hf e₁ v hv))
  have h2 : e₂.1 = s(A, B) := graph_edge_eq_pair (pieceGraph X) e₂ A B
    (fun v hv => hAB v (he.symm ▸ hf e₂ v hv))
  exact Subtype.ext (h1.trans h2.symm)

theorem pieces_tree (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) : (pieceGraph X).IsTree := by
  have hconn := pieceGraph_connected X hk hgp
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  change Nat.card (PieceNode X) ≤ Nat.card (pieceGraph X).edgeSet + 1 at hlo
  have hhi := pieceGraph_edge_card X hk hgp
  have hc := pieces_ncard X hk hgp
  change Nat.card (PieceNode X) = Nat.card {σ : Finset (Fin n) // SeparatingIn X Finset.univ σ} + 1 at hc
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  change Nat.card (pieceGraph X).edgeSet + 1 = Nat.card (PieceNode X)
  omega

end Laminar
