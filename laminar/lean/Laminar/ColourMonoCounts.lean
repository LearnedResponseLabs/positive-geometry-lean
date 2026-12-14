/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourFaces
import Laminar.ColourExtend

noncomputable section
namespace Laminar
variable {n : ℕ}

def colourPairEdges (p : Fin n) (F : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.image fun a => {p, a}

lemma colourPairEdges_card {p : Fin n} {F : Finset (Fin n)} (hp : p ∉ F) :
    (colourPairEdges p F).card = F.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  have hpa : a ≠ p := fun he => hp (he ▸ ha)
  have hpb : b ≠ p := fun he => hp (he ▸ hb)
  have hh := congrArg (fun A : Finset (Fin n) => A.erase p) he
  simpa [hpa, hpb, Ne.symm hpa, Ne.symm hpb] using hh

lemma colourNewFaces_one (F : Finset (Fin n)) (p : Fin n) :
    colourNewFaces 1 F p = colourPairEdges p F := by
  classical
  ext A
  simp only [colourNewFaces, colourPairEdges, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨B, ⟨hBF, hBc⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hBc
    exact ⟨a, hBF (by simp), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨{a}, ⟨by simpa, by simp⟩, rfl⟩

def colourMonoEdges (K : Finset (Finset (Fin n))) (c : Fin n → Bool) (col : Bool) : Finset (Finset (Fin n)) :=
  (colourFaces 2 K).filter fun e => ∀ a ∈ e, c a = col

@[simp] lemma mem_colourMonoEdges {K : Finset (Finset (Fin n))} {c : Fin n → Bool} {col : Bool} {e : Finset (Fin n)} :
    e ∈ colourMonoEdges K c col ↔ e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∀ a ∈ e, c a = col := by
  simp only [colourMonoEdges, Finset.mem_filter, mem_colourFaces, and_assoc]

lemma colourPairEdges_filter (p : Fin n) (F : Finset (Fin n)) (c : Fin n → Bool) (col : Bool) :
    ((colourPairEdges p F).filter fun e => ∀ a ∈ e, c a = col) =
      if c p = col then colourPairEdges p (F.filter fun a => c a = col) else ∅ := by
  classical
  by_cases hp : c p = col
  · rw [if_pos hp]
    ext e
    simp only [colourPairEdges, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩
      exact ⟨a, ⟨ha, hc a (by simp)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using And.intro hp hc⟩
  · rw [if_neg hp]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hc⟩ := Finset.mem_filter.mp he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact hp (hc p (by simp))

lemma TetStack.monoEdges_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (col : Bool) :
    (colourMonoEdges K c col).card + 1 = (S.filter fun a => c a = col).card := by
  classical
  induction h with
  | @tile T hT =>
    have hEq : colourMonoEdges {T} c col = (T.filter fun a => c a = col).powersetCard 2 := by
      ext e
      simp only [mem_colourMonoEdges, Finset.mem_singleton, exists_eq_left, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hec, heT, hcol⟩
        exact ⟨fun a ha => Finset.mem_filter.mpr ⟨heT ha, hcol a ha⟩, hec⟩
      · rintro ⟨he, hec⟩
        exact ⟨hec, fun a ha => (Finset.mem_filter.mp (he ha)).1,
          fun a ha => (Finset.mem_filter.mp (he ha)).2⟩
    rw [hEq, Finset.card_powersetCard, hc.filter_card (TetStack.tile hT) col (by simp)]
    decide
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, hu⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hU (hFU hm))
    have hcK := (balanced_insert_iff.mp hc).1
    have hstack := TetStack.stack h hp hF ⟨U, ⟨hU, hFU⟩, hu⟩
    have hs := hc.filter_card hstack (c p) (Finset.mem_insert_self (insert p F) K)
    simp [Finset.filter_insert, hpF] at hs
    have hdis : Disjoint ((colourFaces 2 K).filter fun e => ∀ a ∈ e, c a = col)
        ((colourNewFaces 1 F p).filter fun e => ∀ a ∈ e, c a = col) :=
      (colourFaces_disjoint_new (r := 1) h hp).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    change ((colourFaces 2 (insert (insert p F) K)).filter _).card + 1 = _
    rw [show 2 = 1 + 1 from rfl, colourFaces_stack h hp ⟨U, hU, hFU⟩, Finset.filter_union,
      Finset.card_union_of_disjoint hdis, colourNewFaces_one, colourPairEdges_filter]
    have hi := ih hcK
    change ((colourFaces 2 K).filter _).card + 1 = _ at hi
    by_cases hpc : c p = col
    · rw [if_pos hpc, colourPairEdges_card (fun hm => hpF (Finset.mem_filter.mp hm).1),
        Finset.filter_insert, if_pos hpc, Finset.card_insert_of_notMem (by simp [hp])]
      rw [hpc] at hs
      omega
    · rw [if_neg hpc, Finset.card_empty, Finset.filter_insert, if_neg hpc]
      simpa using hi

end Laminar
