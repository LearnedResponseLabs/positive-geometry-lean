/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourFaces

noncomputable section
namespace Laminar
variable {n : ℕ}

def colourBoundary (K : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun F => F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T

@[simp] lemma mem_colourBoundary {K : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ colourBoundary K ↔ F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T := by
  classical
  simp [colourBoundary]

lemma colourBoundary_stack {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hFc : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T) :
    colourBoundary (insert (insert p F) K) = (colourBoundary K).erase F ∪ colourNewFaces 2 F p := by
  classical
  obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
  have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
  have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
  have hold (A : Finset (Fin n)) (hA : p ∈ A) : ∀ T ∈ K, ¬ A ⊆ T := by
    intro T hT hAT
    exact hp (h.tile_subset T hT (hAT hA))
  have hsame (A : Finset (Fin n)) (hAc : A.card = 3) (hpA : p ∉ A) :
      A ⊆ insert p F ↔ A = F := by
    constructor
    · intro hAF
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        exact (Finset.mem_insert.mp (hAF ha)).resolve_left (fun he => hpA (he ▸ ha))
      · omega
    · rintro rfl
      exact Finset.subset_insert _ _
  ext A
  rw [mem_colourBoundary, Finset.mem_union, Finset.mem_erase, mem_colourBoundary,
    colourNewFaces_spec hpF]
  constructor
  · rintro ⟨hAc, T, ⟨hT, hAT⟩, ht⟩
    by_cases hpA : p ∈ A
    · right
      have hTeq : T = insert p F := (Finset.mem_insert.mp hT).resolve_right (fun hm => hold A hpA T hm hAT)
      exact ⟨hpA, hTeq ▸ hAT, hAc⟩
    · left
      have hAF : A ≠ F := by
        intro he
        subst A
        have h1 := ht U ⟨Finset.mem_insert_of_mem hUK, hFU⟩
        have h2 := ht (insert p F) ⟨Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
        exact hnew ((h2.trans h1.symm) ▸ hUK)
      refine ⟨hAF, hAc, T, ⟨?_, hAT⟩, ?_⟩
      · exact (Finset.mem_insert.mp hT).resolve_left (fun he => hAF ((hsame A hAc hpA).mp (he ▸ hAT)))
      · intro V hV
        exact ht V ⟨Finset.mem_insert_of_mem hV.1, hV.2⟩
  · rintro (⟨hAF, hAc, T, ⟨hT, hAT⟩, ht⟩ | ⟨hpA, hAnew, hAc⟩)
    · refine ⟨hAc, T, ⟨Finset.mem_insert_of_mem hT, hAT⟩, ?_⟩
      intro V hV
      rcases Finset.mem_insert.mp hV.1 with rfl | hVK
      · have hpA : p ∉ A := fun hm => hp (h.tile_subset T hT (hAT hm))
        exact False.elim (hAF ((hsame A hAc hpA).mp hV.2))
      · exact ht V ⟨hVK, hV.2⟩
    · refine ⟨hAc, insert p F, ⟨Finset.mem_insert_self _ _, hAnew⟩, ?_⟩
      intro V hV
      exact (Finset.mem_insert.mp hV.1).resolve_right (fun hVK => hold A hpA V hVK hV.2)

lemma TetStack.boundary_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : (colourBoundary K).card + 4 = 2 * S.card := by
  classical
  induction h with
  | @tile T hc =>
    have he : colourBoundary {T} = T.powersetCard 3 := by
      ext F
      simp only [mem_colourBoundary, Finset.mem_powersetCard, Finset.mem_singleton, ExistsUnique]
      aesop
    rw [he, Finset.card_powersetCard, hc]
    decide
  | @stack S F K p h hp hFc hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
    have hBF : F ∈ colourBoundary K := mem_colourBoundary.mpr ⟨hFc, U, ⟨hUK, hFU⟩, huniq⟩
    have hdis : Disjoint ((colourBoundary K).erase F) (colourNewFaces 2 F p) := by
      apply Finset.disjoint_left.mpr
      intro A hA hnew
      obtain ⟨_, U, ⟨hU, hAU⟩, _⟩ := mem_colourBoundary.mp (Finset.mem_of_mem_erase hA)
      have hpA := (colourNewFaces_spec hpF).mp hnew
      exact hp (h.tile_subset U hU (hAU hpA.1))
    rw [colourBoundary_stack h hp hFc ⟨U, ⟨hUK, hFU⟩, huniq⟩,
      Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hBF,
      colourNewFaces_card hpF, hFc, Finset.card_insert_of_notMem hp]
    norm_num [Nat.choose]
    have := Finset.card_pos.mpr ⟨F, hBF⟩
    omega

theorem tetStack_boundary_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {F : Finset (Fin n) | F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T}.ncard = 2 * n - 4 := by
  have he : {F : Finset (Fin n) | F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T} = ↑(colourBoundary K) := by
    ext F; simp
  rw [he, Set.ncard_coe_finset]
  have hh := h.boundary_card
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  omega

end Laminar
