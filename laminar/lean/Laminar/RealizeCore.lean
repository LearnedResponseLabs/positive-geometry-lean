/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSix

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma realize_colour_card_sum (S : Finset (Fin n)) (c : Fin n → Bool) :
    (S.filter fun i => c i = true).card + (S.filter fun i => c i = false).card = S.card := by
  simpa only [Bool.not_eq_true] using Finset.card_filter_add_card_filter_not (s := S) (fun i => c i = true)

lemma realize_colour_card_insert (S : Finset (Fin n)) (c : Fin n → Bool) (p : Fin n)
    (hp : p ∉ S) (b : Bool) :
    ((insert p S).filter fun i => c i = b).card = (S.filter fun i => c i = b).card + if c p = b then 1 else 0 := by
  by_cases hb : c p = b <;> simp [Finset.filter_insert, hb, hp]

lemma realize_colour_card_lower {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (b : Bool) :
    2 ≤ (S.filter fun i => c i = b).card := by
  obtain ⟨T, hT⟩ := h.nonempty
  calc 2 = (T.filter fun i => c i = b).card := (hc.filter_card h b hT).symm
       _ ≤ _ := Finset.card_le_card (Finset.filter_subset_filter _ (h.tile_subset T hT))

/-- Both colour classes of size at least three are already witnessed in a six-label
subfill which can be stacked first. -/
lemma realize_six_core {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c)
    (ht : 3 ≤ (S.filter fun i => c i = true).card) (hf : 3 ≤ (S.filter fun i => c i = false).card) :
    ∃ A B, TetStack A B ∧ A.card = 6 ∧ Balanced B c ∧
      (A.filter fun i => c i = true).card = 3 ∧ RealizeGrowth A B S K := by
  induction h with
  | @tile T hT =>
    have hh := realize_colour_card_sum T c
    omega
  | @stack S F K p h hp hF hu ih =>
    have hcK : Balanced K c := fun T hT => hc T (Finset.mem_insert_of_mem hT)
    by_cases hlarge : 3 ≤ (S.filter fun i => c i = true).card ∧ 3 ≤ (S.filter fun i => c i = false).card
    · obtain ⟨A, B, hA, hAc, hcB, hAt, hg⟩ := ih hcK hlarge.1 hlarge.2
      exact ⟨A, B, hA, hAc, hcB, hAt, RealizeGrowth.stack hg hp hF hu⟩
    · have hminT := realize_colour_card_lower h hcK true
      have hminF := realize_colour_card_lower h hcK false
      have hnewT := realize_colour_card_insert S c p hp true
      have hnewF := realize_colour_card_insert S c p hp false
      have htwo : (S.filter fun i => c i = c p).card = 2 := by
        cases hcp : c p <;> simp only [hcp, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hnewT hnewF ⊢ <;> omega
      have hsum := realize_colour_card_sum (insert p S) c
      have hSc : 5 ≤ S.card := by rw [Finset.card_insert_of_notMem hp] at hsum; omega
      obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
      have groot := realize_growth_root h hUK
      obtain ⟨C, D, g₁, g₂, hCc⟩ := groot.cut 5 (by rw [h.tile_card U hUK]; omega) hSc
      have hC : TetStack C D := g₁.tetStack (TetStack.tile (h.tile_card U hUK))
      have hUD : U ∈ D := g₁.tiles (Finset.mem_singleton_self U)
      have hcD : Balanced D c := fun T hT => hcK T (g₂.tiles hT)
      have hfaceD : ∃! T, T ∈ D ∧ F ⊆ T := by
        refine ⟨U, ⟨hUD, hFU⟩, ?_⟩
        intro T hT
        exact huniq T ⟨g₂.tiles hT.1, hT.2⟩
      have hpC : p ∉ C := fun hm => hp (g₂.labels hm)
      have hcap := TetStack.stack hC hpC hF hfaceD
      have hcp2 : (C.filter fun i => c i = c p).card = 2 := by
        have hl := realize_colour_card_lower hC hcD (c p)
        have hu := Finset.card_le_card (Finset.filter_subset_filter (fun i => c i = c p) g₂.labels)
        omega
      have hCsum := realize_colour_card_sum C c
      have hCnew := realize_colour_card_insert C c p hpC true
      have hcap3 : ((insert p C).filter fun i => c i = true).card = 3 := by
        cases hpc : c p <;> simp only [hpc, Bool.false_eq_true, ↓reduceIte] at hcp2 hCnew <;> omega
      have gcap := g₂.cap_early hC hp hF ⟨U, hUD, hFU⟩ ⟨U, ⟨hUK, hFU⟩, huniq⟩
      refine ⟨insert p C, insert (insert p F) D, hcap, ?_, ?_, hcap3, gcap⟩
      · rw [Finset.card_insert_of_notMem hpC, hCc]
      · intro T hT
        exact hc T (gcap.tiles hT)

lemma realize_large_classes_block {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c)
    (ht : 3 ≤ (S.filter fun i => c i = true).card) (hf : 3 ≤ (S.filter fun i => c i = false).card) :
    ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K ∧ ¬ SeparableOn X S c := by
  obtain ⟨A, B, hA, hAc, hcB, hAt, g⟩ := realize_six_core h hc ht hf
  obtain ⟨X, hgp, hstack, hb⟩ := realize_six_block hA hAc hcB hAt
  exact g.keep_block hA X hgp hstack hb

lemma realize_class_two_spineColouring {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) (b : Bool)
    (h2 : (Finset.univ.filter fun i => c i = b).card = 2) : SpineColouring K c := by
  have hncard : {i | c i = b}.ncard = 2 := by
    have he : {i | c i = b} = ((Finset.univ.filter fun i => c i = b) : Set (Fin n)) := by ext i; simp
    rw [he, Set.ncard_coe_finset]
    exact h2
  obtain ⟨a, d, had, he⟩ := (class_two_iff_spine h hc b).mp hncard
  have ha : c a = b := by
    have hm : a ∈ ({i | c i = b} : Set (Fin n)) := he.symm ▸ (by simp : a ∈ ({a,d} : Set (Fin n)))
    exact hm
  refine ⟨a, d, had, ?_⟩
  intro i
  rw [ha]
  exact Set.ext_iff.mp he i

theorem separable_forall_iff_spineColouring {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) :
    (∀ X : Config n 3, Realizes X K → Separable X c) ↔ SpineColouring K c := by
  constructor
  · intro hs
    by_contra hn
    have hbig (b : Bool) : 3 ≤ (Finset.univ.filter fun i => c i = b).card := by
      have hlo := realize_colour_card_lower hK hc b
      have hne : (Finset.univ.filter fun i => c i = b).card ≠ 2 :=
        fun he => hn (realize_class_two_spineColouring hK hc b he)
      omega
    obtain ⟨X, hgp, hstack, hb⟩ := realize_large_classes_block hK hc (hbig true) (hbig false)
    exact hb ((realize_separableOn_univ X c).mpr (hs X ⟨hgp, hstack⟩))
  · exact realize_spineColouring_forall

end Laminar
