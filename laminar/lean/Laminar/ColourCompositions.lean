/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSymmetricSets

noncomputable section
namespace Laminar

def colourCompositions (L : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (Composition.blocks : Composition L → List ℕ)

@[simp] lemma mem_colourCompositions {L : ℕ} {l : List ℕ} :
    l ∈ colourCompositions L ↔ l ∈ compositions L := by
  classical
  simp only [colourCompositions, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rintro ⟨hp, hs⟩
    exact ⟨⟨l, fun hx => hp _ hx, hs⟩, rfl⟩

lemma colourCompositions_card (L : ℕ) : (colourCompositions L).card = 2 ^ (L - 1) := by
  classical
  rw [colourCompositions, Finset.card_image_of_injective _ (fun c d he => Composition.ext he),
    Finset.card_univ, composition_card]

def colourCutsEquiv (L : ℕ) : Composition L ≃ Finset (Fin (L - 1)) :=
  (compositionEquiv L).trans (compositionAsSetEquiv L)

lemma colourCuts_mem {L : ℕ} (c : Composition L) (x : Fin (L - 1)) :
    x ∈ colourCutsEquiv L c ↔ ∃ i ≤ c.blocks.length, (c.blocks.take i).sum = 1 + x.val := by
  classical
  change x ∈ ({i : Fin (L - 1) | (⟨1 + i.val, by have := i.isLt; omega⟩ : Fin (L + 1)) ∈ c.boundaries} : Set _).toFinset ↔ _
  rw [Set.mem_toFinset]
  change (⟨1 + x.val, by have := x.isLt; omega⟩ : Fin (L + 1)) ∈ c.boundaries ↔ _
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, he⟩
    refine ⟨i.val, by simpa [Composition.length] using Nat.le_of_lt_succ i.isLt, ?_⟩
    exact congrArg Fin.val he
  · rintro ⟨i, hi, he⟩
    refine ⟨⟨i, by simpa [Composition.length] using Nat.lt_succ_of_le hi⟩, ?_⟩
    exact Fin.ext he

lemma colourCuts_reflect {L : ℕ} (c : Composition L) {x : Fin (L - 1)}
    (hx : x ∈ colourCutsEquiv L c) : x.rev ∈ colourCutsEquiv L c.reverse := by
  obtain ⟨i, hi, hsum⟩ := (colourCuts_mem c x).mp hx
  apply (colourCuts_mem c.reverse x.rev).mpr
  refine ⟨c.blocks.length - i, ?_, ?_⟩
  · simp only [Composition.reverse, List.length_reverse]
    omega
  · change (c.blocks.reverse.take (c.blocks.length - i)).sum = 1 + x.rev.val
    rw [← List.reverse_drop, List.sum_reverse]
    have hs := List.sum_take_add_sum_drop c.blocks i
    have hc := c.blocks_sum
    have hxl := x.isLt
    simp only [Fin.val_rev]
    omega

lemma colourCuts_reverse {L : ℕ} (c : Composition L) :
    colourCutsEquiv L c.reverse = (colourCutsEquiv L c).image Fin.rev := by
  classical
  ext x
  constructor
  · intro hx
    have hr := colourCuts_reflect c.reverse hx
    rw [Composition.reverse_reverse] at hr
    exact Finset.mem_image.mpr ⟨x.rev, hr, Fin.rev_rev x⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact colourCuts_reflect c hy

def colourPalEquiv (L : ℕ) : {c : Composition L // c.reverse = c} ≃
    {s : Finset (Fin (L - 1)) // s.image Fin.rev = s} where
  toFun c := ⟨colourCutsEquiv L c.val, by rw [← colourCuts_reverse, c.property]⟩
  invFun s := ⟨(colourCutsEquiv L).symm s.val, by
    apply (colourCutsEquiv L).injective
    rw [colourCuts_reverse, Equiv.apply_symm_apply, s.property]⟩
  left_inv c := by apply Subtype.ext; exact (colourCutsEquiv L).symm_apply_apply c.val
  right_inv s := by apply Subtype.ext; exact (colourCutsEquiv L).apply_symm_apply s.val

lemma colourCompositions_pal_card {L : ℕ} (hL : 1 ≤ L) :
    ((colourCompositions L).filter fun l => l.reverse = l).card = 2 ^ (L / 2) := by
  classical
  have himage : ((colourCompositions L).filter fun l => l.reverse = l) =
      ((Finset.univ : Finset (Composition L)).filter fun c => c.reverse = c).image Composition.blocks := by
    ext l
    simp only [colourCompositions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, rfl⟩, hc⟩
      exact ⟨c, Composition.ext hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, congrArg Composition.blocks hc⟩
  rw [himage, Finset.card_image_of_injective _ (fun c d he => Composition.ext he),
    ← Fintype.card_subtype, Fintype.card_congr (colourPalEquiv L), Fintype.card_subtype,
    colour_fin_rev_fixed_subsets_card]
  congr 1
  omega

theorem compositions_reversal_ncard {L : ℕ} (hL : 1 ≤ L) :
    {O : Set (List ℕ) | ∃ l ∈ compositions L, O = {l, l.reverse}}.ncard = (2 ^ (L - 1) + 2 ^ (L / 2)) / 2 := by
  classical
  have he : {O : Set (List ℕ) | ∃ l ∈ compositions L, O = {l, l.reverse}} =
      ↑((colourCompositions L).image fun l => ({l, l.reverse} : Set (List ℕ))) := by
    ext O
    simp only [Finset.mem_coe, Finset.mem_image, mem_colourCompositions, Set.mem_setOf_eq]
    exact ⟨fun ⟨l, hl, he⟩ => ⟨l, hl, he.symm⟩, fun ⟨l, hl, he⟩ => ⟨l, hl, he.symm⟩⟩
  rw [he, Set.ncard_coe_finset]
  have hh := colour_involution_orbit_card (colourCompositions L) List.reverse List.reverse_reverse (by
    intro l hl
    rw [mem_colourCompositions] at hl ⊢
    exact ⟨fun x hx => hl.1 x (List.mem_reverse.mp hx), by simpa using hl.2⟩)
  have hsum : ((colourCompositions L).image fun l => ({l, l.reverse} : Set (List ℕ))).card * 2 =
      (colourCompositions L).card + ((colourCompositions L).filter fun l => l.reverse = l).card := by
    convert hh using 1
    apply congrArg ((colourCompositions L).card + ·)
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter]
  rw [colourCompositions_card, colourCompositions_pal_card hL] at hsum
  omega

end Laminar
