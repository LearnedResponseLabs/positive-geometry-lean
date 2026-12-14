/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourOrbitCount

noncomputable section
namespace Laminar

lemma colour_symmetric_subsets_card {α : Type*} [Fintype α] [LinearOrder α] (f : α → α)
    (hf : Function.Involutive f) :
    ((Finset.univ : Finset (Finset α)).filter fun s => s.image f = s).card =
      2 ^ ((Finset.univ : Finset α).filter fun a => a ≤ f a).card := by
  classical
  let R := (Finset.univ : Finset α).filter fun a => a ≤ f a
  rw [show ((Finset.univ : Finset α).filter fun a => a ≤ f a) = R from rfl, ← Finset.card_powerset]
  let A := (Finset.univ : Finset (Finset α)).filter fun s => s.image f = s
  change A.card = R.powerset.card
  have hfix (t : Finset α) : (t ∪ t.image f).image f = t ∪ t.image f := by
    rw [Finset.image_union, Finset.image_image]
    have he : f ∘ f = id := funext hf
    rw [he, Finset.image_id, Finset.union_comm]
  have hclosed {s : Finset α} (hs : s.image f = s) {a : α} (ha : a ∈ s) : f a ∈ s := by
    rw [← hs]
    exact Finset.mem_image_of_mem f ha
  have left {s : Finset α} (hs : s ∈ A) : (s ∩ R) ∪ (s ∩ R).image f = s := by
    have hsfix := (Finset.mem_filter.mp hs).2
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro (⟨ha, _⟩ | ⟨b, ⟨hb, _⟩, rfl⟩)
      · exact ha
      · exact hclosed hsfix hb
    · intro ha
      by_cases hle : a ≤ f a
      · exact Or.inl ⟨ha, by simpa [R] using hle⟩
      · exact Or.inr ⟨f a, ⟨hclosed hsfix ha, by simpa [R, hf a] using (le_of_not_ge hle)⟩, hf a⟩
  have right {t : Finset α} (ht : t ∈ R.powerset) : (t ∪ t.image f) ∩ R = t := by
    have htR := Finset.mem_powerset.mp ht
    ext a
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨ha | ⟨b, hb, rfl⟩, haR⟩
      · exact ha
      · have hbR := (Finset.mem_filter.mp (htR hb)).2
        have hfaR := (Finset.mem_filter.mp haR).2
        have he : f b = b := le_antisymm (by simpa [hf b] using hfaR) hbR
        simpa [he] using hb
    · intro ha
      exact ⟨Or.inl ha, htR ha⟩
  exact Finset.card_bij' (fun s _ => s ∩ R) (fun t _ => t ∪ t.image f)
    (fun s hs => Finset.mem_powerset.mpr Finset.inter_subset_right)
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix t⟩)
    (fun s hs => left hs) (fun t ht => right ht)

lemma colour_fin_rev_representatives (k : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter fun a => a ≤ a.rev).card = (k + 1) / 2 := by
  classical
  have he : (Finset.univ : Finset (Fin ((k + 1) / 2))).card =
      ((Finset.univ : Finset (Fin k)).filter fun a => a ≤ a.rev).card := by
    apply Finset.card_bij (fun a _ => (⟨a.val, by have := a.isLt; omega⟩ : Fin k))
    · intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.le_def, Fin.val_rev]
      have := a.isLt
      omega
    · intro a ha b hb he
      exact Fin.ext (congrArg (fun x : Fin k => x.val) he)
    · intro a ha
      have hle := (Finset.mem_filter.mp ha).2
      simp only [Fin.le_def, Fin.val_rev] at hle
      have hal : a.val < (k + 1) / 2 := by have := a.isLt; omega
      exact ⟨⟨a.val, hal⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simpa using he.symm

lemma colour_fin_rev_fixed_subsets_card (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k))).filter fun s => s.image Fin.rev = s).card = 2 ^ ((k + 1) / 2) := by
  rw [colour_symmetric_subsets_card Fin.rev (fun a => Fin.rev_rev a), colour_fin_rev_representatives]

end Laminar
