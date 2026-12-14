/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourBasic

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma Balanced.congr_on {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c d : Fin n → Bool} (hc : Balanced K c) (he : ∀ a ∈ S, c a = d a) :
    Balanced K d := by
  intro T hT
  have hfilter : (T.filter fun a => c a = true) = T.filter fun a => d a = true := by
    apply Finset.filter_congr
    intro a ha
    rw [he a (h.tile_subset T hT ha)]
  rw [← hfilter]
  exact hc T hT

lemma Balanced.face_count {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (hF : F.card = 3)
    (hFK : ∃ T ∈ K, F ⊆ T) :
    (F.filter fun a => c a = true).card = 1 ∨ (F.filter fun a => c a = true).card = 2 := by
  classical
  obtain ⟨T, hT, hFT⟩ := hFK
  have hle (col : Bool) : (F.filter fun a => c a = col).card ≤ 2 := by
    simpa [hc.filter_card h col hT] using Finset.card_le_card (Finset.filter_subset_filter (fun a => c a = col) hFT)
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun a => c a = true)
  simp only [Bool.not_eq_true] at hsum
  have := hle true
  have := hle false
  omega

def colourExtend (p : Fin n) (F : Finset (Fin n)) (c : Fin n → Bool) : Fin n → Bool :=
  Function.update c p (decide ((F.filter fun a => c a = true).card = 1))

lemma colourExtend_apply_ne {p x : Fin n} {F : Finset (Fin n)} {c : Fin n → Bool} (hx : x ≠ p) :
    colourExtend p F c x = c x := by
  simp [colourExtend, hx]

lemma colourExtend_filter {p : Fin n} {F : Finset (Fin n)} {c : Fin n → Bool} (hp : p ∉ F) :
    (F.filter fun a => colourExtend p F c a = true) = F.filter fun a => c a = true := by
  apply Finset.filter_congr
  intro a ha
  rw [colourExtend_apply_ne (show a ≠ p from fun he => hp (he ▸ ha))]

lemma balanced_insert_iff {K : Finset (Finset (Fin n))} {T : Finset (Fin n)} {c : Fin n → Bool} :
    Balanced (insert T K) c ↔ Balanced K c ∧ (T.filter fun a => c a = true).card = 2 := by
  simp only [Balanced, Finset.mem_insert, forall_eq_or_imp]
  exact and_comm

lemma balanced_forced {p : Fin n} {F : Finset (Fin n)} {c : Fin n → Bool}
    (hp : p ∉ F) (hc : ((insert p F).filter fun a => c a = true).card = 2) :
    c p = decide ((F.filter fun a => c a = true).card = 1) := by
  cases hv : c p <;> simp [Finset.filter_insert, hv, hp] at hc ⊢ <;> omega

lemma Balanced.extend {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (hp : p ∉ S) (hF : F.card = 3)
    (hFK : ∃ T ∈ K, F ⊆ T) : Balanced (insert (insert p F) K) (colourExtend p F c) := by
  classical
  obtain ⟨U, hU, hFU⟩ := hFK
  have hpF : p ∉ F := fun hm => hp (h.tile_subset U hU (hFU hm))
  rw [balanced_insert_iff]
  constructor
  · exact hc.congr_on h (fun a ha => (colourExtend_apply_ne (show a ≠ p from fun he => hp (he ▸ ha))).symm)
  · rw [Finset.filter_insert, colourExtend_filter hpF]
    rcases hc.face_count h hF ⟨U, hU, hFU⟩ with h1 | h2
    · simp [colourExtend, h1, hpF]
    · simp [colourExtend, h2]

def colourings (S : Finset (Fin n)) (K : Finset (Finset (Fin n))) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun c => Balanced K c ∧ ∀ a ∉ S, c a = false

@[simp] lemma mem_colourings {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} {c : Fin n → Bool} :
    c ∈ colourings S K ↔ Balanced K c ∧ ∀ a ∉ S, c a = false := by
  classical
  simp [colourings]

lemma colourExtend_mem {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hFK : ∃ T ∈ K, F ⊆ T)
    {c : Fin n → Bool} (hc : c ∈ colourings S K) :
    colourExtend p F c ∈ colourings (insert p S) (insert (insert p F) K) := by
  obtain ⟨hc, hs⟩ := mem_colourings.mp hc
  refine mem_colourings.mpr ⟨hc.extend h hp hF hFK, ?_⟩
  intro a ha
  rw [colourExtend_apply_ne (show a ≠ p from fun he => ha (he.symm ▸ Finset.mem_insert_self p S))]
  exact hs a (fun hm => ha (Finset.mem_insert_of_mem hm))

lemma colourRestrict_mem {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) {c : Fin n → Bool}
    (hc : c ∈ colourings (insert p S) (insert (insert p F) K)) :
    Function.update c p false ∈ colourings S K := by
  obtain ⟨hc, hs⟩ := mem_colourings.mp hc
  refine mem_colourings.mpr ⟨((balanced_insert_iff.mp hc).1).congr_on h ?_, ?_⟩
  · intro a ha
    simp [Function.update_of_ne (show a ≠ p from fun he => hp (he ▸ ha))]
  · intro a ha
    by_cases he : a = p
    · simp [he]
    · simp [Function.update_of_ne he, hs a (by simp [he, ha])]

lemma colourRestrict_extend {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} {F : Finset (Fin n)} {p : Fin n}
    (hp : p ∉ S) {c : Fin n → Bool} (hc : c ∈ colourings S K) :
    Function.update (colourExtend p F c) p false = c := by
  funext a
  by_cases he : a = p
  · subst a
    simp [(mem_colourings.mp hc).2 p hp]
  · simp [he, colourExtend]

lemma colourExtend_restrict {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (hpF : p ∉ F) {c : Fin n → Bool}
    (hc : c ∈ colourings (insert p S) (insert (insert p F) K)) :
    colourExtend p F (Function.update c p false) = c := by
  have hfilter : (F.filter fun a => Function.update c p false a = true) = F.filter fun a => c a = true := by
    apply Finset.filter_congr
    intro a ha
    rw [Function.update_of_ne (show a ≠ p from fun he => hpF (he ▸ ha))]
  have hf := balanced_forced hpF (balanced_insert_iff.mp (mem_colourings.mp hc).1).2
  funext a
  by_cases he : a = p
  · subst a
    simpa [colourExtend, hfilter] using hf.symm
  · simp [he, colourExtend]

lemma colourings_stack_card {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hFK : ∃ T ∈ K, F ⊆ T) :
    (colourings (insert p S) (insert (insert p F) K)).card = (colourings S K).card := by
  classical
  obtain ⟨U, hU, hFU⟩ := hFK
  have hpF : p ∉ F := fun hm => hp (h.tile_subset U hU (hFU hm))
  symm
  exact Finset.card_bij' (fun c _ => colourExtend p F c) (fun c _ => Function.update c p false)
    (fun _ hc => colourExtend_mem h hp hF ⟨U, hU, hFU⟩ hc)
    (fun _ hc => colourRestrict_mem h hp hc)
    (fun _ hc => colourRestrict_extend hp hc)
    (fun _ hc => colourExtend_restrict hpF hc)

end Laminar
