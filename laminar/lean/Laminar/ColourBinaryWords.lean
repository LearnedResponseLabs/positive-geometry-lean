/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourChangeWords

noncomputable section
namespace Laminar

lemma colour_three_perm_two (a x b y : Fin 3) (hax : a ≠ x) (hby : b ≠ y) :
    ∃ ρ : Equiv.Perm (Fin 3), ρ a = b ∧ ρ x = y :=
  (by decide : ∀ a x b y : Fin 3, a ≠ x → b ≠ y →
    ∃ ρ : Equiv.Perm (Fin 3), ρ a = b ∧ ρ x = y) a x b y hax hby

lemma colour_three_remaining_unique (a b x y : Fin 3)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y :=
  (by decide : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y)
    a b x y hab hxa hxb hya hyb

/-- On a two-letter alphabet the cut positions determine the word up to renaming. -/
theorem colour_binary_words_permutation {t : ℕ} (v w : ℕ → Fin 3) (a b : Fin 3)
    (hv : ∀ i, i < t → v i ≠ a) (hw : ∀ i, i < t → w i ≠ b)
    (he : ∀ i, i + 1 < t → (v i = v (i + 1) ↔ w i = w (i + 1))) :
    ∃ ρ : Equiv.Perm (Fin 3), ∀ i, i < t → ρ (v i) = w i := by
  by_cases ht : t = 0
  · exact ⟨Equiv.refl _, fun i hi => by omega⟩
  have htpos : 0 < t := by omega
  obtain ⟨ρ, ha, hzero⟩ := colour_three_perm_two a (v 0) b (w 0)
    (hv 0 htpos).symm (hw 0 htpos).symm
  refine ⟨ρ, ?_⟩
  intro i
  induction i with
  | zero => intro _; exact hzero
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    by_cases hs : v i = v (i + 1)
    · rw [← hs, hprev, (he i hi).mp hs]
    · have ht' : w i ≠ w (i + 1) := fun hh => hs ((he i hi).mpr hh)
      apply colour_three_remaining_unique b (w i)
      · exact (hw i (by omega)).symm
      · intro hh
        rw [← ha] at hh
        exact hv (i + 1) hi (ρ.injective hh)
      · intro hh
        rw [← hprev] at hh
        exact hs (ρ.injective hh).symm
      · exact hw (i + 1) hi
      · exact ht'.symm

def colourBinaryWord (cuts : Finset ℕ) : ℕ → Fin 3
  | 0 => 0
  | i + 1 => if i ∈ cuts then (if colourBinaryWord cuts i = 0 then 1 else 0)
    else colourBinaryWord cuts i

lemma colourBinaryWord_values (cuts : Finset ℕ) (i : ℕ) :
    colourBinaryWord cuts i = 0 ∨ colourBinaryWord cuts i = 1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    simp only [colourBinaryWord]
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact ih

lemma colourBinaryWord_avoid (cuts : Finset ℕ) (i : ℕ) : colourBinaryWord cuts i ≠ 2 := by
  rcases colourBinaryWord_values cuts i with h | h <;> rw [h] <;> decide

lemma colourBinaryWord_cut (cuts : Finset ℕ) (i : ℕ) :
    colourBinaryWord cuts i ≠ colourBinaryWord cuts (i + 1) ↔ i ∈ cuts := by
  rcases colourBinaryWord_values cuts i with h | h <;>
    simp [colourBinaryWord, h]

def colourTypeNext (a : Fin 4) (k : Fin 3) : Fin 4 :=
  Classical.choose (colourTypeLetter_next_exists a k)

lemma colourTypeNext_spec (a : Fin 4) (k : Fin 3) :
    a ≠ colourTypeNext a k ∧ colourTypeLetter a (colourTypeNext a k) = k :=
  (Classical.choose_spec (colourTypeLetter_next_exists a k)).1

def colourChangesOfWord (w : ℕ → Fin 3) : ℕ → Fin 4
  | 0 => 0
  | i + 1 => colourTypeNext (colourChangesOfWord w i) (w i)

lemma colourChangesOfWord_ne (w : ℕ → Fin 3) (i : ℕ) :
    colourChangesOfWord w i ≠ colourChangesOfWord w (i + 1) :=
  (colourTypeNext_spec _ _).1

lemma colourChangesOfWord_letter (w : ℕ → Fin 3) (i : ℕ) :
    colourTypeLetter (colourChangesOfWord w i) (colourChangesOfWord w (i + 1)) = w i :=
  (colourTypeNext_spec _ _).2

end Laminar
