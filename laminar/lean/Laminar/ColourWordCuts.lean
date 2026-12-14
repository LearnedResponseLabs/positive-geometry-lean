/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourWordThin

noncomputable section
namespace Laminar

def colourWordCuts (m : ℕ) (w : ℕ → Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun i => w i ≠ w (i.val + 1))

def colourCutWord {m : ℕ} (C : Finset (Fin m)) : ℕ → Fin 3 :=
  colourBinaryWord (C.image Fin.val)

lemma colourCutWord_cut {m : ℕ} (C : Finset (Fin m)) (i : Fin m) :
    colourCutWord C i ≠ colourCutWord C (i.val + 1) ↔ i ∈ C := by
  rw [colourCutWord, colourBinaryWord_cut]
  simp only [Finset.mem_image, Fin.val_inj]
  simp

@[simp] lemma colourCutWord_cuts {m : ℕ} (C : Finset (Fin m)) :
    colourWordCuts m (colourCutWord C) = C := by
  ext i
  simp [colourWordCuts, colourCutWord_cut]

lemma colourWordCuts_congr {m : ℕ} {v w : ℕ → Fin 3}
    (he : ∀ i, i < m + 1 → v i = w i) : colourWordCuts m v = colourWordCuts m w := by
  ext i
  simp only [colourWordCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he i (by omega), he (i.val + 1) (by omega)]

lemma colourWordCuts_permute {m : ℕ} {v w : ℕ → Fin 3} (ρ : Equiv.Perm (Fin 3))
    (he : ∀ i, i < m + 1 → ρ (v i) = w i) : colourWordCuts m v = colourWordCuts m w := by
  ext i
  simp only [colourWordCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← he i (by omega), ← he (i.val + 1) (by omega)]
  simp only [ne_eq, ρ.injective.eq_iff]

lemma colourWordCuts_same {m : ℕ} (v w : ℕ → Fin 3) (a b : Fin 3)
    (hv : ∀ i, i < m + 1 → v i ≠ a) (hw : ∀ i, i < m + 1 → w i ≠ b)
    (he : colourWordCuts m v = colourWordCuts m w) :
    ∃ ρ : Equiv.Perm (Fin 3), ∀ i, i < m + 1 → ρ (v i) = w i := by
  apply colour_binary_words_permutation v w a b hv hw
  intro i hi
  have hmem := Finset.ext_iff.mp he (⟨i, by omega⟩ : Fin m)
  simp only [colourWordCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact not_iff_not.mp hmem

def colourReflectCuts {m : ℕ} (C : Finset (Fin m)) : Finset (Fin m) := C.image Fin.rev

@[simp] lemma colourReflectCuts_mem {m : ℕ} (C : Finset (Fin m)) (i : Fin m) :
    i ∈ colourReflectCuts C ↔ i.rev ∈ C := by
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hh : j = i.rev := by simpa using congrArg Fin.rev he
    simpa only [← hh] using hj
  · intro hm
    exact Finset.mem_image.mpr ⟨i.rev, hm, Fin.rev_rev i⟩

@[simp] lemma colourReflectCuts_twice {m : ℕ} (C : Finset (Fin m)) :
    colourReflectCuts (colourReflectCuts C) = C := by ext i; simp

lemma colourWordCuts_reverse (m : ℕ) (w : ℕ → Fin 3) :
    colourWordCuts m (fun i => w (m - i)) = colourReflectCuts (colourWordCuts m w) := by
  ext i
  simp only [colourWordCuts, Finset.mem_filter, Finset.mem_univ, true_and, colourReflectCuts_mem]
  have h1 : m - i.val = i.rev.val + 1 := by simp only [Fin.val_rev]; omega
  have h2 : m - (i.val + 1) = i.rev.val := by simp only [Fin.val_rev] <;> omega
  rw [h1, h2, ne_comm]

def colourChangeWord (v : ℕ → Fin 4) (i : ℕ) : Fin 3 := colourTypeLetter (v i) (v (i + 1))

lemma colourChangeWord_reverse (m : ℕ) (v : ℕ → Fin 4) {i : ℕ} (hi : i < m + 1) :
    colourChangeWord (fun j => v (m + 1 - j)) i = colourChangeWord v (m - i) := by
  dsimp only [colourChangeWord]
  have h1 : m + 1 - i = (m - i) + 1 := by omega
  have h2 : m + 1 - (i + 1) = m - i := by omega
  rw [h1, h2, colourTypeLetter_symmetric]

lemma colourChangeCuts_reverse (m : ℕ) (v : ℕ → Fin 4) :
    colourWordCuts m (colourChangeWord (fun j => v (m + 1 - j))) =
      colourReflectCuts (colourWordCuts m (colourChangeWord v)) := by
  rw [colourWordCuts_congr (fun i hi => colourChangeWord_reverse m v hi), colourWordCuts_reverse]

def colourDecodedSlots (m : ℕ) (C : Finset (Fin m)) : ColourSlots (m + 6) (m + 3) :=
  colourWordSlots (m + 6) (by omega) (colourChangesOfWord (colourCutWord C))

lemma colourDecodedSlots_step (m : ℕ) (C : Finset (Fin m)) :
    ∀ i, i + 1 < m + 3 → ∀ k,
      (colourDecodedSlots m C).slot i k = (colourDecodedSlots m C).slot (i + 1) k ↔
        k ≠ colourChangesOfWord (colourCutWord C) i := by
  intro i hi k
  exact colourWordSlot_step (by omega) _ i (by omega) k

lemma colourDecodedSlots_stacked (m : ℕ) (C : Finset (Fin m)) :
    TetStack Finset.univ (colourDecodedSlots m C).tiles :=
  colourWordSlots_stacked (by omega) _ (fun i _ => colourChangesOfWord_ne _ i)

lemma colourDecodedSlots_thin (m : ℕ) (C : Finset (Fin m)) :
    ∃ c, Balanced (colourDecodedSlots m C).tiles c ∧ Thin (colourDecodedSlots m C).tiles c := by
  apply colourWordSlots_thin (by omega) _ (fun i _ => colourChangesOfWord_ne _ i) 2
  intro i _
  rw [colourChangesOfWord_letter]
  exact colourBinaryWord_avoid _ i

end Laminar
