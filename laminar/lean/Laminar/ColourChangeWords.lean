/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotReconstruction

noncomputable section
namespace Laminar

lemma colourTypeLetter_right_injective (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c)
    (he : colourTypeLetter a b = colourTypeLetter a c) : b = c :=
  (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
    colourTypeLetter a b = colourTypeLetter a c → b = c) a b c hab hac he

lemma colourTypeLetter_next_exists (a : Fin 4) (k : Fin 3) :
    ∃! b : Fin 4, a ≠ b ∧ colourTypeLetter a b = k := by
  obtain ⟨b, hab, hb⟩ := (by decide : ∀ (a : Fin 4) (k : Fin 3), ∃ b : Fin 4,
    a ≠ b ∧ colourTypeLetter a b = k) a k
  refine ⟨b, ⟨hab, hb⟩, ?_⟩
  intro c hc
  exact colourTypeLetter_right_injective a c b hc.1 hab (hc.2.trans hb.symm)

/-- Renaming letters lifts to one global permutation of the changed types. -/
theorem colour_changes_permutation {t : ℕ} (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → v i ≠ v (i + 1))
    (hw : ∀ i, i + 1 < t → w i ≠ w (i + 1))
    (ρ : Equiv.Perm (Fin 3))
    (he : ∀ i, i + 1 < t →
      ρ (colourTypeLetter (v i) (v (i + 1))) = colourTypeLetter (w i) (w (i + 1))) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, i < t → σ (v i) = w i := by
  obtain ⟨σ, hzero, hσ⟩ := colourTypeLetter_lift ρ (v 0) (w 0)
  refine ⟨σ, ?_⟩
  intro i
  induction i with
  | zero => intro _; exact hzero
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    apply colourTypeLetter_right_injective (w i)
    · rw [← hprev]
      exact fun h => hv i hi (σ.injective h)
    · exact hw i hi
    · rw [← hprev, ← hσ (v i) (v (i + 1)) (hv i hi)]
      simpa only [hprev] using he i hi

def ColourSlots.permuteTypes {n t : ℕ} (s : ColourSlots n t) (σ : Equiv.Perm (Fin 4)) :
    ColourSlots n t where
  slot i k := s.slot i (σ.symm k)
  type a := σ (s.type a)
  typed i hi k := by rw [s.typed i hi, σ.apply_symm_apply]
  covers a := by
    obtain ⟨i, hi, k, he⟩ := s.covers a
    exact ⟨i, hi, σ k, by simpa using he⟩
  convex k := s.convex (σ.symm k)

@[simp] lemma ColourSlots.permuteTypes_tiles {n t : ℕ} (s : ColourSlots n t)
    (σ : Equiv.Perm (Fin 4)) : (s.permuteTypes σ).tiles = s.tiles := by
  classical
  unfold ColourSlots.tiles
  apply Finset.image_congr
  intro i _
  ext a
  constructor
  · intro ha
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨σ.symm k, Finset.mem_univ _, he⟩
  · intro ha
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨σ k, Finset.mem_univ _, by simpa [permuteTypes] using he⟩

/-- A word comparison is sufficient for isomorphism of typed interval fills. -/
theorem ColourSlots.isomorphic_of_word {n t : ℕ} (s u : ColourSlots n t)
    (v w : ℕ → Fin 4)
    (sv : ∀ i, i + 1 < t → ∀ k,
      (s.slot i k = s.slot (i + 1) k ↔ k ≠ v i))
    (uw : ∀ i, i + 1 < t → ∀ k,
      (u.slot i k = u.slot (i + 1) k ↔ k ≠ w i))
    (hv : ∀ i, i + 2 < t → v i ≠ v (i + 1))
    (hw : ∀ i, i + 2 < t → w i ≠ w (i + 1))
    (ρ : Equiv.Perm (Fin 3))
    (he : ∀ i, i + 2 < t →
      ρ (colourTypeLetter (v i) (v (i + 1))) = colourTypeLetter (w i) (w (i + 1))) :
    ∃ τ : Equiv.Perm (Fin n), relabelTiles τ s.tiles = u.tiles := by
  obtain ⟨σ, hσ⟩ := colour_changes_permutation (t := t - 1) v w
    (fun i hi => hv i (by omega)) (fun i hi => hw i (by omega)) ρ
    (fun i hi => he i (by omega))
  have hsteps : ∀ i, i + 1 < t → ∀ k,
      ((s.permuteTypes σ).slot i k = (s.permuteTypes σ).slot (i + 1) k ↔
        u.slot i k = u.slot (i + 1) k) := by
    intro i hi k
    change s.slot i (σ.symm k) = s.slot (i + 1) (σ.symm k) ↔ _
    rw [sv i hi, uw i hi, ← hσ i (by omega)]
    exact not_congr (σ.symm_apply_eq)
  obtain ⟨τ, hτ⟩ := (s.permuteTypes σ).tiles_isomorphic u hsteps
  exact ⟨τ, by simpa using hτ⟩

end Laminar
