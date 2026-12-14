/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PositiveStack

noncomputable section
namespace Laminar
set_option maxHeartbeats 1000000

def positiveTile (m : ℕ) (j : Fin (m + 1)) : Finset (Fin (m + 4)) :=
  {0, ⟨(j : ℕ) + 1, by omega⟩, ⟨(j : ℕ) + 2, by omega⟩, Fin.last (m + 3)}

def positiveTailTiles (m r : ℕ) : Finset (Finset (Fin (m + 4))) :=
  (Finset.univ.filter fun j : Fin (m + 1) => r ≤ (j : ℕ) + 1).image (positiveTile m)

def positiveTailLabels (m r : ℕ) : Finset (Fin (m + 4)) :=
  Finset.univ.filter fun a => a = 0 ∨ r ≤ (a : ℕ)

lemma positive_tail_base (m : ℕ) :
    (positiveTailLabels m (m + 1)).card = 4 ∧
      positiveTailTiles m (m + 1) = {positiveTailLabels m (m + 1)} := by
  classical
  have hl : positiveTailLabels m (m + 1) = positiveTile m (Fin.last m) := by
    ext i
    simp only [positiveTailLabels, positiveTile, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.val_zero, Fin.val_last]
    omega
  have ht : (Finset.univ.filter fun j : Fin (m + 1) => m + 1 ≤ (j : ℕ) + 1) = {Fin.last m} := by
    ext i
    simp [Fin.ext_iff]
    omega
  constructor
  · rw [hl]
    dsimp only [positiveTile]
    simp [Fin.ext_iff, Finset.card_insert_of_notMem]
  · rw [positiveTailTiles, ht, Finset.image_singleton, hl]

lemma positive_tail_step (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    positiveTailLabels m r = insert (⟨r, by omega⟩ : Fin (m + 4)) (positiveTailLabels m (r + 1)) ∧
    positiveTailTiles m r = insert
      (insert (⟨r, by omega⟩ : Fin (m + 4)) {0, ⟨r + 1, by omega⟩, Fin.last (m + 3)})
      (positiveTailTiles m (r + 1)) := by
  classical
  constructor
  · ext i
    simp only [positiveTailLabels, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.val_zero, Fin.val_last]
    omega
  · have ht : (Finset.univ.filter fun j : Fin (m + 1) => r ≤ (j : ℕ) + 1) =
        insert ⟨r - 1, by omega⟩ (Finset.univ.filter fun j : Fin (m + 1) => r + 1 ≤ (j : ℕ) + 1) := by
      ext i
      simp [Fin.ext_iff]
      omega
    unfold positiveTailTiles
    rw [ht, Finset.image_insert]
    congr 1
    ext i
    simp only [positiveTile, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.val_zero, Fin.val_last]
    omega

lemma positive_tail_stacking {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    (r : ℕ) (hr : r ≤ m + 1) (hr1 : 1 ≤ r) :
    Stacking X (positiveTailLabels m r) (positiveTailTiles m r) := by
  classical
  refine Nat.decreasingInduction (motive := fun r (_ : r ≤ m + 1) =>
    1 ≤ r → Stacking X (positiveTailLabels m r) (positiveTailTiles m r)) ?_ ?_ hr hr1
  · intro j hj ih hj1
    have hp : (⟨j, by omega⟩ : Fin (m + 4)) ∉ positiveTailLabels m (j + 1) := by
      simp only [positiveTailLabels, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.val_zero, Fin.val_last]
      omega
    have hh := Stacking.stack (ih (by omega)) hp (positive_beyond X hpos j hj1 (by omega))
    rw [(positive_tail_step m j hj1 (by omega)).1, (positive_tail_step m j hj1 (by omega)).2]
    exact hh
  · intro _
    rw [(positive_tail_base m).2]
    exact Stacking.simplex (positive_tail_base m).1

theorem positive_stacking {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    Stacking X Finset.univ (positiveTiles m) := by
  have hl : positiveTailLabels m 1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hi : i = 0
    · exact Or.inl hi
    · right
      have hn : (i : ℕ) ≠ 0 := fun he => hi (Fin.ext he)
      omega
  have ht : positiveTailTiles m 1 = positiveTiles m := by
    unfold positiveTailTiles positiveTiles positiveTile
    simp
  simpa only [hl, ht] using positive_tail_stacking X hpos 1 (by omega) (by omega)

theorem positive_fill {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    (∃ Sp : Finset (Finset (Fin (m + 4))), Tiling X Finset.univ ∅ (positiveTiles m) Sp ∧
        Fills X Finset.univ (positiveTiles m)) ∧
      ∀ T Sp : Finset (Finset (Fin (m + 4))), Tiling X Finset.univ ∅ T Sp → Fills X Finset.univ T →
        T = positiveTiles m := by
  have hgp := allPositive_gp X (by omega) hpos
  have hs := positive_stacking X hpos
  exact ⟨stacking_fill X hgp hs, fun T Sp ht hf => fill_eq_stacking X (by omega) hgp hs ht hf⟩

end Laminar
