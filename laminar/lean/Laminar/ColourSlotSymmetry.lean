/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotThin

noncomputable section
namespace Laminar

def ColourSlots.reverse {n t : ℕ} (s : ColourSlots n t) : ColourSlots n t where
  slot i k := s.slot (t - 1 - i) k
  type := s.type
  typed i hi k := s.typed _ (by omega) k
  covers a := by
    obtain ⟨i, hi, k, he⟩ := s.covers a
    refine ⟨t - 1 - i, by omega, k, ?_⟩
    have hh : t - 1 - (t - 1 - i) = i := by omega
    simpa only [hh] using he
  convex k := by
    intro i j l hij hjl hl he
    have hh := s.convex k (t - 1 - l) (t - 1 - j) (t - 1 - i)
      (by omega) (by omega) (by omega) he.symm
    exact he.trans hh

@[simp] lemma ColourSlots.reverse_tiles {n t : ℕ} (s : ColourSlots n t) :
    s.reverse.tiles = s.tiles := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨t - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), he⟩
  · intro hT
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hT
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨t - 1 - i, Finset.mem_range.mpr (by omega), ?_⟩
    have hh : t - 1 - (t - 1 - i) = i := by omega
    simpa only [reverse, hh] using he

lemma ColourSlots.reverse_step {n t : ℕ} (s : ColourSlots n t) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i) :
    ∀ i, i + 1 < t → ∀ k,
      s.reverse.slot i k = s.reverse.slot (i + 1) k ↔ k ≠ v (t - 2 - i) := by
  intro i hi k
  change s.slot (t - 1 - i) k = s.slot (t - 1 - (i + 1)) k ↔ _
  have h1 : t - 1 - i = (t - 2 - i) + 1 := by omega
  have h2 : t - 1 - (i + 1) = t - 2 - i := by omega
  rw [h1, h2, eq_comm]
  exact hv _ (by omega) k

def ColourSlots.relabel {n t : ℕ} (s : ColourSlots n t) (τ : Equiv.Perm (Fin n)) : ColourSlots n t where
  slot i k := τ (s.slot i k)
  type a := s.type (τ.symm a)
  typed i hi k := by simpa using s.typed i hi k
  covers a := by
    obtain ⟨i, hi, k, he⟩ := s.covers (τ.symm a)
    exact ⟨i, hi, k, by simpa using congrArg τ he⟩
  convex k := by
    intro i j l hij hjl hl he
    exact congrArg τ (s.convex k i j l hij hjl hl (τ.injective he))

lemma ColourSlots.relabel_tiles_eq {n t : ℕ} (s : ColourSlots n t) (τ : Equiv.Perm (Fin n)) :
    (s.relabel τ).tiles = relabelTiles τ s.tiles :=
  (s.relabel_tiles (s.relabel τ) τ (fun _ _ _ => rfl)).symm

lemma ColourSlots.relabel_step {n t : ℕ} (s : ColourSlots n t) (τ : Equiv.Perm (Fin n))
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i) :
    ∀ i, i + 1 < t → ∀ k,
      (s.relabel τ).slot i k = (s.relabel τ).slot (i + 1) k ↔ k ≠ v i := by
  intro i hi k
  change τ (s.slot i k) = τ (s.slot (i + 1) k) ↔ _
  rw [τ.injective.eq_iff, hv i hi]

lemma ColourSlots.aligned_slots {n t : ℕ} (s u : ColourSlots n t)
    (σ : Equiv.Perm (Fin 4)) (hσ : ∀ a, σ (s.type a) = u.type a)
    {i : ℕ} (hi : i < t) (he : s.tile i = u.tile i) (k : Fin 4) :
    u.slot i (σ k) = s.slot i k := by
  have hm : s.slot i k ∈ u.tile i := by
    rw [← he]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hh := u.slot_of_mem hi hm
  rw [← hσ, s.typed i hi] at hh
  exact hh

lemma ColourSlots.aligned_changes {n t : ℕ} (s u : ColourSlots n t)
    (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hw : ∀ i, i + 1 < t → ∀ k, u.slot i k = u.slot (i + 1) k ↔ k ≠ w i)
    (σ : Equiv.Perm (Fin 4)) (hσ : ∀ a, σ (s.type a) = u.type a)
    (he : ∀ i, i < t → s.tile i = u.tile i) :
    ∀ i, i + 1 < t → σ (v i) = w i := by
  intro i hi
  by_contra hn
  have hh := (hw i hi (σ (v i))).mpr hn
  rw [s.aligned_slots u σ hσ (by omega) (he i (by omega)),
    s.aligned_slots u σ hσ hi (he (i + 1) hi)] at hh
  exact (hv i hi (v i)).mp hh rfl

theorem ColourSlots.word_invariant {n t : ℕ} (s u : ColourSlots n t)
    (ht : 0 < t) (h : TetStack Finset.univ s.tiles) (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hw : ∀ i, i + 1 < t → ∀ k, u.slot i k = u.slot (i + 1) k ↔ k ≠ w i)
    (hne : ∀ i, i + 2 < t → v i ≠ v (i + 1))
    (τ : Equiv.Perm (Fin n)) (hτ : relabelTiles τ s.tiles = u.tiles) :
    ∃ ρ : Equiv.Perm (Fin 3),
      (∀ i, i + 2 < t → ρ (colourTypeLetter (v i) (v (i + 1))) =
        colourTypeLetter (w i) (w (i + 1))) ∨
      (∀ i, i + 2 < t → ρ (colourTypeLetter (v i) (v (i + 1))) =
        colourTypeLetter (w (t - 3 - i)) (w (t - 2 - i))) := by
  let r := s.relabel τ
  have hrtiles : r.tiles = u.tiles := (s.relabel_tiles_eq τ).trans hτ
  have hrstack : TetStack Finset.univ r.tiles := by
    rw [s.relabel_tiles_eq τ]
    simpa using h.relabel τ
  have hrstep := s.relabel_step τ v hv
  have huframe : ColourFrame r.tiles u.type := by simpa only [hrtiles] using u.frame
  obtain ⟨σ, hσ⟩ := hrstack.frames_permutation r.frame huframe
  have hσ' : ∀ a, σ (r.type a) = u.type a := fun a => hσ a (Finset.mem_univ a)
  obtain ⟨ρ, hρ⟩ := colourTypeLetter_permute σ
  refine ⟨ρ, ?_⟩
  rcases r.order_unique u ht hrstack v w hrstep hw hrtiles with he | he
  · left
    have hc := r.aligned_changes u v w hrstep hw σ hσ' he
    intro i hi
    rw [hρ _ _ (hne i hi), hc i (by omega), hc (i + 1) hi]
  · right
    have hre : ∀ i, i < t → r.tile i = u.reverse.tile i := he
    have hc := r.aligned_changes u.reverse v (fun i => w (t - 2 - i)) hrstep
      (u.reverse_step w hw) σ hσ' hre
    intro i hi
    rw [hρ _ _ (hne i hi), hc i (by omega), hc (i + 1) hi]
    have harith : t - 2 - (i + 1) = t - 3 - i := by omega
    rw [harith, colourTypeLetter_symmetric]

end Laminar
