/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourTransition
import Laminar.ColourRelabel

noncomputable section
namespace Laminar

/-- A value cannot disappear and then return in the bounded sequence. -/
def ColourSequenceConvex {α : Type*} (t : ℕ) (v : ℕ → α) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k < t → v i = v k → v i = v j

/-- The equality pattern of an interval sequence is determined by its adjacent equalities. -/
lemma colour_sequence_eq_of_steps {α β : Type*} {t : ℕ}
    {v : ℕ → α} {w : ℕ → β}
    (hv : ColourSequenceConvex t v)
    (hs : ∀ i, i + 1 < t → (v i = v (i + 1) → w i = w (i + 1)))
    {i j : ℕ} (hi : i < t) (hj : j < t) (he : v i = v j) : w i = w j := by
  have forward : ∀ i j, i ≤ j → j < t → v i = v j → w i = w j := by
    intro i j hij hj he
    have path : ∀ d, i ≤ d → d ≤ j → w i = w d := by
      intro d hid
      induction d, hid using Nat.le_induction with
      | base => intro _; rfl
      | succ d hid ih =>
        intro hdj
        have hd : v i = v d := hv i d j hid (by omega) hj he
        have hd' : v i = v (d + 1) := hv i (d + 1) j (by omega) hdj hj he
        exact (ih (by omega)).trans (hs d (by omega) (hd.symm.trans hd'))
    exact path j hij le_rfl
  rcases le_total i j with hij | hji
  · exact forward i j hij hj he
  · exact (forward j i hji hi he.symm).symm

lemma colour_sequence_eq_iff_of_steps {α β : Type*} {t : ℕ}
    {v : ℕ → α} {w : ℕ → β}
    (hv : ColourSequenceConvex t v) (hw : ColourSequenceConvex t w)
    (hs : ∀ i, i + 1 < t → (v i = v (i + 1) ↔ w i = w (i + 1)))
    {i j : ℕ} (hi : i < t) (hj : j < t) : v i = v j ↔ w i = w j :=
  ⟨colour_sequence_eq_of_steps hv (fun i h => (hs i h).mp) hi hj,
    colour_sequence_eq_of_steps hw (fun i h => (hs i h).mpr) hi hj⟩

/-- A four-slot description of a fill. Only indices below `length` are used. -/
structure ColourSlots (n length : ℕ) where
  slot : ℕ → Fin 4 → Fin n
  type : Fin n → Fin 4
  typed : ∀ i, i < length → ∀ k, type (slot i k) = k
  covers : ∀ a, ∃ i < length, ∃ k, slot i k = a
  convex : ∀ k, ColourSequenceConvex length (fun i => slot i k)

lemma ColourSlots.equality_pattern {n t : ℕ} (s u : ColourSlots n t)
    (hs : ∀ i, i + 1 < t → ∀ k,
      (s.slot i k = s.slot (i + 1) k ↔ u.slot i k = u.slot (i + 1) k))
    {i j : ℕ} (hi : i < t) (hj : j < t) (k l : Fin 4) :
    s.slot i k = s.slot j l ↔ u.slot i k = u.slot j l := by
  by_cases hkl : k = l
  · subst l
    exact colour_sequence_eq_iff_of_steps (s.convex k) (u.convex k)
      (fun i h => hs i h k) hi hj
  · have hn (r : ColourSlots n t) : r.slot i k ≠ r.slot j l := by
      intro he
      apply hkl
      simpa only [r.typed i hi, r.typed j hj] using congrArg r.type he
    exact iff_of_false (hn s) (hn u)

/-- Equal slot-change data induce a permutation of the actual labels. -/
theorem ColourSlots.reconstruction {n t : ℕ} (s u : ColourSlots n t)
    (hs : ∀ i, i + 1 < t → ∀ k,
      (s.slot i k = s.slot (i + 1) k ↔ u.slot i k = u.slot (i + 1) k)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, i < t → ∀ k, σ (s.slot i k) = u.slot i k := by
  classical
  have rep : ∀ a : Fin n, ∃ p : Fin t × Fin 4, s.slot p.1 p.2 = a := by
    intro a
    obtain ⟨i, hi, k, he⟩ := s.covers a
    exact ⟨(⟨i, hi⟩, k), he⟩
  choose r hr using rep
  let f : Fin n → Fin n := fun a => u.slot (r a).1 (r a).2
  have hf : ∀ i, i < t → ∀ k, f (s.slot i k) = u.slot i k := by
    intro i hi k
    exact (s.equality_pattern u hs (r (s.slot i k)).1.isLt hi _ _).mp (hr _)
  have hinj : Function.Injective f := by
    intro a b he
    have he' := (s.equality_pattern u hs (r a).1.isLt (r b).1.isLt
      (r a).2 (r b).2).mpr he
    simpa only [hr] using he'
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨i, hi, k, he⟩ := u.covers b
    exact ⟨s.slot i k, (hf i hi k).trans he⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

def ColourSlots.tiles {n t : ℕ} (s : ColourSlots n t) : Finset (Finset (Fin n)) :=
  (Finset.range t).image (fun i => Finset.univ.image (s.slot i))

lemma ColourSlots.relabel_tiles {n t : ℕ} (s u : ColourSlots n t)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, i < t → ∀ k, σ (s.slot i k) = u.slot i k) :
    relabelTiles σ s.tiles = u.tiles := by
  classical
  have ht : ∀ i, i < t →
      (Finset.univ.image (s.slot i)).map σ.toEmbedding = Finset.univ.image (u.slot i) := by
    intro i hi
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (hσ i hi k).symm.trans he⟩
    · intro ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_map.mpr ⟨s.slot i k,
        Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hσ i hi k⟩
  unfold relabelTiles ColourSlots.tiles
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  exact ht i (Finset.mem_range.mp hi)

theorem ColourSlots.tiles_isomorphic {n t : ℕ} (s u : ColourSlots n t)
    (hs : ∀ i, i + 1 < t → ∀ k,
      (s.slot i k = s.slot (i + 1) k ↔ u.slot i k = u.slot (i + 1) k)) :
    ∃ σ : Equiv.Perm (Fin n), relabelTiles σ s.tiles = u.tiles := by
  obtain ⟨σ, hσ⟩ := s.reconstruction u hs
  exact ⟨σ, s.relabel_tiles u σ hσ⟩

end Laminar
