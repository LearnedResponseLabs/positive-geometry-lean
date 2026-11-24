/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.RankOne
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer6
variable {n k : ℕ}

lemma karp_fullRank (hk : 1≤k) (hkn : k≤n) : FullRowRank (karp k n) := by
  by_cases h1 : k=1
  · subst k
    exact positive_fullRank _ hkn (karp_one_positive n)
  by_cases hp : k%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m := ⟨k/2,by omega⟩
    exact (even_frame_data (by omega) hkn).1
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m+1 := ⟨k/2,by omega⟩
    exact (odd_frame_data (by omega) (by omega)).1

lemma signed_max (hk : 1≤k) (hkn : k≤n) (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X ≤ cyclicValue k n ∧ (part X=cyclicValue k n ↔ SamePlane X (karp k n)) := by
  by_cases h1 : k=1
  · subst k
    exact rankOne_max hkn X hX
  by_cases hp : k%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m := ⟨k/2,by omega⟩
    exact even_max (by omega) hkn X hX
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m+1 := ⟨k/2,by omega⟩
    exact odd_max (by omega) (by omega) X hX

theorem flagship_bound (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) : part X ≤ cyclicValue k n := (signed_max hk hkn X hX).1

theorem flagship_equality (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) : part X = cyclicValue k n ↔ SamePlane X (karp k n) :=
  (signed_max hk hkn X hX).2

theorem karp_part (hk : 1 ≤ k) (hkn : k ≤ n) : part (karp k n) = cyclicValue k n :=
  (flagship_equality hk hkn _ (karp_fullRank hk hkn)).mpr rfl

lemma square_part (X : Matrix (Fin n) (Fin n) ℝ) (hX : FullRowRank X) : part X=1 := by
  obtain ⟨I,hI⟩ := exists_plucker_ne_zero X hX
  have hu : I.1=Finset.univ := Finset.eq_univ_of_card I.1 (by simpa using I.2)
  have hz : TP.maxMinor X Finset.univ ≠ 0 := by
    rw [← hu]
    simpa only [TP.maxMinor, dif_pos I.2, plucker] using hI
  have hb : bases n n = {Finset.univ} := by
    ext J
    simp only [bases, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_univ_of_card J (by simpa using h), fun h => by rw [h]; simp⟩
  simp [part, hb, PG.participation, PG.total, PG.squares, pow_ne_zero _ hz]

/-- The full-rank endpoint is a corollary of `karp_part` (target 18). -/
theorem cyclicValue_self (hn : 1 ≤ n) : cyclicValue n n = 1 := by
  rw [← karp_part hn (le_refl n)]
  exact square_part _ (karp_fullRank hn (le_refl n))
end CyclicPoint.Layer6
