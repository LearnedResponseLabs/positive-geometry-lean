/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Signed
import CyclicPoint.Layer6.Positivity
import CyclicPoint.Layer5.RowSpace
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer6
namespace CyclicPoint.Layer9
variable {n k : ℕ}

lemma samePlane_karp_minors (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (h : SamePlane X (karp k n)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ I : Bases n k, plucker X I = c * plucker (karp k n) I := by
  obtain ⟨R, hR, rfl⟩ := (samePlane_iff_rowChange X (karp k n) hX (karp_fullRank hk hkn)).mp h
  exact ⟨R.det, hR, fun I => rowChangeMinor _ R I⟩

theorem zero_minor_strict (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (I₀ : Bases n k) (h₀ : plucker X I₀ = 0) :
    part X < cyclicValue k n := by
  rcases (flagship_bound hk hkn X hX).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨c, hc, hI⟩ := samePlane_karp_minors hk hkn X hX ((flagship_equality hk hkn X hX).mp h)
    have h1 := hI I₀
    rw [h₀] at h1
    exact (mul_ne_zero hc (karp_positive hk hkn I₀).ne') h1.symm

theorem nonneg_bound_equality (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (hnn : ∀ I : Bases n k, 0 ≤ plucker X I) :
    part X ≤ cyclicValue k n ∧
      (part X = cyclicValue k n ↔ SamePlane X (karp k n)) ∧
      (part X = cyclicValue k n → PositiveMaximal X) := by
  refine ⟨flagship_bound hk hkn X hX, flagship_equality hk hkn X hX, ?_⟩
  intro h I
  rcases (hnn I).lt_or_eq with hp | hz
  · exact hp
  · exact absurd h (zero_minor_strict hk hkn X hX I hz.symm).ne

theorem nonneg_boundary_strict (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (hnn : ∀ I : Bases n k, 0 ≤ plucker X I) (hb : ¬ PositiveMaximal X) :
    part X < cyclicValue k n := by
  by_contra hlt
  have he : part X = cyclicValue k n := le_antisymm (flagship_bound hk hkn X hX) (not_lt.mp hlt)
  exact hb ((nonneg_bound_equality hk hkn X hX hnn).2.2 he)

end CyclicPoint.Layer9
