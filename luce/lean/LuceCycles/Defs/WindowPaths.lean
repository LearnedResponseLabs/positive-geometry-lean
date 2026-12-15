-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Window

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LuceCycles

/-- Lemma 10.3. The first positive iterate of a marked head that hits a marked
head, searching one full orbit. Hitting the head identifies the next path:
once the cycle enters a revealed path it follows that path to the head. -/
def nextMarkedPath {n r : ℕ} (σ : Equiv.Perm (Fin n)) (heads : Fin r → Fin n)
    (i : Fin r) : Fin r :=
  ((List.range n).findSome? fun k =>
    (List.finRange r).find? fun h => (σ^[k + 1]) (heads i) == heads h).getD i

/-- Section 10.2. The folded coordinate; unlike the coordinates there, it also assigns a
value to the odd middle label. -/
def foldedCoordinate {n : ℕ} (i : Fin n) : ℕ :=
  max (index i) (n + 1 - index i)

/-- For the critical-window two-point function. The minimum of the selected coordinate on the cycle
of a mark. -/
noncomputable def cycleMinimum {n : ℕ} (coord : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (a : Fin n) : ℕ :=
  ((markedCycle σ a).image coord).min' (by
    refine ⟨coord a, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Equiv.Perm.SameCycle.refl σ a⟩)

/-- Lemma 10.6. Probability that the two labels share a cycle. -/
noncomputable def twoPoint {n : ℕ} (arr : Arrangement) (d : ℝ) (a b : Fin n) : ℝ :=
  chance (permLaw n arr d) {σ | σ.SameCycle a b}

/-- For the critical-window two-point function. Absolute error in the two-point identity in the
indicated coordinate. -/
noncomputable def twoPointError {n : ℕ} (arr : Arrangement) (d : ℝ)
    (coord : Fin n → ℕ) (a b : Fin n) : ℝ :=
  |twoPoint arr d a b -
    (1 / 2 : ℝ) * chance (permLaw n arr d) {σ | cycleMinimum coord σ a ≤ coord b}|

/-- For the critical-window two-point function. Expected scaled distance from an independent uniform
mark to the minimum of its cycle in the selected coordinate. -/
noncomputable def meanDistanceToMinimum {n : ℕ} (arr : Arrangement) (d : ℝ)
    (coord : Fin n → ℕ) (denominator : ℕ) : ℝ :=
  ∫ σ, (∑ i : Fin n, ((coord i : ℝ) - cycleMinimum coord σ i) / denominator) / n
    ∂permLaw n arr d

/-- For the critical-window two-point function. The label at a floored, one-based coordinate,
clamped only at the finitely many small positive sizes where the floor is zero. -/
noncomputable def floorLabel (k : ℕ) (x : ℝ) : Fin (k + 1) :=
  ⟨min k (⌊(k + 1 : ℕ) * x⌋₊ - 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- For the critical-window two-point function. Two-mark supply range with the ends trimmed by a
fixed multiple of R and with the same separation and run of cuts as Lemma 10.6. -/
def InteriorTwoMarks {n : ℕ} (arr : Arrangement) (R N trim : ℕ) (a b : Fin n) : Prop :=
  ∃ sa sb, windowCoordinate arr a = some sa ∧ windowCoordinate arr b = some sb ∧
    sb + 3 * R < sa ∧ SupplyRange arr n ((trim + 1) * R) sa ∧
    ∀ j : ℤ, (sb : ℤ) - R - N ≤ j → j ≤ (sb : ℤ) + R →
      SupplyRange arr n ((trim + 1) * R) j

/-- For the critical-window two-point function. The open span at cut j expressed by the two crossing
sums. -/
noncomputable def openSpan {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : ℝ := by
  classical
  exact ∑ i : Fin n,
    if j < index i ∧ index (σ i) ≤ j then (index i : ℝ) - j
    else if index i ≤ j ∧ j < index (σ i) then (j : ℝ) - index i
    else 0

/-- For the critical-window two-point function. Uniform error over a finite family of cuts;
the supremum over an empty family is set to zero. -/
noncomputable def spanError (d : ℝ) (cuts : Finset ℕ) (spanAt : ℕ → ℝ) : ℝ := by
  classical
  exact (insert 0 (cuts.image fun j => |d ^ 2 * spanAt j - Real.pi ^ 2 / 12|)).sup'
    ⟨0, Finset.mem_insert_self _ _⟩ id

end LuceCycles
