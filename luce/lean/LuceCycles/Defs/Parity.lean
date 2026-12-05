-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Layers

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LuceCycles

/-- Section 2.5. One independent family of standard exponential variables on the integer line. -/
noncomputable def parityNoise : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ => expMeasure 1

/-- Section 9, proof of Theorem 2.5. The centered labels of size n start at zero minus
`(n-1)/2`: the intervals of positive sizes are `[-m,m]` and `[1-m,m]`. -/
def centeredLabel {n : ℕ} (i : Fin n) : ℤ :=
  (i.val : ℤ) - ((n - 1) / 2 : ℕ)

/-- Theorem 2.5. Positive sizes along the subsequence of the chosen parity. -/
def paritySize (odd : Bool) (k : ℕ) : ℕ :=
  2 * k + if odd then 1 else 2

/-- Theorem 2.5(c). The ordering key of the integer label. -/
noncomputable def parityKey (d : ℝ) (E : ℤ → ℝ) (i : ℤ) : ℝ :=
  d * i + Real.log (E i)

/-- Theorem 2.5(a), as constructed in Section 9. First take the rank permutation of
the centered keys, then precompose it with the finite reversal. -/
noncomputable def centeredRace (n : ℕ) (d : ℝ) (E : ℤ → ℝ) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (rankMap (parityKey d E ∘ centeredLabel))

/-- Theorem 2.5(c). Labels to the right of i whose key comes before i's. -/
def rightOvertakes (d : ℝ) (E : ℤ → ℝ) (i : ℤ) : Set ℤ :=
  {j | i < j ∧ parityKey d E j < parityKey d E i}

/-- Theorem 2.5(c). Labels to the left of i whose key comes after i's. -/
def leftOvertaken (d : ℝ) (E : ℤ → ℝ) (i : ℤ) : Set ℤ :=
  {j | j < i ∧ parityKey d E i < parityKey d E j}

/-- Theorem 2.5(c). The balanced rank S_d; the two crossing counts must be finite
on the event in the theorem. -/
noncomputable def balancedRank (d : ℝ) (E : ℤ → ℝ) (i : ℤ) : ℤ :=
  i + (rightOvertakes d E i).ncard - (leftOvertaken d E i).ncard

/-- Theorem 2.5(c). The two reflections have center 0 or 1/2 according to parity. -/
def parityReflection (odd : Bool) (i : ℤ) : ℤ :=
  (if odd then 0 else 1) - i

/-- Theorem 2.5(c). S_d composed with the reflection of the chosen parity. -/
noncomputable def reflectedRank (odd : Bool) (d : ℝ) (E : ℤ → ℝ) : ℤ → ℤ :=
  balancedRank d E ∘ parityReflection odd

/-- Theorem 2.5(c). The forward orbit of a vertex, which is the full cycle
when the map is bijective and the orbit is finite. -/
def forwardOrbit {α : Type*} (f : α → α) (i : α) : Set α :=
  {j | ∃ k : ℕ, f^[k] i = j}

/-- Theorem 2.5(c). The vertex sets of the finite odd orbits. -/
def oddOrbits {α : Type*} (f : α → α) : Set (Set α) :=
  {S | ∃ i, S = forwardOrbit f i ∧ S.Finite ∧ Odd S.ncard}

/-- Theorem 2.5(a,d). The odd cycles as directed edge sets, retaining cyclic order. -/
def oddCycleEdges {α : Type*} (f : α → α) : Set (Set (α × α)) :=
  (fun S => {edge | edge.1 ∈ S ∧ f edge.1 = edge.2}) '' oddOrbits f

/-- Theorem 2.5(a,d). The finite odd cycles with both endpoints of each edge
centered in the integer coordinates of their limiting counterparts. -/
noncomputable def centeredOddCycles (n : ℕ) (d : ℝ) (E : ℤ → ℝ) :
    Set (Set (ℤ × ℤ)) :=
  (fun S : Set (Fin n × Fin n) =>
    (fun edge => (centeredLabel edge.1, centeredLabel edge.2)) '' S) ''
      oddCycleEdges (centeredRace n d E)

/-- Theorem 2.5. The statistics O_n and Ω_n of a finite permutation. -/
def oddStatistics {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ × ℕ :=
  (oddCycles σ, oddPoints σ)

/-- Theorem 2.5(c). The corresponding statistics of a reflected balanced rank. -/
noncomputable def orbitOddStatistics (f : ℤ → ℤ) : ℕ × ℕ :=
  let cycles := oddOrbits f
  (cycles.ncard, (⋃₀ cycles).ncard)

/-- Theorem 2.5 and Corollary 2.6. The law of the two odd-cycle statistics at each parity. -/
noncomputable def parityLimitLaw (odd : Bool) (d : ℝ) : Measure (ℕ × ℕ) :=
  parityNoise.map fun E => orbitOddStatistics (reflectedRank odd d E)

/-- Theorem 2.5. The total variation of two laws on the countable discrete space ℕ². -/
noncomputable def oddStatisticsTV (μ ν : Measure (ℕ × ℕ)) : ℝ :=
  (∑' p : ℕ × ℕ, |chance μ {p} - chance ν {p}|) / 2

/-- Theorem 2.5(d). The explicit exponential rate in the finite-size error bound. -/
noncomputable def parityRate (d : ℝ) : ℝ :=
  d ^ 3 * Real.exp (-4 / d) / 16896

end LuceCycles
