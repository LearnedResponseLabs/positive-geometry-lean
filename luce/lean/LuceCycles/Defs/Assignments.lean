-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Preliminary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Section 4.1. Deterministic interval memberships of the individual clocks. -/
def memberships {n : ℕ} {B : Type*} (bin : ℝ → B) (t : Clocks n) : Fin n → B := bin ∘ t

/-- Section 4.1. The rank-slot times in increasing order. -/
noncomputable def orderedTimes {n : ℕ} (t : Clocks n) : Clocks n := orderedTime t

/-- Section 4.1. The observation of times, memberships and the chosen initial edges. -/
noncomputable def assignmentObservation {n : ℕ} {B : Type*} (θ : Fin n → ℝ) (bin : ℝ → B)
    (choose : (Fin n → B) → (Fin n → ℝ) → Finset (Fin n)) (t : Clocks n) :
    Clocks n × (Fin n → B) × PartialGraph n :=
  let b := memberships bin t
  (orderedTimes t, b, revealEdges (rankMap t) (fun i _ => i ∈ choose b θ))

/-- Section 4.1. Combine compatible initial and further observations of edges. -/
def combineGraphs {n : ℕ} (G H : PartialGraph n) : PartialGraph n :=
  ⟨fun i => (G.edge i).orElse (fun _ => H.edge i)⟩

/-- Section 4.1. All completions with the indicated bin memberships and edges. -/
def binCompletions {n : ℕ} {B : Type*} (bin : ℝ → B) (t : Clocks n) (b : Fin n → B)
    (G : PartialGraph n) : Set (Equiv.Perm (Fin n)) :=
  {π ∈ completions G | ∀ i, bin (t (π i)) = b i}

/-- Section 4.1, display (matching-weight). Multiplicative weight of free assignments. -/
noncomputable def assignmentWeight {n : ℕ} (θ t : Clocks n)
    (G : PartialGraph n) (π : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ∏ i ∈ Finset.univ.filter (FreeLabel G), Real.exp (-θ i * t (π i))

/-- Section 4.1. Restriction of a complete permutation to one bin's free labels. -/
noncomputable def binMatching {n : ℕ} {B : Type*} (b : Fin n → B) (x : B)
    (G : PartialGraph n) (π : Equiv.Perm (Fin n)) : PartialGraph n :=
  revealEdges π (fun i _ => b i = x ∧ FreeLabel G i)

/-- Section 4.1. The weight of a bin's free matching, expressed on its own rows. -/
noncomputable def partialWeight {n : ℕ} (θ t : Clocks n) (H : PartialGraph n) : ℝ :=
  ∏ i : Fin n, match H.edge i with
    | none => 1
    | some j => Real.exp (-θ i * t j)

/-- Section 4.1. The free rows and free slots inside one bin. -/
def binRows {n : ℕ} {B : Type*} (b : Fin n → B) (x : B) (G : PartialGraph n) : Set (Fin n) :=
  {i | b i = x ∧ FreeLabel G i}

/-- Section 4.1. The free slots inside one bin. -/
def binSlots {n : ℕ} {B : Type*} (bin : ℝ → B) (t : Clocks n) (x : B)
    (G : PartialGraph n) : Set (Fin n) :=
  {j | bin (t j) = x ∧ FreeSlot G j}

end LuceCycles
