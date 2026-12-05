-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Limits
import Mathlib.Probability.Kernel.CondDistrib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace LuceCycles

/-- Section 3.2. A partial permutation represented by its revealed outgoing edges. -/
structure PartialGraph (n : ℕ) where
  edge : Fin n → Option (Fin n)

/-- Sections 3 and 4. The graph with no revealed edges is always available. -/
instance {n : ℕ} : Nonempty (PartialGraph n) := ⟨⟨fun _ => none⟩⟩

/-- Sections 3 and 4. The finite set of partial graph observations has discrete sigma-algebra. -/
instance {n : ℕ} : MeasurableSpace (PartialGraph n) := ⊤

/-- Sections 3 and 4. Partial graph observations are discrete. -/
instance {n : ℕ} : DiscreteMeasurableSpace (PartialGraph n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (PartialGraph n) ⊤)

/-- Sections 3 and 4. Partial graph observations can be enumerated. -/
instance {n : ℕ} : Fintype (PartialGraph n) :=
  Fintype.ofEquiv (Fin n → Option (Fin n))
    ⟨PartialGraph.mk, PartialGraph.edge, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- Section 3.2. There are no revealed incoming edges at a free slot. -/
def FreeSlot {n : ℕ} (G : PartialGraph n) (r : Fin n) : Prop :=
  ∀ i, G.edge i ≠ some r

/-- Section 3.2. A label with no revealed outgoing edge is a free label. -/
def FreeLabel {n : ℕ} (G : PartialGraph n) (i : Fin n) : Prop :=
  G.edge i = none

/-- Section 3.2. A directed path of zero or more revealed edges. -/
def Reaches {n : ℕ} (G : PartialGraph n) (s t : Fin n) : Prop :=
  Relation.ReflTransGen (fun i j => G.edge i = some j) s t

/-- Sections 3.2 and 4. Membership of two marks in the same revealed component. -/
def SameComponent {n : ℕ} (G : PartialGraph n) (s t : Fin n) : Prop :=
  Reaches G s t ∨ Reaches G t s

/-- Sections 3.2 and 4. The component of the mark has closed. -/
def ClosedComponent {n : ℕ} (G : PartialGraph n) (s : Fin n) : Prop :=
  ∃ t, G.edge s = some t ∧ Reaches G t s

/-- Section 3.2. The set of complete permutations compatible with revealed edges. -/
def completions {n : ℕ} (G : PartialGraph n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ i j, G.edge i = some j → σ i = j}

/-- Section 4. The law that chooses the remaining matching uniformly. -/
noncomputable def uniformCompletion {n : ℕ} (G : PartialGraph n) :
    Measure (Equiv.Perm (Fin n)) :=
  uniformOn (completions G)

/-- Sections 3 and 4. Reveal the edges of the given permutation selected by a rule. -/
noncomputable def revealEdges {n : ℕ} (σ : Equiv.Perm (Fin n))
    (keep : Fin n → Fin n → Prop) : PartialGraph n := by
  classical
  exact ⟨fun i => if keep i (σ i) then some (σ i) else none⟩

/-- Sections 3 and 4. Extend a partial graph by revealing the selected new edges. -/
noncomputable def extendGraph {n : ℕ} (G : PartialGraph n) (σ : Equiv.Perm (Fin n))
    (keep : Fin n → Fin n → Prop) : PartialGraph n :=
  ⟨fun i => (G.edge i).orElse (fun _ => (revealEdges σ keep).edge i)⟩

/-- Section 4.5. Number of open paths, equivalently the number of free labels. -/
noncomputable def openPathCount {n : ℕ} (G : PartialGraph n) : ℕ := by
  classical
  exact (Finset.univ.filter (FreeLabel G)).card

/-- Section 4.5. Fraction of vertices in closed components. -/
noncomputable def closedFraction {n : ℕ} (G : PartialGraph n) : ℝ := by
  classical
  exact ((Finset.univ.filter (ClosedComponent G)).card : ℝ) / n

/-- Section 4.5. Largest number of vertices in an open path. -/
noncomputable def longestOpenPath {n : ℕ} (G : PartialGraph n) : ℕ := by
  classical
  exact Finset.univ.sup fun s : Fin n =>
    if ClosedComponent G s then 0 else (Finset.univ.filter (SameComponent G s)).card

/-- Sections 3–6 and 10. A regular conditional law evaluated at the observation. -/
noncomputable def conditionalLaw {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → B) (obs : Ω → A)
    (ω : Ω) : Measure B :=
  condDistrib X obs μ (obs ω)

/-- Sections 4 and 10. A probability law supported by the indicated completions. -/
def SupportedBy {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) : Prop :=
  ∀ᵐ x ∂μ, x ∈ S

/-- Section 4.1. The weight function normalized over the indicated possible assignments. -/
noncomputable def weightedFinite {α : Type*} [Fintype α] [MeasurableSpace α]
    (S : Set α) (weight : α → ℝ) : Measure α := by
  classical
  let candidates := Finset.univ.filter (· ∈ S)
  exact ∑ x ∈ candidates, ENNReal.ofReal
    (weight x / ∑ y ∈ candidates, weight y) • Measure.dirac x

/-- Section 4.1. Two probabilities differ by a factor of at most `K`. -/
def RatioBound (K p q : ℝ) : Prop := p ≤ K * q ∧ q ≤ K * p

/-- Section 4.1, after display (matching-weight). The switch bound compares slots
or owners after every partial exposure inside the block. -/
def SwitchBound {n : ℕ} (μ : Measure (Equiv.Perm (Fin n))) (G : PartialGraph n)
    (rows slots : Set (Fin n)) (K : ℝ) : Prop :=
  ∀ H : PartialGraph n, (∀ i j, H.edge i = some j → i ∈ rows ∧ j ∈ slots) →
    0 < chance μ (completions H) →
    (∀ i ∈ rows, FreeLabel G i → FreeLabel H i →
      ∀ j ∈ slots, FreeSlot G j → FreeSlot H j →
        ∀ j' ∈ slots, FreeSlot G j' → FreeSlot H j' →
          RatioBound K
            (given μ {σ | σ i = j} (completions H))
            (given μ {σ | σ i = j'} (completions H))) ∧
    (∀ j ∈ slots, FreeSlot G j → FreeSlot H j →
      ∀ i ∈ rows, FreeLabel G i → FreeLabel H i →
        ∀ i' ∈ rows, FreeLabel G i' → FreeLabel H i' →
          RatioBound K
            (given μ {σ | σ i = j} (completions H))
            (given μ {σ | σ i' = j} (completions H)))

/-- Section 4.2. External slots have their path head outside the block's free labels. -/
noncomputable def externalSlots {n : ℕ} (G : PartialGraph n)
    (rows slots : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact slots.filter fun r => FreeSlot G r ∧ ¬ ∃ i ∈ rows, Reaches G r i

/-- Section 4.3. The matching and an independent uniform order of all slots. -/
noncomputable def holdbackLaw {n : ℕ} (μ : Measure (Equiv.Perm (Fin n))) :
    Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  μ.prod (uniformFinite (Equiv.Perm (Fin n)))

/-- Section 4.3. The graph after the first `r` queries in the recorded order
restricted to the original free slots outside the held set. -/
noncomputable def holdbackHistory {n : ℕ} (G : PartialGraph n) (held : Finset (Fin n))
    (r : ℕ) (sample : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : PartialGraph n := by
  classical
  let order := (List.ofFn fun j : Fin n => sample.2 j).filter
    (fun j => decide (FreeSlot G j ∧ j ∉ held))
  exact extendGraph G sample.1 (fun _ j => j ∈ order.take r)

/-- Legacy holdback bound used by the domain witness. Current Lemma 4.3 uses K/k for closure and 2K/k for merger. -/
noncomputable def holdbackBound (K : ℝ) (k : ℕ) : ℝ :=
  2 * K * (1 + Real.log ((k : ℝ) + 1)) / k

/-- Sections 4.5 and 5.3. The three bulk hypotheses of the weighted completion lemma. -/
def WeightedHypotheses {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (G : (k : ℕ) → Ω k → PartialGraph (k + 1)) : Prop :=
  DivergesInProbability μ (fun k ω => (openPathCount (G k ω) : ℝ)) ∧
  InProbability μ (fun k ω => closedFraction (G k ω)) 0 ∧
  InProbability μ (fun k ω => (longestOpenPath (G k ω) : ℝ) / (k + 1)) 0

/-- Sections 4.5 and 5.3. Every deterministic mark stays in an open path with high probability. -/
def MarksStayOpen {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (G : (k : ℕ) → Ω k → PartialGraph (k + 1)) : Prop :=
  ∀ s : (k : ℕ) → Fin (k + 1),
    WithHighProbability μ (fun k => {ω | ¬ ClosedComponent (G k ω) (s k)})

/-- Sections 4.5 and 5.3. Distance of the conditional completion law from uniform. -/
noncomputable def completionDistance {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (σ : Ω → Equiv.Perm (Fin n))
    (obs : Ω → A) (G : Ω → PartialGraph n) (ω : Ω) : ℝ :=
  finiteTV (conditionalLaw μ σ obs ω) (uniformCompletion (G ω))

/-- Lemmas 4.3 and 10.10. A sample consists of the completion followed by
the recorded slot order. The order may depend on earlier revealed edges or
on auxiliary randomness. Its joint law must preserve the completion marginal. -/
def HoldbackOrderLaw {n : ℕ} (μ : Measure (Equiv.Perm (Fin n)))
    (ν : Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) : Prop :=
  IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ

end LuceCycles
