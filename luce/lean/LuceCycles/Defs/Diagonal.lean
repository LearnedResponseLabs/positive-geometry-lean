-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Assignments

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Section 6.1. Which of the two squares grows at a step. -/
inductive Square
  | early
  | late
  deriving DecidableEq

/-- Section 6.1. The kept coordinates at cut `k`. -/
def Kept {m : ℕ} (side : Square) (k : ℕ) (i : Fin m) : Prop :=
  match side with
  | .early => index i ≤ k
  | .late => k < index i

/-- Section 6.1. The ordered times of the kept ranks, zero elsewhere, and their internal edges. -/
noncomputable def squareObservation {m : ℕ} (side : Square) (k : ℕ) (t : Clocks m) :
    Clocks m × PartialGraph m := by
  classical
  exact (fun j => if Kept side k j then orderedTime t j else 0,
    revealEdges (rankMap t) fun i j => Kept side k i ∧ Kept side k j)

/-- Section 6.1. A kept rank without a kept owner. -/
def Hole {m : ℕ} (side : Square) (k : ℕ) (G : PartialGraph m) (j : Fin m) : Prop :=
  Kept side k j ∧ FreeSlot G j

/-- Section 6.1. A kept label whose rank is outside the square. -/
def KeptHead {m : ℕ} (side : Square) (k : ℕ) (G : PartialGraph m) (i : Fin m) : Prop :=
  Kept side k i ∧ FreeLabel G i

/-- Section 6.1. The injection assigning each hole its owner, recorded owner to rank. -/
noncomputable def holeMatching {m : ℕ} (side : Square) (k : ℕ)
    (σ : Equiv.Perm (Fin m)) : PartialGraph m :=
  revealEdges σ fun i j => ¬ Kept side k i ∧ Kept side k j

/-- Section 6.1. The possible injections from the holes to unkept labels. -/
def possibleHoleMatchings {m : ℕ} (side : Square) (k : ℕ) (G : PartialGraph m) :
    Set (PartialGraph m) :=
  holeMatching side k '' completions G ∩
    {H | ∀ j, Hole side k G j → ∃ i, H.edge i = some j}

/-- Section 6.1. The clock threshold at the early or late square. -/
noncomputable def squareThreshold {m : ℕ} (side : Square) (k : ℕ) (t : Clocks m) : ℝ :=
  let j := if side = .early then k - 1 else k
  if h : j < m then orderedTime t ⟨j, h⟩ else 0

/-- Section 6.1. The continuous extension of `z/(exp z - 1)` at the origin. -/
noncomputable def holeG (z : ℝ) : ℝ := if z = 0 then 1 else z / (Real.exp z - 1)

/-- Section 6.1. The exponential CDF on the nonnegative time axis. -/
noncomputable def clockCDF (θ t : ℝ) : ℝ := 1 - Real.exp (-θ * t)

/-- Section 6.1. The early and late weights of assigning a hole to a label. -/
noncomputable def holeEdgeWeight (side : Square) (θ τ t : ℝ) : ℝ :=
  match side with
  | .early => θ * Real.exp (θ * (τ - t))
  | .late => θ * Real.exp (-θ * t) / clockCDF θ τ

/-- Section 6.1. Weight of a complete injection for the revealed holes. -/
noncomputable def holeWeight {m : ℕ} (side : Square) (θ keptTimes : Clocks m)
    (τ : ℝ) (H : PartialGraph m) : ℝ :=
  ∏ i : Fin m, match H.edge i with
    | none => 1
    | some j => holeEdgeWeight side (θ i) τ (keptTimes j)

/-- Section 6.1. Still unobserved clocks, residual in the early case and original in the late case. -/
noncomputable def unknownClocks {m : ℕ} (side : Square) (k : ℕ) (t : Clocks m) : Clocks m := by
  classical
  exact fun i => if Kept side k (rankMap t i) then 0
    else if side = .early then t i - squareThreshold side k t else t i

/-- Section 6.1. The product law for clocks not owning kept ranks, padded by zeros. -/
noncomputable def unknownClocksLaw {m : ℕ} (side : Square) (θ : Clocks m)
    (τ : ℝ) (G H : PartialGraph m) : Measure (Clocks m) := by
  classical
  exact Measure.pi fun i => if FreeLabel G i ∧ FreeLabel H i then
    match side with
    | .early => expMeasure (θ i)
    | .late => cond (expMeasure (θ i)) (Set.Iio τ)
    else Measure.dirac 0

/-- Sections 6.2–6.3. Constants in the bulk and regularity conditions. -/
structure RegularParameters where
  lower : ℝ
  upper : ℝ
  cap : ℝ
  epsilon : ℝ
  radius : ℝ
  zLower : ℝ
  bulk : ℝ
  minWidth : ℝ

/-- Section 6.2. The sign conditions and the relationship between the window constants. -/
def RegularParameters.Valid (p : RegularParameters) : Prop :=
  0 < p.lower ∧ p.lower < p.upper ∧ 0 < p.cap ∧ 0 < p.epsilon ∧
    0 < p.radius ∧ Real.exp p.radius - 1 < p.epsilon ∧ 0 < p.zLower ∧
    0 < p.bulk ∧ 1 ≤ p.minWidth

/-- Section 6.1. A step begins at an interior cut in the bulk. -/
def InBulk (p : RegularParameters) (m k : ℕ) (d : ℝ) : Prop :=
  1 ≤ k ∧ k < m ∧ p.bulk * width d ≤ k ∧ (k : ℝ) ≤ m - p.bulk * width d

/-- Section 6.2. `Z_k` counts the below-cut labels in the prescribed window with time below τ. -/
noncomputable def windowCount {m : ℕ} (p : RegularParameters) (d : ℝ) (k : ℕ)
    (t : Clocks m) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m =>
    (k : ℤ) - (⌊p.radius * width d⌋₊ : ℤ) ≤ index i ∧ index i < k ∧
      t i < squareThreshold .late k t).card

/-- Section 6.2, displays (E) and (L). Regularity in a single square. -/
def RegularStep {m : ℕ} (p : RegularParameters) (side : Square) (d : ℝ)
    (k : Fin m) (t : Clocks m) : Prop := by
  classical
  let w := width d
  let θ := rate (n := m) .fastFirst d
  let atCut := squareObservation (m := m) side (index k)
  let (keptTimes, G) := atCut t
  let τ := squareThreshold side (index k) t
  exact p.lower ≤ θ k * τ ∧ θ k * τ ≤ p.upper ∧
    match side with
    | .early =>
      (Set.ncard {j | Hole side (index k) G j} : ℝ) ≤ p.cap * w ∧
      (∑ i ∈ Finset.univ.filter (KeptHead side (index k) G), θ i) ≤ p.cap * w * θ k
    | .late =>
      (∑ j ∈ Finset.univ.filter (Hole side (index k) G),
        Real.exp (p.epsilon * θ k * keptTimes j)) ≤ p.cap * w ∧
        chance (conditionalLaw (clocksLaw m .fastFirst d) id atCut t)
          {x | (windowCount p d (index k) x : ℝ) < p.zLower * w} ≤ 1 / 4

/-- Section 6.2. A regular-step lower bound, with an independent bound after revealing the holes. -/
def EncounterBounds (p : RegularParameters) : Prop :=
  ∃ c > (0 : ℝ), ∀ (m : ℕ) (d : ℝ) (k : Fin m) (side : Square),
    slopeRange d → p.minWidth ≤ width d → InBulk p m (index k) d →
    let μ := clocksLaw m .fastFirst d
    let observe := squareObservation (m := m) side (index k)
    let more := fun t => (observe t, holeMatching side (index k) (rankMap t))
    let newLabel := fun i : Fin m => index i = if side = .early then index k + 1 else index k
    ∀ᵐ t ∂μ, RegularStep p side d k t →
      let G := (observe t).2
      let law := conditionalLaw μ rankMap observe t
      let law' := conditionalLaw μ rankMap more t
      (∀ h, KeptHead side (index k) G h →
        c / width d ≤ chance law {σ | newLabel (σ h)} ∧
        c / width d ≤ chance law' {σ | newLabel (σ h)}) ∧
      (∀ j, Hole side (index k) G j →
        c / width d ≤ chance law {σ | newLabel (σ.symm j)}) ∧
      c ≤ chance law {σ | ∃ i, newLabel i ∧
        ¬ Kept side (if side = .early then index k + 1 else index k - 1) (σ i)} ∧
      c ≤ chance law {σ | ∃ i, newLabel i ∧ ¬ Kept side (index k) (σ i)}

/-- Sections 6 and 8.1. Early only, late only or the synchronized independent pair. -/
inductive SquareFiltration
  | early
  | late
  | joint

/-- Sections 6 and 8.1. Geometry of the two cuts at a step of a filtration.
Run indices count upwards, including for the reflected late square. -/
def RunInBulk (p : RegularParameters) (m q N : ℕ) (d : ℝ)
    (f : SquareFiltration) : Prop :=
  ∀ j < N, match f with
    | .early => InBulk p m (q + j) d
    | .late => InBulk p m (m - (q + j)) d
    | .joint => InBulk p m (q + j) d ∧ InBulk p m (m - (q + j)) d

/-- Sections 6.3 and 11.1. Number of irregular steps in a run. -/
noncomputable def irregularCount {m : ℕ} (p : RegularParameters) (d : ℝ)
    (f : SquareFiltration) (q N : ℕ) (uv : Clocks m × Clocks m) : ℕ := by
  classical
  let regular := fun (side : Square) (c : ℕ) (t : Clocks m) =>
    ∃ k : Fin m, index k = c ∧ RegularStep p side d k t
  exact ((Finset.range N).filter fun j => ¬ match f with
    | .early => regular .early (q + j) uv.1
    | .late => regular .late (m - (q + j)) uv.2
    | .joint => regular .early (q + j) uv.1 ∧ regular .late (m - (q + j)) uv.2).card

/-- Sections 6.3 and 11.1. Probability that a bulk run has too many irregular steps. -/
noncomputable def irregularTail (p : RegularParameters) (m q N : ℕ)
    (d δ : ℝ) (f : SquareFiltration) : ℝ :=
  let μ := clocksLaw m .fastFirst d
  chance (μ.prod μ) {uv | δ * N / width d < (irregularCount p d f q N uv : ℝ)}

/-- Section 6.3, display (envelope). A summable majorant uniform in size and position. -/
def IrregularEnvelope (p : RegularParameters) : Prop :=
  ∀ δ > (0 : ℝ), ∃ w₀ : ℝ, p.minWidth ≤ w₀ ∧ ∃ Cδ > (0 : ℝ),
    ∀ d : ℝ, slopeRange d → w₀ ≤ width d →
      ∃ pTail : ℕ → ℝ, (∀ M, 0 ≤ pTail M) ∧
        (∀ (m q N : ℕ) (f : SquareFiltration), 1 ≤ N → RunInBulk p m q N d f →
          irregularTail p m q N d δ f ≤ pTail N) ∧
        (let f := fun N : ℕ => sSup {r : ℝ | ∃ M : ℕ,
           ((N + 1 : ℕ) : ℝ) / 2 ≤ M ∧ M ≤ N + 1 ∧ r = pTail M}
         Summable f ∧ (∑' N, f N) ≤ Cδ * width d ^ 2)

end LuceCycles
