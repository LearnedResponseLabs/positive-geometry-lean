/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Laminar: the fibers' density on the sink faces

Corollary `cor:shares`, the clause on area weights: seeded uniformly on the source face, the fibers end on the sink faces
with average density `area(F_0) / W` times the seed density. The seeds and the sink faces are measured through their
parameter triangles, the reading the paper's shares already take (`section_share`): a parameter triangle has area `1/2`,
and `sectionPoint` and `sinkPoint` multiply every area by one constant, twice the area of the face.

Definitions go to `Laminar/FiberDensityDefs.lean`; theorems to `Challenge/LaminarFiberDensity.lean`. `bary`, `fisherFlow`,
`orientW`, `catchment`, `sectionPoint`, `paramTriangle`, `faceArea` and `sinkWeight` are layer 9's, unchanged. -/

noncomputable section
open scoped Matrix
open Finset MeasureTheory

namespace Laminar

/-- The barycentric coordinates of the seed with parameter `μ` on the source face: `λ = (0, μ_1, μ_2, 1 - μ_1 - μ_2)`. -/
def seedBary (μ : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![0, μ 0, μ 1, 1 - μ 0 - μ 1]

/-- The least sink ratio `r = min_{i ≥ 1} λ_i / w_i` (`prop:exit`). -/
def exitRatio (w lam : Fin 4 → ℝ) : ℝ :=
  min (lam 1 / w 1) (min (lam 2 / w 2) (lam 3 / w 3))

/-- The exit time, the `T` with `ρ(T) = r`: `log(1 + S r) / S`, and `r` if `S = 0`. -/
def exitTime (w lam : Fin 4 → ℝ) : ℝ :=
  if ∑ j, orientW w j = 0 then exitRatio w lam
  else Real.log (1 + (∑ j, orientW w j) * exitRatio w lam) / ∑ j, orientW w j

/-- The exit map: the point where the flow line from the seed with parameter `μ` leaves the tetrahedron, the flow at the
exit time read through the vertices. -/
def exitPoint (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (μ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ∑ i, fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i • y i

/-- The closed face `F_i`, the part of the closed tetrahedron where `λ_i = 0`. -/
def sinkFace (y : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : Set (Fin 3 → ℝ) :=
  {x | (∀ j, 0 ≤ bary y x j) ∧ bary y x i = 0}

/-- Seeds of density `ρ` per unit area of the source face, in the face's parameter triangle: `sectionPoint y 0` multiplies
area by `2 area(F_0)`, so the total mass is `ρ area(F_0)`. -/
def seedMeasure (y : Fin 4 → Fin 3 → ℝ) (ρ : ℝ) : Measure (Fin 2 → ℝ) :=
  ENNReal.ofReal (ρ * (2 * faceArea y 0)) • volume.restrict paramTriangle

/-- The pushforward of the seeds under the exit map: where the fibers end. -/
def fiberMeasure (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (ρ : ℝ) : Measure (Fin 3 → ℝ) :=
  (seedMeasure y ρ).map (exitPoint y w)

/-- The average density of the fibers on `F_i`: their mass there per unit area of the face. -/
def avgFiberDensity (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (ρ : ℝ) (i : Fin 4) : ℝ :=
  (fiberMeasure y w ρ (sinkFace y i)).toReal / faceArea y i

/-- The point of the sink face `F_i = v_0 v_j v_k` with parameters `β`: `β_0 v_0 + β_1 v_j + (1 - β_0 - β_1) v_k`. -/
def sinkPoint (y : Fin 4 → Fin 3 → ℝ) (j k : Fin 4) (β : Fin 2 → ℝ) : Fin 3 → ℝ :=
  β 0 • y 0 + β 1 • y j + (1 - β 0 - β 1) • y k

/-- The fibers' density at a point of `F_i` whose coordinate at `v_0` is `b`, per unit area of the face:
`ρ (area(F_0) / area(F_i)) (w_i / w_0) (w_0 / (w_0 - S b))^3`. -/
def fiberDensity (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (ρ : ℝ) (i : Fin 4) (b : ℝ) : ℝ :=
  ρ * (faceArea y 0 / faceArea y i) * (w i / w 0) * (w 0 / (w 0 - (∑ j, orientW w j) * b)) ^ 3


end Laminar
