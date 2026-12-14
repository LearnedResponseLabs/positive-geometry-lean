/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsDefs
import Laminar.FisherDefs
import Laminar.FlipDefs
import Laminar.CellDefs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


noncomputable section
open scoped Matrix
open Finset MeasureTheory

namespace Laminar
variable {n k : ℕ}

def polarAt (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ p ∈ S, ∑ i, z i * (p i - x i) ≤ 1}

def dualVolume (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) : ℝ :=
  (k.factorial : ℝ) * (volume (polarAt S x)).toReal

def cornerSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1}

def fanTiles (m : ℕ) : Finset (Finset (Fin (m + 3))) :=
  Finset.univ.image fun i : Fin (m + 1) => ({0, i.castSucc.succ, i.succ.succ} : Finset (Fin (m + 3)))

end Laminar

namespace Laminar.DualFixtures
open Laminar

def stdTriangle : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

def lamQuad : Config 4 2 := ![![0, 0], ![2, 0], ![1, 2], ![0, 1]]

end Laminar.DualFixtures
