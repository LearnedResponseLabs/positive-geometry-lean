/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

/-! # Laminar, layer 6 (first batch): definitions (to be frozen in `Laminar/SectionDefs.lean`)

Planar sections of a stacked fill in `ℝ³` (the paper's `sec:sections`: `prop:sections`, the spine half of
`prop:realizations`(b) and the six-point lemma of `prop:realizations`(c)), for one fixed realization. Statements that
quantify over realizations, the boundary order of the section and the disk of `prop:disks`(b) are left for the second
batch. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- The point where the line from `x` to `y` meets the zero set of the affine form `h` (meaningful when
`h x ≠ h y`). -/
def crossPt (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ) : Fin k → ℝ :=
  x + (h x / (h x - h y)) • (y - x)

/-- The affine form `h` strictly separates the colouring: positive at the points coloured `true`, negative at those
coloured `false`. -/
def StrictlySeparates (X : Config n k) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (col : Fin n → Bool) : Prop :=
  ∀ i, (col i = true → 0 < h (X i)) ∧ (col i = false → h (X i) < 0)

/-- The colouring restricted to the labels `S` is strictly separable. -/
def SeparableOn (X : Config n k) (S : Finset (Fin n)) (col : Fin n → Bool) : Prop :=
  ∃ h : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∀ i ∈ S, (col i = true → 0 < h (X i)) ∧ (col i = false → h (X i) < 0)

/-- The section of the hull of the labels `S` by the zero set of `h`. -/
def planeSection (X : Config n k) (S : Finset (Fin n)) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ convexHull ℝ (X '' (S : Set (Fin n))) ∧ h x = 0}

/-- The corners of the section: the crossings of the tile edges whose ends have different colours. -/
def sectionCorners (X : Config n k) (K : Finset (Finset (Fin n))) (col : Fin n → Bool)
    (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Set (Fin k → ℝ) :=
  {q | ∃ a b, col a = true ∧ col b = false ∧ (∃ T ∈ K, a ∈ T ∧ b ∈ T) ∧ q = crossPt h (X a) (X b)}

/-- The crossings of the edges of one tile `T` whose ends have different colours. -/
def tileCorners (X : Config n k) (T : Finset (Fin n)) (col : Fin n → Bool) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    Set (Fin k → ℝ) :=
  {q | ∃ a ∈ T, ∃ b ∈ T, col a = true ∧ col b = false ∧ q = crossPt h (X a) (X b)}

end Laminar
