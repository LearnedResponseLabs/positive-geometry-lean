/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsDefs

/-! # Laminar, layer 9: definitions (to be frozen in `Laminar/FisherDefs.lean`)

Explicit tetrahedral Fisher geometry: the paper's `sec:barrier` and `sec:fibers` (rows LTC-6, tetrahedron part, LTC-7,
LTC-8 and LTC-10). A tetrahedron is `y : Fin 4 → Fin 3 → ℝ`: vertex `i` is `y i`, the face `F_i` is the one opposite
it, and `F_0` is the source. Barycentric coordinates are the forms layer's `λ_i = D_i / D` (`simplexForm_eq_bary`), so
`x` lies inside the tetrahedron exactly when every `bary y x i` is positive, and the flows and catchments below are
read in those coordinates. The weights `w_i > 0` are face weights: `w_i` belongs to `F_i`. -/

noncomputable section
open scoped Matrix
open Finset

namespace Laminar

/-- Barycentric coordinates of `x` in the simplex `y`: `λ_i = D_i(x) / D`, with `D_i(x)` the homogeneous determinant
of `y` with `y i` replaced by `x` (the convention of `simplexForm_eq_bary`). -/
def bary {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  (homog (Function.update y i x)).det / (homog y).det

/-- The slack `s_i(x) = b_i - ⟨a_i, x⟩` of the facet inequality `⟨a_i, x⟩ ≤ b_i` (`sec:barrier`). -/
def slack (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (i : Fin 4) (x : Fin 3 → ℝ) : ℝ :=
  b i - a i ⬝ᵥ x

/-- `(a, b)` describes the tetrahedron `y` facet by facet: the slack of facet `i` vanishes at the three vertices other
than `y i` and is positive at `y i`, so facet `i` is the face `F_i` opposite vertex `i`. -/
def FacetsOf (y : Fin 4 → Fin 3 → ℝ) (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) : Prop :=
  ∀ i, 0 < slack a b i (y i) ∧ ∀ j, j ≠ i → slack a b i (y j) = 0

/-- The weighted barrier `Φ_w = -Σ_i w_i log s_i` (`sec:barrier`); `Φ_1` is `barrier a b (fun _ => 1)`. -/
def barrier (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -∑ i, w i * Real.log (slack a b i x)

/-- The Fisher (Shahshahani) metric of the open simplex at `λ`: `g_λ(u, v) = Σ_i u_i v_i / λ_i`. -/
def fisherMetric (lam u v : Fin 4 → ℝ) : ℝ :=
  ∑ i, u i * v i / lam i

/-- The oriented barrier in barycentric coordinates, `Ψ = Σ_i c_i log λ_i` (`sec:fibers`, up to its constant). -/
def orientedBarrier (c lam : Fin 4 → ℝ) : ℝ :=
  ∑ i, c i * Real.log (lam i)

/-- The orientation of the face weights away from the source: `c = (w_0, -w_1, -w_2, -w_3)`. -/
def orientW (w : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then w i else -w i

/-- `ρ(t) = (e^{St} - 1) / S`, and `ρ(t) = t` if `S = 0` (`prop:exit`). -/
def rho (S t : ℝ) : ℝ :=
  if S = 0 then t else (Real.exp (S * t) - 1) / S

/-- The explicit Fisher flow from `λ`: `λ_i(t) = e^{-St} (λ_i + c_i ρ(t))` with `S = Σ_i c_i` (`prop:exit`). -/
def fisherFlow (c lam : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) : ℝ :=
  Real.exp (-(∑ j, c j) * t) * (lam i + c i * rho (∑ j, c j) t)

/-- The total sink weight `W = w_1 + w_2 + w_3`. -/
def sinkWeight (w : Fin 4 → ℝ) : ℝ :=
  w 1 + w 2 + w 3

/-- The point `q = Σ_{i ≥ 1} (w_i / W) v_i` of the source face (`cor:shares`). -/
def catchPoint (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) : Fin 3 → ℝ :=
  (w 1 / sinkWeight w) • y 1 + (w 2 / sinkWeight w) • y 2 + (w 3 / sinkWeight w) • y 3

/-- The catchment of the sink face `F_i`, `i ≥ 1`, up to boundaries: the points of the closed tetrahedron at which
`λ_i / w_i` is least among the sink faces. By `exit_rule` the flow line of an interior point with a unique least ratio
leaves through `F_i` exactly when the point lies here. -/
def catchment (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (i : Fin 4) : Set (Fin 3 → ℝ) :=
  {x | (∀ j, 0 ≤ bary y x j) ∧ ∀ j, j ≠ 0 → bary y x i / w i ≤ bary y x j / w j}

/-- The point of the section `λ_0 = s` of the tetrahedron with face coordinates `(μ_1, μ_2, 1 - μ_1 - μ_2)`:
`s v_0 + (1 - s)(μ_1 v_1 + μ_2 v_2 + (1 - μ_1 - μ_2) v_3)`. For fixed `s < 1` this is an affine bijection from the
parameter plane onto the plane of the section, so it multiplies every area by one constant and preserves shares. -/
def sectionPoint (y : Fin 4 → Fin 3 → ℝ) (s : ℝ) (μ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  s • y 0 + (1 - s) • (μ 0 • y 1 + μ 1 • y 2 + (1 - μ 0 - μ 1) • y 3)

/-- The parameter triangle of a section: `μ_1, μ_2 ≥ 0`, `μ_1 + μ_2 ≤ 1`. -/
def paramTriangle : Set (Fin 2 → ℝ) :=
  {μ | 0 ≤ μ 0 ∧ 0 ≤ μ 1 ∧ μ 0 + μ 1 ≤ 1}

/-- The area of the triangle `p q r` of Euclidean `ℝ³`: half the Euclidean length of `(q - p) × (r - p)`. -/
def triArea (p q r : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ m, (crossProduct (q - p) (r - p)) m ^ 2) / 2

/-- The area of the face `F_i`, the triangle of the three vertices other than `y i`. -/
def faceArea (y : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  triArea (y (i.succAbove 0)) (y (i.succAbove 1)) (y (i.succAbove 2))

/-- The one-parameter orbit of the positive torus through `λ` in direction `a`, normalised to the simplex:
`λ(s) ∝ λ ⊙ e^{s a}` (`rem:torus`). -/
def torusOrbit (lam a : Fin 4 → ℝ) (s : ℝ) (i : Fin 4) : ℝ :=
  lam i * Real.exp (s * a i) / ∑ j, lam j * Real.exp (s * a j)

end Laminar

namespace Laminar.FisherFixtures
open Laminar

/-- The tetrahedron `0, e_1, e_2, e_3`: the apex `v_0` at the origin and the source face `F_0 = e_1 e_2 e_3`
(`cor:shares`, the paragraph after it). -/
def cornerTet : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Its image under `diag(2, 1, 1)`. -/
def stretchedTet : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]]

end Laminar.FisherFixtures

