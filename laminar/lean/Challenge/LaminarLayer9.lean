/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs

noncomputable section
open scoped Matrix
open Finset

/-! # Laminar, layer 9: frozen statements (to be frozen in `Challenge/LaminarLayer9.lean`) -/

namespace Laminar

/-! ## LTC-6, the tetrahedron (`prop:barrier` (a), (c)) -/

/-- **`prop:barrier` (a):** on a tetrahedron the unit-weight barrier is `log Ω_T` plus a constant, for any facet
description of it. -/
theorem barrier_one_eq_log_simplexForm (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) :
    ∃ C : ℝ, ∀ x, (∀ i, 0 < bary y x i) →
      barrier a b (fun _ => 1) x = Real.log (simplexForm y x) + C := by
  sorry

/-- **`prop:barrier` (c), strict convexity on the tetrahedron:** for positive weights the weighted barrier is
strictly convex on the open tetrahedron. -/
theorem barrier_strictConvexOn (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    StrictConvexOn ℝ {x | ∀ i, 0 < bary y x i} (barrier a b w) := by
  sorry

/-- **`prop:barrier` (c), the focus:** the unique minimiser on the open tetrahedron is `Σ_v (w_v / Σ w) v`, where
`w_v` is the weight of the face opposite `v`. -/
theorem barrier_min (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ i, 0 < bary y (∑ v, (w v / ∑ u, w u) • y v) i) ∧
      ∀ x, (∀ i, 0 < bary y x i) → x ≠ ∑ v, (w v / ∑ u, w u) • y v →
        barrier a b w (∑ v, (w v / ∑ u, w u) • y v) < barrier a b w x := by
  sorry

/-! ## LTC-7 (`lem:grad`, `prop:exit`) -/

/-- **`lem:grad`:** on the open simplex the Fisher gradient of `Ψ = Σ c_i log λ_i` is `c - S λ`, `S = Σ c_i`: it is
tangent, it represents `dΨ` on tangent vectors through the Fisher metric, and it is the only tangent vector that
does. -/
theorem fisher_gradient (c lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) (hsum : ∑ i, lam i = 1) :
    (∑ i, (c i - (∑ j, c j) * lam i) = 0) ∧
      (∀ u : Fin 4 → ℝ, ∑ i, u i = 0 →
        fisherMetric lam (fun i => c i - (∑ j, c j) * lam i) u = fderiv ℝ (orientedBarrier c) lam u) ∧
      ∀ V : Fin 4 → ℝ, ∑ i, V i = 0 →
        (∀ u : Fin 4 → ℝ, ∑ i, u i = 0 → fisherMetric lam V u = fderiv ℝ (orientedBarrier c) lam u) →
          V = fun i => c i - (∑ j, c j) * lam i := by
  sorry

/-- **`prop:exit`, the explicit solution:** `λ_i(t) = e^{-St}(λ_i + c_i ρ(t))` solves `λ̇ = c - S λ` with `λ(0) = λ`,
and stays on the plane `Σ λ_i = 1`. -/
theorem fisherFlow_solution (c lam : Fin 4 → ℝ) :
    (∀ t i, HasDerivAt (fun s => fisherFlow c lam s i) (c i - (∑ j, c j) * fisherFlow c lam t i) t) ∧
      fisherFlow c lam 0 = lam ∧
      (∑ i, lam i = 1 → ∀ t, ∑ i, fisherFlow c lam t i = 1) := by
  sorry

/-- **`prop:exit`, straight rays:** in Cartesian coordinates the flow line is
`x(t) = e^{-St} x + (1 - e^{-St}) x*`, `x* = Σ (c_i / S) v_i`, when `S ≠ 0`, and `x + t Σ c_i v_i` when `S = 0`. -/
theorem fisherFlow_cartesian (y : Fin 4 → Fin 3 → ℝ) (c lam : Fin 4 → ℝ) (t : ℝ) :
    ∑ i, fisherFlow c lam t i • y i =
      if ∑ j, c j = 0 then ∑ i, lam i • y i + t • ∑ i, c i • y i
      else Real.exp (-(∑ j, c j) * t) • ∑ i, lam i • y i +
        (1 - Real.exp (-(∑ j, c j) * t)) • ∑ i, (c i / ∑ j, c j) • y i := by
  sorry

/-- **`prop:exit`, `x* ∉ T`:** for oriented positive weights with `S ≠ 0`, the centre `x*` of the rays lies outside the
closed tetrahedron. -/
theorem xstar_not_mem (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (hS : ∑ j, orientW w j ≠ 0) :
    ∑ i, (orientW w i / ∑ j, orientW w j) • y i ∉ convexHull ℝ (Set.range y) := by
  sorry

/-- **`prop:exit`, the source is never reached:** along the forward flow `λ_0` stays positive. -/
theorem fisherFlow_source_pos (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (lam : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i)
    (t : ℝ) (ht : 0 ≤ t) :
    0 < fisherFlow (orientW w) lam t 0 := by
  sorry

/-- **`prop:exit`, the exit rule:** from an interior point the forward flow stays inside until a finite time, when it
reaches exactly the sink faces `F_i` that minimise `λ_i / w_i`; `w_0` plays no part. -/
theorem exit_rule (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (lam : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = 1) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, 0 ≤ t → t < T → ∀ i, 0 < fisherFlow (orientW w) lam t i) ∧
      ∀ i, (fisherFlow (orientW w) lam T i = 0 ↔ i ≠ 0 ∧ ∀ j, j ≠ 0 → lam i / w i ≤ lam j / w j) := by
  sorry

/-! ## LTC-8 (`cor:shares`) -/

/-- **`cor:shares`, catchments:** the catchment of `F_i` is the tetrahedron `conv(v_0, q, v_j, v_k)`,
`{i, j, k} = {1, 2, 3}`. -/
theorem catchment_eq_hull (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    catchment y w i = convexHull ℝ {y 0, catchPoint y w, y j, y k} := by
  sorry

/-- **`cor:shares`, shares on sections:** on every section parallel to `F_0`, including `F_0` (`s = 0`), the region
caught by `F_i` has share exactly `w_i / W` of the area. -/
theorem section_share (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i : Fin 4) (hi : i ≠ 0) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    MeasureTheory.volume {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w i} =
      ENNReal.ofReal (w i / sinkWeight w) * MeasureTheory.volume paramTriangle := by
  sorry

/-- **`cor:shares`, area weights:** the source face has less area than the three sink faces together, so with area
weights `w_i = area(F_i)` the common fiber density `area(F_0) / W` on the sink faces is less than the seed density. -/
theorem source_area_lt (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) :
    faceArea y 0 < faceArea y 1 + faceArea y 2 + faceArea y 3 := by
  sorry

/-- **`cor:shares`, affine naturality:** barycentric coordinates, and with them the flows and catchments for weights
carried along, are invariant under affine bijections. -/
theorem bary_affine (y : Fin 4 → Fin 3 → ℝ) (A : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i : Fin 4) :
    bary (fun j => A (y j)) (A x) i = bary y x i := by
  sorry

/-- **`cor:shares`, area weights are not carried along:** on `0, e_1, e_2, e_3` with source face `e_1 e_2 e_3` the area
shares of the sink faces are `1/3, 1/3, 1/3`; after `diag(2, 1, 1)` they are `1/5, 2/5, 2/5`. -/
theorem areaShares_not_affine :
    (∀ i : Fin 4, i ≠ 0 →
        faceArea FisherFixtures.cornerTet i /
            (faceArea FisherFixtures.cornerTet 1 + faceArea FisherFixtures.cornerTet 2 +
              faceArea FisherFixtures.cornerTet 3) = 1 / 3) ∧
      faceArea FisherFixtures.stretchedTet 1 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 1 / 5 ∧
      faceArea FisherFixtures.stretchedTet 2 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 2 / 5 ∧
      faceArea FisherFixtures.stretchedTet 3 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 2 / 5 := by
  sorry

/-! ## LTC-10 (`rem:torus`) -/

/-- **`rem:torus`, the limit:** as `s → -∞` a torus orbit tends to the point of the face spanned by the vertices
minimising `a`, with coordinates proportional to `λ` there. -/
theorem torusOrbit_tendsto (lam a : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i) :
    Filter.Tendsto (torusOrbit lam a) Filter.atBot
      (nhds fun i => if a i = Finset.univ.inf' Finset.univ_nonempty a then
        lam i / ∑ j ∈ Finset.univ.filter (fun j => a j = Finset.univ.inf' Finset.univ_nonempty a), lam j
        else 0) := by
  sorry

/-- **`rem:torus`, orbits from the source:** an orbit emanating from the interior of `F_0` has
`a_1 = a_2 = a_3 < a_0`; it is the open segment from its starting point to the apex `v_0`, so it reaches no sink face. -/
theorem torusOrbit_from_source (lam a : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i) (p : Fin 4 → ℝ)
    (hp : Filter.Tendsto (torusOrbit lam a) Filter.atBot (nhds p)) (hp0 : p 0 = 0) (hpi : ∀ i, i ≠ 0 → 0 < p i) :
    a 1 = a 2 ∧ a 2 = a 3 ∧ a 1 < a 0 ∧
      ∀ s, ∃ r, 0 < r ∧ r < 1 ∧ torusOrbit lam a s = fun i => (1 - r) * p i + r * (if i = 0 then 1 else 0) := by
  sorry

end Laminar
