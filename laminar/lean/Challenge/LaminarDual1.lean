/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualDefs

noncomputable section
open scoped Matrix
open Finset MeasureTheory

namespace Laminar
variable {n k : ℕ}

theorem volume_cornerSimplex (k : ℕ) : volume (cornerSimplex k) = ENNReal.ofReal (1 / k.factorial) := by
  sorry

theorem volume_paramTriangle : volume paramTriangle = ENNReal.ofReal (1 / 2) := by
  sorry

theorem polarAt_convexHull (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) :
    polarAt (convexHull ℝ S) x = polarAt S x := by
  sorry

theorem volume_polarAt_lt_top (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) (hx : x ∈ interior (convexHull ℝ S)) :
    volume (polarAt (convexHull ℝ S) x) < ⊤ := by
  sorry

theorem dualVolume_pos (X : Config n k) (x : Fin k → ℝ) (hx : x ∈ interior (hull X)) :
    0 < dualVolume (hull X) x := by
  sorry

theorem dualVolume_simplex (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    dualVolume (convexHull ℝ (Set.range y)) x = simplexForm y x := by
  sorry

theorem dualVolume_simplex_two (y : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    2 * (volume (polarAt (convexHull ℝ (Set.range y)) x)).toReal = simplexForm y x := by
  sorry

theorem dualVolume_simplex_three (y : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    6 * (volume (polarAt (convexHull ℝ (Set.range y)) x)).toReal =
      |(homog y).det| ^ 3 / ∏ i, (homog (Function.update y i x)).det := by
  sorry

theorem dualVolume_stack (S : Set (Fin k → ℝ)) (u : Fin k → Fin k → ℝ) (v x : Fin k → ℝ)
    (hu : ∀ i, u i ∈ S) (hx : x ∈ interior (convexHull ℝ S))
    (hF : ∀ p ∈ S, 0 ≤ (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u p)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det)
    (hFx : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det ≠ 0)
    (hv : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u v)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det < 0)
    (hnew : ∀ i, ∀ p ∈ S, 0 ≤ (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) p)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) x)).det)
    (hnewx : ∀ i, (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) x)).det ≠ 0) :
    dualVolume (convexHull ℝ (insert v S)) x =
      dualVolume (convexHull ℝ S) x + simplexForm (Fin.snoc (α := fun _ => Fin k → ℝ) u v) x := by
  sorry

theorem dualVolume_circuit_two (X : Config 4 2) (hgp : GeneralPosition X) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x ∧
      dualVolume (hull X) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  sorry

theorem dualVolume_circuit_three (X : Config 5 3) (hgp : GeneralPosition X) (x : Fin 3 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x ∧
      dualVolume (hull X) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  sorry

theorem dualVolume_polygon_fan {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c]) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X (fanTiles m) x := by
  sorry

theorem dualVolume_polygon_triangulation {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c])
    (T : Finset (Finset (Fin (m + 3)))) (hT : IsTriangulation X T) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X T x := by
  sorry

theorem dualVolume_stacking (X : Config n k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (x : Fin k → ℝ) (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X K x := by
  sorry

end Laminar

namespace Laminar.DualFixtures
open Laminar

theorem stdTriangle_centroid : dualVolume (convexHull ℝ (Set.range stdTriangle)) ![1/3, 1/3] = 27 := by
  sorry

theorem lamQuad_dualVolume (x : Fin 2 → ℝ) (hx : x ∈ interior (hull lamQuad)) (hgen : Generic lamQuad x) :
    dualVolume (hull lamQuad) x =
      (4 + 4 * x 0 - x 1) / (x 0 * x 1 * (1 + x 0 - x 1) * (4 - 2 * x 0 - x 1)) := by
  sorry

end Laminar.DualFixtures
