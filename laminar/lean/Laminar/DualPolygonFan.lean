/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonReverse

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma dual_polygon_oriented_init {m : ℕ} (X : Config (m+4) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+4), a < b → b < c → 0 < d * orient X ![a,b,c]) :
    ∀ a b c : Fin (m+3), a < b → b < c →
      0 < d * orient (X ∘ Fin.castSucc) ![a,b,c] := by
  intro a b c hab hbc
  have h := hpos a.castSucc b.castSucc c.castSucc (by simpa using hab) (by simpa using hbc)
  simpa only [dual_orient_plane_tuple,Function.comp_apply] using h

lemma dual_polygon_first_init {m : ℕ} (X : Config (m+4) 2) :
    (X ∘ Fin.castSucc) ∘ dualFirstLabels m = X ∘ dualFirstLabels (m+1) := by
  ext i t
  apply congrArg (fun j : Fin (m+4) => X j t)
  apply Fin.ext
  rfl

lemma dual_polygon_three (X : Config 3 2) (d : ℝ)
    (hpos : ∀ a b c : Fin 3, a < b → b < c → 0 < d * orient X ![a,b,c])
    (x : Fin 2 → ℝ) (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X (fanTiles 0) x := by
  have hid : (![0,1,2] : Fin 3 → Fin 3)=id := by ext i; fin_cases i <;> rfl
  have hd := hpos 0 1 2 (by decide) (by decide)
  rw [orient,hid,Function.comp_id] at hd
  have hD : (homog X).det ≠ 0 := (mul_ne_zero_iff.mp hd.ne').2
  have hv : dualVolume (hull X) x=simplexForm X x := by
    apply dualVolume_simplex X x hD
    have hnn := (dual_bary_hull X hD x).mp (interior_subset hx)
    intro i
    have hn : (homog (Function.update X i x)).det ≠ 0 := by
      simpa only [Function.comp_id] using forms_generic_update X x hgen id Function.injective_id i
    exact lt_of_le_of_ne (hnn i) (Ne.symm (div_ne_zero hn hD))
  rw [hv,dual_fan_sum,Fin.sum_univ_one]
  have hl : dualFanLabels 0 0=id := by ext i; fin_cases i <;> rfl
  rw [hl,Function.comp_id]

/-- The fan identity on its first triangle's interior, for either uniform orientation. -/
lemma dual_polygon_fan_basepoint {m : ℕ} (X : Config (m+3) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < d * orient X ![a,b,c])
    (x : Fin 2 → ℝ) (hx : x ∈ interior (convexHull ℝ (Set.range (X ∘ dualFirstLabels m))))
    (hgen : Generic X x) : dualVolume (hull X) x=unionForm X (fanTiles m) x := by
  induction m generalizing d x with
  | zero =>
    have he : dualFirstLabels 0=id := by ext i; rfl
    rw [he,Function.comp_id] at hx
    exact dual_polygon_three X d hpos x hx hgen
  | succ m ih =>
    have hposold := dual_polygon_oriented_init X d hpos
    have hxold : x ∈ interior (hull (X ∘ Fin.castSucc)) :=
      interior_mono (dual_polygon_first_in_old X) hx
    have hxfirst : x ∈ interior (convexHull ℝ (Set.range ((X ∘ Fin.castSucc) ∘ dualFirstLabels m))) := by
      rwa [dual_polygon_first_init]
    have h := ih (X ∘ Fin.castSucc) d hposold x hxfirst (dual_polygon_generic_init X x hgen)
    rw [dual_polygon_append X d hpos x hxold hgen,h,dual_fan_sum_append]

/-- Removing the last ear, and reversing the fan when the point lies in that ear, covers every generic interior point. -/
lemma dual_polygon_fan_oriented {m : ℕ} (X : Config (m+3) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < d * orient X ![a,b,c])
    (x : Fin 2 → ℝ) (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x=unionForm X (fanTiles m) x := by
  induction m generalizing d x with
  | zero => exact dual_polygon_three X d hpos x hx hgen
  | succ m ih =>
    rcases dual_polygon_interior_split X d hpos x hx hgen with hxold | hxear
    · have h := ih (X ∘ Fin.castSucc) d (dual_polygon_oriented_init X d hpos) x hxold
        (dual_polygon_generic_init X x hgen)
      rw [dual_polygon_append X d hpos x hxold hgen,h,dual_fan_sum_append]
    · have hxfirst : x ∈ interior (convexHull ℝ
          (Set.range ((X ∘ dualPolygonRev (m+1)) ∘ dualFirstLabels (m+1)))) := by
        rwa [dual_polygon_first_reversed]
      have h := dual_polygon_fan_basepoint (X ∘ dualPolygonRev (m+1)) (-d)
        (dual_polygon_reverse_oriented X d hpos) x hxfirst (dual_generic_reversal X x hgen)
      have he : hull (X ∘ dualPolygonRev (m+1))=hull X := by
        unfold hull
        rw [dual_polygon_rev_range]
      rw [he,dual_fan_reversal] at h
      exact h

theorem dualVolume_polygon_fan {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c]) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X (fanTiles m) x := by
  exact dual_polygon_fan_oriented X 1 (by simpa only [one_mul] using hpos) x hx hgen

end Laminar
