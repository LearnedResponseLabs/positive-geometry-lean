/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonTriangulation

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma dual_plane_cyclic (a b c : Fin 2 → ℝ) :
    (homog ![a,b,c]).det=(homog ![c,a,b]).det := by
  simp [DualFixtures.dual_homog_plane_det,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

lemma dual_polygon_rotate {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient X ![a,b,c]) :
    ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient (X ∘ finRotate (m+3)) ![a,b,c] := by
  intro a b c hab hbc
  have hb : b ≠ Fin.last (m+2) := by
    intro he; rw [he] at hbc; exact (Fin.le_last _).not_gt hbc
  have ha : a ≠ Fin.last (m+2) := by
    intro he; rw [he] at hab; exact (Fin.le_last _).not_gt hab
  rw [dual_orient_plane_tuple]
  simp only [Function.comp_apply]
  by_cases hc : c=Fin.last (m+2)
  · rw [hc,finRotate_last,dual_plane_cyclic]
    have h0 : (0 : Fin (m+3)) < finRotate (m+3) a := by
      change 0 < (finRotate (m+3) a).val
      rw [coe_finRotate_of_ne_last ha]
      omega
    have hab' : finRotate (m+3) a < finRotate (m+3) b := by
      change (finRotate (m+3) a).val < (finRotate (m+3) b).val
      rw [coe_finRotate_of_ne_last ha,coe_finRotate_of_ne_last hb]
      exact Nat.add_lt_add_right hab 1
    simpa only [dual_orient_plane_tuple] using hpos _ _ _ h0 hab'
  · have hab' : finRotate (m+3) a < finRotate (m+3) b := by
      change (finRotate (m+3) a).val < (finRotate (m+3) b).val
      rw [coe_finRotate_of_ne_last ha,coe_finRotate_of_ne_last hb]
      exact Nat.add_lt_add_right hab 1
    have hbc' : finRotate (m+3) b < finRotate (m+3) c := by
      change (finRotate (m+3) b).val < (finRotate (m+3) c).val
      rw [coe_finRotate_of_ne_last hb,coe_finRotate_of_ne_last hc]
      exact Nat.add_lt_add_right hbc 1
    simpa only [dual_orient_plane_tuple] using hpos _ _ _ hab' hbc'

lemma dual_polygon_cycle {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient X ![a,b,c]) (j : Fin (m+3)) :
    ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient (X ∘ finCycle j) ![a,b,c] := by
  have he (t : ℕ) : ∀ (Y : Config (m+3) 2),
      (∀ a b c,a < b → b < c → 0 < orient Y ![a,b,c]) →
      ∀ a b c,a < b → b < c → 0 < orient (Y ∘ (finRotate (m+3))^[t]) ![a,b,c] := by
    induction t with
    | zero => intro Y hY; simpa using hY
    | succ t ih =>
      intro Y hY
      intro a b c hab hbc
      simpa only [dual_orient_plane_tuple,Function.comp_apply,Function.iterate_succ_apply'] using
        ih (Y ∘ finRotate (m+3)) (dual_polygon_rotate Y hY) a b c hab hbc
  rw [finCycle_eq_finRotate_iterate]
  exact he j.val X hpos

end Laminar
