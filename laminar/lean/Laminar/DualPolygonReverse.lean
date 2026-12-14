/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonAppend

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

lemma dual_polygon_rev_pos {m : ℕ} (i : Fin (m+3)) (hi : i ≠ 0) :
    0 < dualPolygonRev m i := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
  simp [dualPolygonRev]

lemma dual_polygon_rev_lt {m : ℕ} (a b : Fin (m+3)) (ha : a ≠ 0) (hab : a < b) :
    dualPolygonRev m b < dualPolygonRev m a := by
  have hb : b ≠ 0 := by intro h; rw [h] at hab; exact (Fin.zero_le _).not_gt hab
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr ha
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hb
  simpa [dualPolygonRev] using hab

lemma dual_plane_reverse (a b c : Fin 2 → ℝ) :
    (homog ![a,b,c]).det= -(homog ![c,b,a]).det := by
  simp [DualFixtures.dual_homog_plane_det]
  ring

lemma dual_polygon_reverse_oriented {m : ℕ} (X : Config (m+3) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < d * orient X ![a,b,c]) :
    ∀ a b c : Fin (m+3), a < b → b < c →
      0 < (-d) * orient (X ∘ dualPolygonRev m) ![a,b,c] := by
  intro a b c hab hbc
  have hb : b ≠ 0 := by intro h; rw [h] at hab; exact (Fin.zero_le _).not_gt hab
  have hc : c ≠ 0 := by intro h; rw [h] at hbc; exact (Fin.zero_le _).not_gt hbc
  have hcb := dual_polygon_rev_lt b c hb hbc
  rw [dual_orient_plane_tuple]
  simp only [Function.comp_apply]
  by_cases ha : a=0
  · rw [ha]
    simp only [dualPolygonRev,Fin.cases_zero]
    rw [dual_plane_swap]
    have h := hpos 0 (dualPolygonRev m c) (dualPolygonRev m b) (dual_polygon_rev_pos c hc) hcb
    rw [dual_orient_plane_tuple] at h
    simpa only [dualPolygonRev,neg_mul_neg] using h
  · have hba := dual_polygon_rev_lt a b ha hab
    rw [dual_plane_reverse]
    have h := hpos (dualPolygonRev m c) (dualPolygonRev m b) (dualPolygonRev m a) hcb hba
    rw [dual_orient_plane_tuple] at h
    nlinarith

lemma dual_generic_reversal {m : ℕ} (X : Config (m+3) 2) (x : Fin 2 → ℝ) (hgen : Generic X x) :
    Generic (X ∘ dualPolygonRev m) x := by
  intro f hf
  simpa only [Function.comp_assoc] using hgen (dualPolygonRev m ∘ f)
    ((dual_polygon_rev_involutive m).injective.comp hf)

lemma dual_range_perm {n k : ℕ} (y : Config n k) (s : Equiv.Perm (Fin n)) :
    Set.range (y ∘ s)=Set.range y := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨s i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨s.symm i,by simp⟩

lemma dual_polygon_first_reversed {m : ℕ} (X : Config (m+4) 2) :
    convexHull ℝ (Set.range ((X ∘ dualPolygonRev (m+1)) ∘ dualFirstLabels (m+1))) =
      convexHull ℝ (Set.range ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))]) := by
  have hf : dualFirstLabels (m+1)=dualFanLabels (m+1) 0 := by
    ext i; fin_cases i <;> rfl
  rw [hf,dual_fan_reversed_labels]
  have he : X ∘ dualFanLabels (m+1) (Fin.rev 0)=
      ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] := by
    ext i t
    fin_cases i <;> simp [dualFanLabels]
    all_goals apply congrArg (fun j : Fin (m+4) => X j t); apply Fin.ext; simp <;> omega
  rw [he,dual_range_perm]

end Laminar
