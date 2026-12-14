/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonFan
import Laminar.DualInteriorBary
import Laminar.DualPolygonPosition

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

def dualFanHull {m : ℕ} (X : Config (m+3) 2) (i : Fin (m+1)) :=
  convexHull ℝ (Set.range (X ∘ dualFanLabels m i))

lemma dual_fan_hull_old {m : ℕ} (X : Config (m+4) 2) (i : Fin (m+1)) :
    dualFanHull X i.castSucc=dualFanHull (X ∘ Fin.castSucc) i := by
  unfold dualFanHull
  congr 2
  ext j t
  fin_cases j <;> simp [dualFanLabels]
  all_goals apply congrArg (fun z : Fin (m+4) => X z t); apply Fin.ext; simp

lemma dual_fan_hull_last {m : ℕ} (X : Config (m+4) 2) :
    dualFanHull X (Fin.last (m+1))=
      convexHull ℝ (Set.range ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))]) := by
  unfold dualFanHull
  congr 2
  ext j t
  fin_cases j <;> simp [dualFanLabels]
  all_goals apply congrArg (fun z : Fin (m+4) => X z t); apply Fin.ext; simp

lemma dual_polygon_ear_disjoint {m : ℕ} (X : Config (m+4) 2)
    (hpos : ∀ a b c : Fin (m+4), a<b → b<c → 0<orient X ![a,b,c]) :
    Disjoint (hull (X ∘ Fin.castSucc)) (interior (dualFanHull X (Fin.last (m+1)))) := by
  obtain ⟨hD,hS⟩ := dual_polygon_ear_support X 1 (by simpa only [one_mul] using hpos)
  rw [Set.disjoint_left]
  intro p hp he
  have hn := dual_bary_nonpos_hull _ hD _ 2 (fun p hp => (hS p hp).1) p hp
  rw [dual_fan_hull_last] at he
  have hpos := dual_bary_pos_of_interior _ hD p he 2
  linarith

lemma dual_fan_hull_cover {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a<b → b<c → 0<orient X ![a,b,c]) :
    hull X=⋃ i : Fin (m+1), dualFanHull X i := by
  induction m with
  | zero =>
    have he : dualFanHull X 0=hull X := by
      have hl : dualFanLabels 0 0=id := by ext i; fin_cases i <;> rfl
      simp [dualFanHull,hl,hull]
    ext p
    constructor
    · intro hp; exact Set.mem_iUnion.mpr ⟨0,he.symm ▸ hp⟩
    · intro hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      have hi0 : i=0 := Fin.eq_zero i
      subst i
      exact he ▸ hi
  | succ m ih =>
    obtain ⟨hD,hS⟩ := dual_polygon_ear_support X 1 (by simpa only [one_mul] using hpos)
    have he := dual_hull_attach (Set.range (X ∘ Fin.castSucc)) ⟨X 0,⟨0,by simp⟩⟩
      _ hD 2 (dual_polygon_ear_common X) hS
    change convexHull ℝ (insert (X (Fin.last (m+3))) (Set.range (X ∘ Fin.castSucc))) = _ at he
    rw [dual_polygon_range_append] at he
    change hull X=hull (X ∘ Fin.castSucc) ∪ _ at he
    have hposold : ∀ a b c, a < b → b < c → 0 < orient (X ∘ Fin.castSucc) ![a,b,c] := by
      simpa only [one_mul] using dual_polygon_oriented_init X 1 (by simpa only [one_mul] using hpos)
    rw [he,ih (X ∘ Fin.castSucc) hposold]
    ext p
    simp only [Set.mem_union,Set.mem_iUnion]
    constructor
    · rintro (⟨i,hi⟩|hi)
      · exact ⟨i.castSucc,(dual_fan_hull_old X i).symm ▸ hi⟩
      · exact ⟨Fin.last (m+1),(dual_fan_hull_last X).symm ▸ hi⟩
    · rintro ⟨i,hi⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · exact fun hj => Or.inr (dual_fan_hull_last X ▸ hj)
      · exact fun hj => Or.inl ⟨j,dual_fan_hull_old X j ▸ hj⟩

lemma dual_fan_hull_disjoint {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a<b → b<c → 0<orient X ![a,b,c]) :
    ∀ i j : Fin (m+1), i ≠ j → Disjoint (interior (dualFanHull X i)) (interior (dualFanHull X j)) := by
  induction m with
  | zero => intro i j hij; exact False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))
  | succ m ih =>
    intro i j hij
    have hposold := dual_polygon_oriented_init X 1 (by simpa only [one_mul] using hpos)
    have hposold' : ∀ a b c, a<b → b<c → 0<orient (X ∘ Fin.castSucc) ![a,b,c] := by
      simpa only [one_mul] using hposold
    have hsub (t : Fin (m+1)) : interior (dualFanHull X t.castSucc) ⊆ hull (X ∘ Fin.castSucc) := by
      rw [dual_fan_hull_old]
      exact interior_subset.trans (by rw [dual_fan_hull_cover _ hposold']; exact Set.subset_iUnion (dualFanHull (X ∘ Fin.castSucc)) t)
    refine Fin.lastCases ?_ (fun a => ?_) i hij
    · intro hij
      refine Fin.lastCases ?_ (fun b => ?_) j hij
      · exact fun h => False.elim (h rfl)
      · intro _; exact ((dual_polygon_ear_disjoint X hpos).mono_left (hsub b)).symm
    · intro hij
      refine Fin.lastCases ?_ (fun b => ?_) j hij
      · intro _; exact (dual_polygon_ear_disjoint X hpos).mono_left (hsub a)
      · intro hab
        rw [dual_fan_hull_old,dual_fan_hull_old]
        exact ih _ hposold' a b (fun h => hab (congrArg Fin.castSucc h))

end Laminar
