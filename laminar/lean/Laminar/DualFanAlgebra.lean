/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualFixtures
import Laminar.FormsTiles

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

def dualFanLabels (m : ℕ) (i : Fin (m+1)) : Fin 3 → Fin (m+3) :=
  ![0,i.castSucc.succ,i.succ.succ]

lemma dual_fan_labels_strict (m : ℕ) (i : Fin (m+1)) : StrictMono (dualFanLabels m i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j
  · change (0 : ℕ) < i.val + 1
    omega
  · change i.val + 1 < i.val + 2
    omega

lemma dual_fan_map_injective (m : ℕ) :
    Function.Injective (fun i : Fin (m+1) => ({0,i.castSucc.succ,i.succ.succ} : Finset (Fin (m+3)))) := by
  intro i j he
  change ({0,i.castSucc.succ,i.succ.succ} : Finset (Fin (m+3))) =
    {0,j.castSucc.succ,j.succ.succ} at he
  have hi : i.castSucc.succ ∈ ({0,j.castSucc.succ,j.succ.succ} : Finset (Fin (m+3))) := by
    rw [← he]; simp
  have hj : j.castSucc.succ ∈ ({0,i.castSucc.succ,i.succ.succ} : Finset (Fin (m+3))) := by
    rw [he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  apply Fin.ext
  rcases hi with h | h | h <;> rcases hj with h' | h' | h'
  all_goals
    have hv := congrArg Fin.val h
    have hv' := congrArg Fin.val h'
    simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc] at hv hv'
    omega

lemma dual_fan_sum (m : ℕ) (X : Config (m+3) 2) (x : Fin 2 → ℝ) :
    unionForm X (fanTiles m) x = ∑ i : Fin (m+1), simplexForm (X ∘ dualFanLabels m i) x := by
  unfold unionForm fanTiles
  rw [Finset.sum_image (fun i _ j _ h => dual_fan_map_injective m h)]
  apply Finset.sum_congr rfl
  intro i _
  apply forms_tile_ordered X _ (dualFanLabels m i)
  · have h0 : (0:Fin (m+3)) ≠ i.castSucc.succ := by intro h; have := congrArg Fin.val h; simp at this
    have h1 : (0:Fin (m+3)) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    have h2 : i.castSucc.succ ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [h0,h1,h2]
  · intro j
    fin_cases j <;> simp [dualFanLabels]
  · exact dual_fan_labels_strict m i

lemma dual_fan_sum_append {m : ℕ} (X : Config (m+4) 2) (x : Fin 2 → ℝ) :
    unionForm X (fanTiles (m+1)) x = unionForm (X ∘ Fin.castSucc) (fanTiles m) x +
      simplexForm ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] x := by
  rw [dual_fan_sum,dual_fan_sum,Fin.sum_univ_castSucc]
  rfl

def dualPolygonRev (m : ℕ) : Fin (m+3) → Fin (m+3) :=
  Fin.cases 0 (fun i : Fin (m+2) => i.rev.succ)

lemma dual_polygon_rev_involutive (m : ℕ) : Function.Involutive (dualPolygonRev m) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [dualPolygonRev]

lemma dual_polygon_rev_range (m : ℕ) (X : Config (m+3) 2) :
    Set.range (X ∘ dualPolygonRev m)=Set.range X := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨dualPolygonRev m i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨dualPolygonRev m i,?_⟩
    simpa only [Function.comp_apply] using congrArg X (dual_polygon_rev_involutive m i)

lemma dual_fan_reversed_labels (m : ℕ) (X : Config (m+3) 2) (i : Fin (m+1)) :
    (X ∘ dualPolygonRev m) ∘ dualFanLabels m i =
      (X ∘ dualFanLabels m i.rev) ∘ Equiv.swap (1:Fin 3) 2 := by
  ext j t
  fin_cases j <;> simp [dualFanLabels,dualPolygonRev,Function.comp_def,Equiv.swap_apply_def,Fin.ext_iff]
  all_goals apply congrArg (fun z : Fin (m+3) => X z t); apply Fin.ext; simp <;> omega

lemma dual_fan_reversal (m : ℕ) (X : Config (m+3) 2) (x : Fin 2 → ℝ) :
    unionForm (X ∘ dualPolygonRev m) (fanTiles m) x = unionForm X (fanTiles m) x := by
  rw [dual_fan_sum,dual_fan_sum]
  have hsum : (∑ i : Fin (m+1),simplexForm ((X ∘ dualPolygonRev m) ∘ dualFanLabels m i) x) =
      ∑ i : Fin (m+1),simplexForm (X ∘ dualFanLabels m i.rev) x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [dual_fan_reversed_labels,simplexForm_perm]
  rw [hsum]
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (m+1)))
    (fun i => simplexForm (X ∘ dualFanLabels m i) x)

end Laminar
