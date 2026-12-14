/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.CutParity
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def potentialJump (x y : ℤ) : ℕ := (max x y-min x y).toNat

def crossedLevels (x y : ℤ) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun h => ¬ (x ≤ (h : ℤ) ↔ y ≤ (h : ℤ))

lemma crossedLevels_bound (x y : ℤ) (d : ℕ) : (crossedLevels x y d).card ≤ potentialJump x y := by
  let lo := min x y
  let hi := max x y
  have bounds (h : ℕ) (hh : h ∈ crossedLevels x y d) : lo ≤ (h : ℤ) ∧ (h : ℤ) < hi := by
    have ht := (Finset.mem_filter.mp hh).2
    dsimp [lo,hi]
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy,max_eq_right hxy]; omega
    · rw [min_eq_right (by omega),max_eq_left (by omega)]; omega
  calc
    _ ≤ (Finset.range (potentialJump x y)).card := by
      apply Finset.card_le_card_of_injOn (fun h : ℕ => ((h : ℤ)-lo).toNat)
      · intro h hh
        have hb := bounds h hh
        change ((h : ℤ)-lo).toNat ∈ Finset.range (potentialJump x y)
        rw [Finset.mem_range]
        change ((h : ℤ)-lo).toNat < (hi-lo).toNat
        omega
      · intro h hh k hk he
        have hb := bounds h hh
        have kb := bounds k hk
        change ((h : ℤ)-lo).toNat = ((k : ℤ)-lo).toNat at he
        omega
    _ = _ := Finset.card_range _

lemma cut_level_sum {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount))
    (P : Fin G.vertexCount → ℤ) (d : ℕ) :
    (∑ h ∈ Finset.range d, (cutEdges G F (Finset.univ.filter fun v => P v ≤ (h : ℤ))).card) =
      ∑ e ∈ F, (crossedLevels (P (G.ends e).1) (P (G.ends e).2) d).card := by
  simp only [cutEdges,crossedLevels,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro h hh
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

lemma potential_cut_bound {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount))
    (a b : Fin G.vertexCount) (hab : a ≠ b) (hodd : oddVertices G F = {a,b})
    (P : Fin G.vertexCount → ℤ) (d : ℕ) (ha : P a = 0) (hb : P b = d) :
    d ≤ ∑ e ∈ F, potentialJump (P (G.ends e).1) (P (G.ends e).2) := by
  calc
    d = ∑ h ∈ Finset.range d, 1 := by simp
    _ ≤ ∑ h ∈ Finset.range d, (cutEdges G F (Finset.univ.filter fun v => P v ≤ (h : ℤ))).card := by
      apply Finset.sum_le_sum
      intro h hh
      apply odd_pair_cut_nonempty G F a b hab hodd
      · simp only [Finset.mem_filter,Finset.mem_univ,true_and,ha]; omega
      · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hb]
        have := Finset.mem_range.mp hh
        omega
    _ = ∑ e ∈ F, (crossedLevels (P (G.ends e).1) (P (G.ends e).2) d).card := cut_level_sum G F P d
    _ ≤ _ := Finset.sum_le_sum fun e he => crossedLevels_bound _ _ d

end OG.L4
