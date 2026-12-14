/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def cutEdges {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) (U : Finset (Fin G.vertexCount)) :
    Finset (Fin G.edgeCount) := F.filter fun e => ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U)

lemma sum_mod_two {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a)%2 = (∑ a ∈ s, f a%2)%2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,Nat.add_mod,ih,Nat.mod_mod]

lemma cut_card_sum {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) (U : Finset (Fin G.vertexCount)) :
    (cutEdges G F U).card = ∑ e ∈ F,
      ((if (G.ends e).1 ∈ U then 1 else 0)+(if (G.ends e).2 ∈ U then 1 else 0))%2 := by
  unfold cutEdges
  rw [Finset.card_eq_sum_ones]; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ha : (G.ends e).1 ∈ U <;> by_cases hb : (G.ends e).2 ∈ U <;> simp [ha,hb]

lemma odd_card_sum {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) (U : Finset (Fin G.vertexCount)) :
    (oddVertices G F ∩ U).card = ∑ v ∈ U,
      (∑ e ∈ F, ((if (G.ends e).1 = v then 1 else 0)+(if (G.ends e).2 = v then 1 else 0)))%2 := by
  have he : oddVertices G F ∩ U = U.filter fun v =>
      (∑ e ∈ F, ((if (G.ends e).1 = v then 1 else 0)+(if (G.ends e).2 = v then 1 else 0)))%2=1 := by
    ext v; simp [oddVertices,and_comm]
  rw [he,Finset.card_eq_sum_ones]; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs <;> omega

lemma degree_sum_cut {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) (U : Finset (Fin G.vertexCount)) :
    (∑ v ∈ U, ∑ e ∈ F, ((if (G.ends e).1 = v then 1 else 0)+(if (G.ends e).2 = v then 1 else 0))) =
      ∑ e ∈ F, ((if (G.ends e).1 ∈ U then 1 else 0)+(if (G.ends e).2 ∈ U then 1 else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_add_distrib]
  simp [eq_comm]

lemma cut_parity {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) (U : Finset (Fin G.vertexCount)) :
    (cutEdges G F U).card%2 = (oddVertices G F ∩ U).card%2 := by
  rw [cut_card_sum,odd_card_sum,← sum_mod_two,← sum_mod_two,degree_sum_cut]

lemma odd_pair_cut_nonempty {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount))
    (a b : Fin G.vertexCount) (hab : a ≠ b) (hodd : oddVertices G F = {a,b})
    (U : Finset (Fin G.vertexCount)) (ha : a ∈ U) (hb : b ∉ U) : 1 ≤ (cutEdges G F U).card := by
  have hp := cut_parity G F U
  have he : ({a,b} : Finset (Fin G.vertexCount)) ∩ U = {a} := by
    ext v; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]; grind
  rw [hodd,he,Finset.card_singleton] at hp
  omega

end OG.L4
