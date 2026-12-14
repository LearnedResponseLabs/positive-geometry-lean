/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistRestriction

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

/-- All tiles incident to a fixed edge can be placed first in an abstract
stacking. Later incident tiles are moved to the prefix by `cap_early`. -/
lemma coexist_incident_prefix {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {a b : Fin n} (hex : ∃ T ∈ K, a ∈ T ∧ b ∈ T) :
    ∃ A, TetStack A (K.filter fun T => a ∈ T ∧ b ∈ T) ∧
      RealizeGrowth A (K.filter fun T => a ∈ T ∧ b ∈ T) S K := by
  induction h with
  | @tile T hT =>
    obtain ⟨U, hU, ha, hb⟩ := hex
    have hUT := Finset.mem_singleton.mp hU
    subst U
    have he : ({T} : Finset (Finset (Fin n))).filter (fun U => a ∈ U ∧ b ∈ U) = {T} := by
      simp [ha, hb]
    rw [he]
    exact ⟨T, TetStack.tile hT, RealizeGrowth.refl _ _⟩
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
    have hu' : ∃! T, T ∈ K ∧ F ⊆ T := ⟨U, ⟨hUK, hFU⟩, huniq⟩
    have hpF : p ∉ F := fun hh => hp (h.tile_subset U hUK (hFU hh))
    by_cases hnew : a ∈ insert p F ∧ b ∈ insert p F
    · have he : ((insert (insert p F) K).filter fun T => a ∈ T ∧ b ∈ T) =
          insert (insert p F) (K.filter fun T => a ∈ T ∧ b ∈ T) := by
        simp only [Finset.filter_insert, if_pos hnew]
      rw [he]
      by_cases hend : a = p ∨ b = p
      · have hempty : (K.filter fun T => a ∈ T ∧ b ∈ T) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro T hT hpair
          rcases hend with rfl | rfl
          · exact hp (h.tile_subset T hT hpair.1)
          · exact hp (h.tile_subset T hT hpair.2)
        simp only [hempty, Finset.insert_empty]
        exact ⟨insert p F, TetStack.tile (by simp [hpF, hF]),
          realize_growth_root (TetStack.stack h hp hF hu') (Finset.mem_insert_self _ _)⟩
      · have haF := (Finset.mem_insert.mp hnew.1).resolve_left (fun hh => hend (Or.inl hh))
        have hbF := (Finset.mem_insert.mp hnew.2).resolve_left (fun hh => hend (Or.inr hh))
        obtain ⟨A, hA, g⟩ := ih ⟨U, hUK, hFU haF, hFU hbF⟩
        have hUB : U ∈ K.filter fun T => a ∈ T ∧ b ∈ T :=
          Finset.mem_filter.mpr ⟨hUK, hFU haF, hFU hbF⟩
        have huB : ∃! T, T ∈ K.filter (fun T => a ∈ T ∧ b ∈ T) ∧ F ⊆ T := by
          refine ⟨U, ⟨hUB, hFU⟩, ?_⟩
          intro T hT
          exact huniq T ⟨(Finset.mem_filter.mp hT.1).1, hT.2⟩
        refine ⟨insert p A, TetStack.stack hA (fun hh => hp (g.labels hh)) hF huB, ?_⟩
        exact g.cap_early hA hp hF ⟨U, hUB, hFU⟩ hu'
    · have he : ((insert (insert p F) K).filter fun T => a ∈ T ∧ b ∈ T) =
          K.filter fun T => a ∈ T ∧ b ∈ T := by simp only [Finset.filter_insert, if_neg hnew]
      rw [he]
      have hexOld : ∃ T ∈ K, a ∈ T ∧ b ∈ T := by
        obtain ⟨T, hT, ha, hb⟩ := hex
        rcases Finset.mem_insert.mp hT with rfl | hT
        · exact (hnew ⟨ha, hb⟩).elim
        · exact ⟨T, hT, ha, hb⟩
      obtain ⟨A, hA, g⟩ := ih hexOld
      exact ⟨A, hA, RealizeGrowth.stack g hp hF hu'⟩

end Laminar
