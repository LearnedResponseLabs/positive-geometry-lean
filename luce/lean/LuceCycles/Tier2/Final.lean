-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section04
import LuceCycles.Tier2.MatchingEvents
import LuceCycles.Tier2.Variation

open Equiv Equiv.Perm Relation MeasureTheory Set

namespace LuceCycles.Tier2

theorem final_sameCycle_bound {n : ℕ} (G : PartialGraph n) (μ : Measure (Perm (Fin n)))
    [IsProbabilityMeasure μ] (hS : SupportedBy μ (completions G))
    {K : ℝ} (hK : 1 ≤ K) (hSw : SwitchBound μ G (freeRows G) (freeSlots G) K)
    {s t : Fin n} (hs : ¬ ClosedComponent G s) (ht : ¬ ClosedComponent G t) :
    1 / (1 + K) ≤ chance μ {π | π.SameCycle s t} := by
  classical
  obtain ⟨π₀, hπ₀⟩ := support_nonempty hS
  obtain ⟨a, has, ha⟩ := exists_tail hπ₀ hs
  obtain ⟨b, hbt, hb⟩ := exists_tail hπ₀ ht
  let F := finishBlock G (freeRows G) (freeSlots G)
  let T : Finset (Fin n) := insert a {b}
  let A := firstHitEvent F T {a} a
  let B := firstHitEvent F T {b} a
  have hcomp : chance μ A ≤ K * chance μ B := by
    have hset : T ⊆ freeSlots G := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact mem_freeSlots.2 ha
      · rw [Finset.mem_singleton.1 hj]
        exact mem_freeSlots.2 hb
    have hSb : SupportedBy μ (blockSupport G (freeRows G) (freeSlots G)) := by
      rwa [blockSupport_all_free]
    have h := firstHit_le_competitors (zero_le_one.trans hK) (fun _ => mem_freeRows.1)
      (fun _ => mem_freeSlots.1) hSb hSw a {b} (Finset.singleton_nonempty b) hset a
    simpa [A, B, F, T] using h
  have hcover : 1 ≤ chance μ A + chance μ B := by
    have h := chance_le_on_support hS (E := univ) (F := A ∪ B) ?_
    · exact (by simpa [chance] using h : 1 ≤ chance μ (A ∪ B)).trans (measureReal_union_le _ _)
    · intro π hπ
      obtain ⟨j, hj, hja⟩ := fullBlock_closed hπ.2 a
      obtain ⟨r, hr⟩ := hits_either_of_edge_reaches (stop := T) hj hja (Finset.mem_insert_self _ _)
      have hT : T = ({a} : Finset (Fin n)) ∪ {b} := by simp [T]
      have hr' : hitsWithin (F π) T (({a} : Finset (Fin n)) ∪ {b}) r a := by
        rw [← hT]; exact hr
      exact (hitsWithin_union (stop := T)).1 hr' |>.imp (fun h => ⟨r, h⟩) (fun h => ⟨r, h⟩)
  have hBg : chance μ B ≤ chance μ {π | π.SameCycle s t} := by
    apply chance_le_on_support hS
    rintro π ⟨⟨r, hr⟩, hπ⟩
    obtain ⟨z, hz, haz⟩ := hitsWithin_reaches hr
    rw [Finset.mem_singleton.1 hz] at haz
    exact (reaches_sameCycle hπ has).symm.trans
      ((reaches_sameCycle (extendGraph_completion hπ _) haz).trans (reaches_sameCycle hπ hbt))
  calc
    1 / (1 + K) ≤ chance μ B := (div_le_iff₀ (by linarith)).2 (by linarith)
    _ ≤ _ := hBg

theorem final_matching : LuceCycles.Statements.lem_final := by
  classical
  intro n k G μ hμ hS _ _
  letI := hμ
  refine ⟨fun ε hε => finiteTV_uniform_of_ratio hS hε, ?_⟩
  intro K hK hSw s t hs ht _
  exact final_sameCycle_bound G μ hS hK (by simpa [freeRows, freeSlots] using hSw) hs ht

end LuceCycles.Tier2
