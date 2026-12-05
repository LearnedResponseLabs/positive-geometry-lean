-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Schedule

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ}
variable {G : PartialGraph n} {v u i r : Fin n}

theorem reaches_split_at_query (hir : σ i = r) (hi : FreeLabel G i)
    (p : Reaches (extendGraph G σ (fun a _ => a = i)) v u) :
    Reaches G v u ∨ Reaches G v i ∧ Reaches G r u := by
  induction p with
  | refl => exact Or.inl .refl
  | tail _ e ih =>
    rcases (step_edge_iff hir hi).mp e with e | ⟨rfl, rfl⟩
    · exact ih.elim (fun p => Or.inl (p.tail e)) (fun p => Or.inr ⟨p.1, p.2.tail e⟩)
    · exact Or.inr ⟨ih.elim id And.left, .refl⟩

theorem merger_uses_both_ends (sc : ScheduleConsistency) : MergerNeedsOpportunity := by
  intro n W s₁ σ t hR hr hf he hm G q
  have live := live_paths (range_marks_distinct hr) t.isLt.le (entered_survives he)
  have hmerger := merger_at_answer t hm
  rw [query_as_edge t] at hmerger
  obtain ⟨hi, hfreeslot⟩ := query_free_ends sc hR hr hf t
  let i := queryRow σ q
  let r := queryRank σ q
  have endpoints (a b : Fin n) (hd : ¬ Reaches G a b)
      (hm' : Reaches (extendGraph G σ (fun u _ => u = i)) a b) :
      openHead G a = some i ∧ openTail G b = some r := by
    have p := (reaches_split_at_query (query_row_image q) hi hm').resolve_left hd
    exact ⟨head_eq_of_reaches hi p.1, tail_eq_of_reaches state_completion hfreeslot p.2⟩
  have to_events (a b : Fin n) (h : openHead G a = some i ∧ openTail G b = some r) :
      (IsDeterministicQuery G a q ∧ IsIncidence G b q (answer σ q)) ∨
      (IsDeterministicQuery G b q ∧ IsIncidence G a q (answer σ q)) := by
    cases hq : q.2 with
    | none =>
      exact Or.inr ⟨Or.inl ⟨hq, by simpa [r, queryRank, hq] using h.2⟩,
        by simpa [IsIncidence, hq, i, queryRow] using h.1⟩
    | some k =>
      exact Or.inl ⟨Or.inr ⟨k, hq, by simpa [i, queryRow, hq] using h.1⟩,
        by simpa [IsIncidence, hq, r, queryRank] using h.2⟩
  rcases hmerger with p | p
  · exact to_events _ _ (endpoints _ _ (fun h => live.1 (Or.inl h)) p)
  · exact (to_events _ _ (endpoints _ _ (fun h => live.1 (Or.inr h)) p)).symm

theorem primary_head_bound (sc : ScheduleConsistency) : LivePrimaryHeadCount := by
  intro n W s₁ σ t hR hr hf he G q hq _hrows
  have hs := (sc W s₁ σ hR hr hf).2.2 t
  change (match q.2 with | none => _ | some _ => _) at hs
  rw [hq] at hs
  have live := live_paths (range_marks_distinct hr) t.isLt.le (entered_survives he)
  have cand : candidates W G q = eligibleRows W.b W.rows G 0 (index q.1) := by
    simp [candidates, hq]
  have used (a : Fin n) (ha : a ∈ {a | ¬ AvoidsHeads W G a} ∩ candidates W G q) :
      (openHead G W.mark₁ = some a ∨ openHead G W.mark₂ = some a) ∧
        a ∈ eligibleRows W.b W.rows G 0 (index q.1) := by
    classical
    obtain ⟨h, hc⟩ := ha
    change ¬ (_ ≠ _ ∧ _ ≠ _) at h
    rw [not_and_or] at h
    exact ⟨by simpa using h, cand ▸ hc⟩
  have cannot_both (a b : Fin n)
      (h₁ : openHead G W.mark₁ = some a) (h₂ : openHead G W.mark₂ = some b)
      (hca : a ∈ eligibleRows W.b W.rows G 0 (index q.1))
      (hcb : b ∈ eligibleRows W.b W.rows G 0 (index q.1)) : False := by
    obtain ⟨hf₁, hr₁⟩ := head_spec h₁
    obtain ⟨hf₂, hr₂⟩ := head_spec h₂
    exact live.2.2 ⟨a, b, hr₁, hf₁, hr₂, hf₂, hca.1.trans hcb.1.symm, fun r hp hfree =>
      let bound := hs.2.2.2.1 r (hp.trans hca.1) hfree
      ⟨bound.trans hca.2.2, bound.trans hcb.2.2⟩⟩
  apply (Set.ncard_le_one_iff).mpr
  intro a b ha hb
  obtain ⟨ha | ha, hca⟩ := used a ha
  · obtain ⟨hb | hb, hcb⟩ := used b hb
    · exact Option.some.inj (ha.symm.trans hb)
    · exact (cannot_both a b ha hb hca hcb).elim
  · obtain ⟨hb | hb, hcb⟩ := used b hb
    · exact (cannot_both b a hb ha hcb hca).elim
    · exact Option.some.inj (ha.symm.trans hb)

end LuceCycles.TwoPaths.MarkedPaths
