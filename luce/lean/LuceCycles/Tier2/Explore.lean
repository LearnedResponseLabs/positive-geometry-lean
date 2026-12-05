-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Exposure

open Equiv Equiv.Perm MeasureTheory Set
open scoped BigOperators

namespace LuceCycles.Tier2

variable {n : ℕ} {G H : PartialGraph n} {rows slots : Finset (Fin n)}
variable {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]

noncomputable def availableSlots (H : PartialGraph n) (slots : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact slots.filter (FreeSlot H)

theorem mem_availableSlots {j : Fin n} : j ∈ availableSlots H slots ↔
    j ∈ slots ∧ FreeSlot H j := by
  classical
  simp [availableSlots]

noncomputable def hitMass (μ : Measure (Perm (Fin n))) (H : PartialGraph n)
    (F : Perm (Fin n) → PartialGraph n) (stop goal : Finset (Fin n)) (r : ℕ) (x : Fin n) : ℝ :=
  chance μ (completions H ∩ {π | hitsWithin (F π) stop goal r x})

theorem hitsWithin_step_of_edge {F : PartialGraph n} {stop goal : Finset (Fin n)}
    {x j : Fin n} {r : ℕ} (he : F.edge x = some j) :
    hitsWithin F stop goal (r + 1) x ↔ j ∈ goal ∨ j ∉ stop ∧ hitsWithin F stop goal r j := by
  simp [hitsWithin, he]

omit [IsProbabilityMeasure μ] in
theorem known_step {stop goal : Finset (Fin n)} {x j : Fin n} {r : ℕ}
    (hS : SupportedBy μ (blockSupport G rows slots))
    (he : ∀ π ∈ blockSupport G rows slots ∩ completions H,
      (finishBlock G rows slots π).edge x = some j)
    (hgoal : goal ⊆ stop) (hj : j ∉ stop) :
    hitMass μ H (finishBlock G rows slots) stop goal (r + 1) x =
      hitMass μ H (finishBlock G rows slots) stop goal r j := by
  apply chance_eq_on_support hS
  intro π hπ
  by_cases hH : π ∈ completions H
  · have hstep := hitsWithin_step_of_edge (stop := stop) (goal := goal) (r := r) (he π ⟨hπ, hH⟩)
    have hnot : j ∉ goal := fun h => hj (hgoal h)
    simp [hH, hstep, hj, hnot]
  · simp [hH]

theorem query_step {stop goal : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (hS : SupportedBy μ (blockSupport G rows slots))
    (hx : x ∈ rows) (hxH : FreeLabel H x)
    (hgoal : goal ⊆ stop) :
    hitMass μ H (finishBlock G rows slots) stop goal (r + 1) x =
      (∑ j ∈ goal, chance μ (completions H ∩ {π | π x = j})) +
      ∑ j ∈ (availableSlots H slots) \ stop,
        hitMass μ (addEdge H x j) (finishBlock G rows slots) stop goal r j := by
  classical
  let F := finishBlock G rows slots
  let U := (availableSlots H slots) \ stop
  let piece (j : Fin n) : Set (Perm (Fin n)) :=
    (if j ∈ goal then completions H
      else completions H ∩ {π | hitsWithin (F π) stop goal r j}) ∩ {π | π x = j}
  have hdisj : Disjoint goal U := by
    exact Finset.disjoint_left.2 fun j hj hu => (Finset.mem_sdiff.1 hu).2 (hgoal hj)
  calc
    _ = ∑ j ∈ goal ∪ U, chance μ (piece j) := by
      apply chance_partition hS (goal ∪ U) piece (fiber_disjoint (fun π : Perm (Fin n) => π x) _ _)
      intro π hπ
      change π ∈ completions H ∩ {π | hitsWithin (F π) stop goal (r + 1) x}
        ↔ ∃ j ∈ goal ∪ U, π ∈ piece j
      rw [Set.mem_inter_iff, Set.mem_setOf_eq, hitsWithin_step_of_edge (block_edge hπ hx)]
      constructor
      · rintro ⟨hH, hhit | ⟨hout, hcont⟩⟩
        · exact ⟨π x, Finset.mem_union_left _ hhit, by simp [piece, hhit, hH]⟩
        · have hU : π x ∈ U :=
            Finset.mem_sdiff.2 ⟨mem_availableSlots.2 ⟨block_image hπ hx, image_freeSlot hH hxH⟩, hout⟩
          exact ⟨π x, Finset.mem_union_right _ hU,
            by simp [piece, show π x ∉ goal from fun h => hout (hgoal h), hH]; exact hcont⟩
      · rintro ⟨j, hj, hp⟩
        have he : π x = j := hp.2
        subst j
        by_cases hg : π x ∈ goal
        · exact ⟨by simpa [piece, hg] using hp, Or.inl hg⟩
        · have hu := (Finset.mem_union.1 hj).resolve_left hg
          have hc : π ∈ completions H ∩ {π' | hitsWithin (F π') stop goal r (π x)} := by
            simpa [piece, hg] using hp
          exact ⟨hc.1, Or.inr ⟨(Finset.mem_sdiff.1 hu).2, hc.2⟩⟩
    _ = _ := by
      rw [Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [piece, hj]
      · apply Finset.sum_congr rfl
        intro j hj
        have hg : j ∉ goal := fun h => Finset.disjoint_left.1 hdisj h hj
        rw [hitMass, completions_addEdge hxH]
        simp only [piece, if_neg hg]
        congr 1
        ext π
        simp only [Set.mem_inter_iff]
        tauto

/-- Compare the probability of the first stop being at one distinguished slot with the probability
of the first stop being in the competing set. Already known edges consume no switch estimate. -/
theorem hitMass_le_competitors {K : ℝ} (hK : 0 ≤ K)
    (hrows : ∀ i ∈ rows, FreeLabel G i) (hslots : ∀ j ∈ slots, FreeSlot G j)
    (hS : SupportedBy μ (blockSupport G rows slots)) (hSw : SwitchBound μ G rows slots K)
    (a : Fin n) (B : Finset (Fin n)) (hB : B.Nonempty)
    (hstopSlots : insert a B ⊆ slots) (r : ℕ) (x : Fin n)
    (hH : InsideBlock H rows slots) (hstopFree : ∀ j ∈ insert a B, FreeSlot H j) :
    hitMass μ H (finishBlock G rows slots) (insert a B) {a} r x ≤
      (K / B.card) * hitMass μ H (finishBlock G rows slots) (insert a B) B r x := by
  classical
  let T := insert a B
  let F := finishBlock G rows slots
  let c : ℝ := K / B.card
  have hc : 0 ≤ c := div_nonneg hK (Nat.cast_nonneg _)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hBT : B ⊆ T := Finset.subset_insert _ _
  have hAT : ({a} : Finset (Fin n)) ⊆ T := Finset.singleton_subset_iff.2 haT
  change hitMass μ H F T {a} r x ≤ c * hitMass μ H F T B r x
  induction r generalizing H x with
  | zero => simp [hitMass, hitsWithin, chance]
  | succ r ih =>
    cases hGx : G.edge x with
    | some j =>
      have hj : j ∉ T := fun ht => hslots j (hstopSlots ht) x hGx
      have hknown (π : Perm (Fin n)) (_ : π ∈ blockSupport G rows slots ∩ completions H) :
          (F π).edge x = some j := extendGraph_edge.2 (Or.inl hGx)
      rw [known_step hS hknown hAT hj, known_step hS hknown hBT hj]
      exact ih j hH hstopFree
    | none =>
      cases hHx : H.edge x with
      | some j =>
        have hj : j ∉ T := fun ht => hstopFree j ht x hHx
        have hx := (hH x j hHx).1
        have hknown (π : Perm (Fin n)) (hπ : π ∈ blockSupport G rows slots ∩ completions H) :
            (F π).edge x = some j := by
          rw [← hπ.2 x j hHx]
          exact block_edge hπ.1 hx
        rw [known_step hS hknown hAT hj, known_step hS hknown hBT hj]
        exact ih j hH hstopFree
      | none =>
        by_cases hx : x ∈ rows
        · rw [query_step hS hx hHx hAT, query_step hS hx hHx hBT,
            Finset.sum_singleton, mul_add]
          apply add_le_add
          · have hcard : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
            let p (j : Fin n) := chance μ (completions H ∩ {π | π x = j})
            have hsum : ∑ j ∈ B, p a ≤ ∑ j ∈ B, K * p j := by
              apply Finset.sum_le_sum
              intro j hj
              exact switch_slots_mass hSw hH hx (hrows x hx) hHx (hstopSlots haT)
                (hslots _ (hstopSlots haT)) (hstopFree _ haT) (hstopSlots (hBT hj))
                (hslots _ (hstopSlots (hBT hj))) (hstopFree _ (hBT hj))
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
            change p a ≤ (K / B.card) * ∑ j ∈ B, p j
            rw [div_mul_eq_mul_div]
            exact (le_div_iff₀ hcard).2 (by rwa [mul_comm])
          · rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j hj
            have hjT := (Finset.mem_sdiff.1 hj).2
            have hjS := (mem_availableSlots.1 (Finset.mem_sdiff.1 hj).1).1
            exact ih j (addEdge_insideBlock hH hx hjS) (fun v hv =>
              addEdge_freeSlot (hstopFree v hv) (fun h => hjT (h.symm ▸ hv)))
        · have hz : hitMass μ H F T {a} (r + 1) x = 0 := by
            rw [show (0 : ℝ) = chance μ ∅ by simp [chance]]
            apply chance_eq_on_support hS
            intro π _
            have he : (F π).edge x = none := block_edge_eq_none hGx hx
            simp [hitsWithin, he]
          rw [hz]
          exact mul_nonneg hc measureReal_nonneg

def firstHitEvent {n : ℕ} (F : Perm (Fin n) → PartialGraph n)
    (stop goal : Finset (Fin n)) (x : Fin n) : Set (Perm (Fin n)) :=
  {π | ∃ r, hitsWithin (F π) stop goal r x}

theorem firstHit_le_competitors {K : ℝ} (hK : 0 ≤ K)
    (hrows : ∀ i ∈ rows, FreeLabel G i) (hslots : ∀ j ∈ slots, FreeSlot G j)
    (hS : SupportedBy μ (blockSupport G rows slots)) (hSw : SwitchBound μ G rows slots K)
    (a : Fin n) (B : Finset (Fin n)) (hB : B.Nonempty)
    (hstop : insert a B ⊆ slots) (x : Fin n) :
    chance μ (firstHitEvent (finishBlock G rows slots) (insert a B) {a} x) ≤
      (K / B.card) * chance μ (firstHitEvent (finishBlock G rows slots) (insert a B) B x) := by
  classical
  let F := finishBlock G rows slots
  obtain ⟨r, hr⟩ := exists_uniform_hit_bound F (insert a B) {a} x
  have he : firstHitEvent F (insert a B) {a} x =
      completions (emptyGraph n) ∩ {π | hitsWithin (F π) (insert a B) {a} r x} := by
    ext π
    simp [firstHitEvent, hr π]
  rw [he]
  apply (hitMass_le_competitors hK hrows hslots hS hSw a B hB hstop r x
    (H := emptyGraph n) (by simp [InsideBlock, emptyGraph]) (by simp [FreeSlot, emptyGraph])).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hK (Nat.cast_nonneg _))
  exact measureReal_mono fun π h => ⟨r, h.2⟩

end LuceCycles.Tier2
