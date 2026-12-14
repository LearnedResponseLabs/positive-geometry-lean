/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RankCertificate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace OG.L4

set_option maxHeartbeats 3000000 in
lemma first_cover (j h t x : ℕ) (hh : 1 ≤ h) (ht : t < h) (hj : h < j) :
    (2*h-t ≤ x ∧ x < 2*j →
      stageMem j h (t+1) x ∨
        (2*h-t ≤ partialPartner h t x ∧ partialPartner h t x < 2*j ∧
          stageMem j h (t+1) (partialPartner h t x))) ∧
    (¬ (2*h-t ≤ x ∧ x < 2*j) →
      ¬ stageMem j h (t+1) x ∨
        (¬ (2*h-t ≤ partialPartner h t x ∧ partialPartner h t x < 2*j) ∧
          ¬ stageMem j h (t+1) (partialPartner h t x))) := by
  simp only [stageMem, if_pos hj, partialPartner]
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
lemma second_cover (j h t x : ℕ) (hh : 1 ≤ h) (ht : t < h-j) (hj : j < h) :
    (j ≤ x ∧ x < 2*h-t →
      stageMem j h (t+1) x ∨
        (j ≤ partialPartner h t x ∧ partialPartner h t x < 2*h-t ∧
          stageMem j h (t+1) (partialPartner h t x))) ∧
    (¬ (j ≤ x ∧ x < 2*h-t) →
      ¬ stageMem j h (t+1) x ∨
        (¬ (j ≤ partialPartner h t x ∧ partialPartner h t x < 2*h-t) ∧
          ¬ stageMem j h (t+1) (partialPartner h t x))) := by
  have hnj : ¬ h < j := by omega
  have hne : h ≠ j := by omega
  have htt : t+1 ≤ h-j := by omega
  simp only [stageMem, if_neg hnj, if_neg hne, if_pos htt, partialPartner]
  split_ifs <;> omega

lemma partial_at_q (h t : ℕ) (hh : 1 ≤ h) (ht : t < h) : partialPartner h t (2*h-t) = 2*h+1 := by
  unfold partialPartner; split_ifs <;> omega

lemma partial_at_a (h t : ℕ) (hh : 1 ≤ h) (ht : t < h) : partialPartner h t (h-1-t) = 2*h-1-t := by
  unfold partialPartner; split_ifs <;> omega

-- The two linear intervals from an earlier draft of the papers, and their complements.
lemma stage_nonbasis {N : ℕ} (j : Fin N) (h t : ℕ) (hh : 1 ≤ h) (hhN : h < N) (ht : t < h)
    (p : Matching N) (hp : ∀ x, (p.partner x).val = partialPartner h t x.val)
    (W : Finset (Fin (2*N))) (comp : Bool)
    (hw : ∀ x, x ∈ W ↔ if comp then ¬ stageMem j.val h (t+1) x.val else stageMem j.val h (t+1) x.val)
    (hs : h < j.val ∨ (j.val < h ∧ t < h-j.val)) : ¬ IsBasis p W := by
  rcases hs with hj | ⟨hj,htt⟩
  · let a := 2*h-t
    let b := 2*j.val
    have hab : a ≤ b := by dsimp [a,b]; omega
    have hb : b < 2*N := by dsimp [b]; omega
    cases comp with
    | false =>
      refine not_basis_certificate p W ⟨a,by omega⟩ ⟨b-a,by omega⟩ ?_ ⟨2*h-t,by omega⟩ ?_ ?_
      · intro x hx
        rw [mem_linear_interval a b (by omega) hab (by omega)] at hx
        rw [hw, hw, mem_linear_interval a b (by omega) hab (by omega), hp]
        simpa only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, and_assoc] using (first_cover j.val h t x.val hh ht hj).1 hx
      · simp only [Finset.mem_inter, hw, Bool.false_eq_true, ↓reduceIte]
        rw [mem_linear_interval a b (by omega) hab (by omega)]
        dsimp [a,b]
        unfold stageMem
        split_ifs <;> omega
      · simp only [Finset.mem_inter, hw, Bool.false_eq_true, ↓reduceIte]
        rw [mem_linear_interval a b (by omega) hab (by omega), hp]
        dsimp [a,b]
        simp only [Fin.val_mk, partial_at_q h t hh ht, partial_at_a h t hh ht]
        unfold stageMem
        split_ifs <;> omega
    | true =>
      refine not_basis_certificate p W ⟨b,hb⟩ ⟨2*N-(b-a),by omega⟩ ?_ ⟨h-1-t,by omega⟩ ?_ ?_
      · intro x hx
        rw [mem_compl_interval a b hab hb] at hx
        rw [hw, hw, mem_compl_interval a b hab hb, hp]
        simpa only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, and_assoc] using (first_cover j.val h t x.val hh ht hj).2 hx
      · simp only [Finset.mem_inter, hw, Bool.true_eq, ↓reduceIte]
        rw [mem_compl_interval a b hab hb]
        dsimp [a,b]
        unfold stageMem
        split_ifs <;> omega
      · simp only [Finset.mem_inter, hw, Bool.true_eq, ↓reduceIte]
        rw [mem_compl_interval a b hab hb, hp]
        dsimp [a,b]
        simp only [Fin.val_mk, partial_at_q h t hh ht, partial_at_a h t hh ht]
        unfold stageMem
        split_ifs <;> omega
  · let a := j.val
    let b := 2*h-t
    have hab : a ≤ b := by dsimp [a,b]; omega
    have hb : b < 2*N := by dsimp [b]; omega
    cases comp with
    | false =>
      refine not_basis_certificate p W ⟨a,by omega⟩ ⟨b-a,by omega⟩ ?_ ⟨h-1-t,by omega⟩ ?_ ?_
      · intro x hx
        rw [mem_linear_interval a b (by omega) hab (by omega)] at hx
        rw [hw, hw, mem_linear_interval a b (by omega) hab (by omega), hp]
        simpa only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, and_assoc] using (second_cover j.val h t x.val hh htt hj).1 hx
      · simp only [Finset.mem_inter, hw, Bool.false_eq_true, ↓reduceIte]
        rw [mem_linear_interval a b (by omega) hab (by omega)]
        dsimp [a,b]
        unfold stageMem
        split_ifs <;> omega
      · simp only [Finset.mem_inter, hw, Bool.false_eq_true, ↓reduceIte]
        rw [mem_linear_interval a b (by omega) hab (by omega), hp]
        dsimp [a,b]
        simp only [Fin.val_mk, partial_at_q h t hh ht, partial_at_a h t hh ht]
        unfold stageMem
        split_ifs <;> omega
    | true =>
      refine not_basis_certificate p W ⟨b,hb⟩ ⟨2*N-(b-a),by omega⟩ ?_ ⟨2*h-t,by omega⟩ ?_ ?_
      · intro x hx
        rw [mem_compl_interval a b hab hb] at hx
        rw [hw, hw, mem_compl_interval a b hab hb, hp]
        simpa only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, and_assoc] using (second_cover j.val h t x.val hh htt hj).2 hx
      · simp only [Finset.mem_inter, hw, Bool.true_eq, ↓reduceIte]
        rw [mem_compl_interval a b hab hb]
        dsimp [a,b]
        unfold stageMem
        split_ifs <;> omega
      · simp only [Finset.mem_inter, hw, Bool.true_eq, ↓reduceIte]
        rw [mem_compl_interval a b hab hb, hp]
        dsimp [a,b]
        simp only [Fin.val_mk, partial_at_q h t hh ht, partial_at_a h t hh ht]
        unfold stageMem
        split_ifs <;> omega

end OG.L4
