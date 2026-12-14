/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.Positions
import OG.Layer4.Exchange
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

def sigmaPartner (h i : ℕ) : ℕ :=
  if i < h then i+h else if i < 2*h then i-h else if i % 2 = 0 then i+1 else i-1

def partialPartner (h t i : ℕ) : ℕ :=
  if i < h-t then i+h
  else if i < h then i+h+1
  else if i < 2*h-t then i-h
  else if i = 2*h-t then 2*h+1
  else if i ≤ 2*h then i-h-1
  else if i = 2*h+1 then 2*h-t
  else if i % 2 = 0 then i+1 else i-1

def natSwap (a b x : ℕ) : ℕ := if x = a then b else if x = b then a else x

lemma partial_start (h i : ℕ) : partialPartner h 0 i = sigmaPartner h i := by
  simp only [partialPartner, sigmaPartner, Nat.sub_zero]
  split_ifs <;> omega

lemma partial_end (h i : ℕ) (hh : 1 ≤ h) : partialPartner h h i = sigmaPartner (h+1) i := by
  simp only [partialPartner, sigmaPartner, Nat.sub_self]
  split_ifs <;> omega

lemma natSwap_left (a b : ℕ) : natSwap a b a = b := by
  unfold natSwap; exact if_pos rfl

lemma natSwap_right (a b : ℕ) (hab : a ≠ b) : natSwap a b b = a := by
  unfold natSwap; rw [if_neg hab.symm, if_pos rfl]

lemma natSwap_other (a b x : ℕ) (ha : x ≠ a) (hb : x ≠ b) : natSwap a b x = x := by
  unfold natSwap; rw [if_neg ha, if_neg hb]

set_option maxHeartbeats 1000000 in
lemma partial_step (h t i : ℕ) (hh : 1 ≤ h) (ht : t < h) :
    natSwap (2*h-1-t) (2*h-t) (partialPartner h t (natSwap (2*h-1-t) (2*h-t) i)) =
      partialPartner h (t+1) i := by
  have hgq : 2*h-1-t ≠ 2*h-t := by omega
  have hga : 2*h-1-t ≠ h-1-t := by omega
  have hgb : 2*h-1-t ≠ 2*h+1 := by omega
  have hqa : 2*h-t ≠ h-1-t := by omega
  have hqb : 2*h-t ≠ 2*h+1 := by omega
  have hpg : partialPartner h t (2*h-1-t) = h-1-t := by
    unfold partialPartner; split_ifs <;> omega
  have hpq : partialPartner h t (2*h-t) = 2*h+1 := by
    unfold partialPartner; split_ifs <;> omega
  have hpa : partialPartner h t (h-1-t) = 2*h-1-t := by
    unfold partialPartner; split_ifs <;> omega
  have hpb : partialPartner h t (2*h+1) = 2*h-t := by
    unfold partialPartner; split_ifs <;> omega
  by_cases hi : i = 2*h-1-t
  · subst i
    calc
      _ = natSwap (2*h-1-t) (2*h-t) (partialPartner h t (2*h-t)) :=
        congrArg (fun x => natSwap (2*h-1-t) (2*h-t) (partialPartner h t x)) (natSwap_left _ _)
      _ = natSwap (2*h-1-t) (2*h-t) (2*h+1) := congrArg _ hpq
      _ = 2*h+1 := natSwap_other _ _ _ hgb.symm hqb.symm
      _ = _ := by unfold partialPartner; split_ifs <;> omega
  by_cases hiq : i = 2*h-t
  · subst i
    calc
      _ = natSwap (2*h-1-t) (2*h-t) (partialPartner h t (2*h-1-t)) :=
        congrArg (fun x => natSwap (2*h-1-t) (2*h-t) (partialPartner h t x)) (natSwap_right _ _ hgq)
      _ = natSwap (2*h-1-t) (2*h-t) (h-1-t) := congrArg _ hpg
      _ = h-1-t := natSwap_other _ _ _ hga.symm hqa.symm
      _ = _ := by unfold partialPartner; split_ifs <;> omega
  by_cases hia : i = h-1-t
  · subst i
    calc
      _ = natSwap (2*h-1-t) (2*h-t) (partialPartner h t (h-1-t)) :=
        congrArg (fun x => natSwap (2*h-1-t) (2*h-t) (partialPartner h t x)) (natSwap_other _ _ _ hga.symm hqa.symm)
      _ = natSwap (2*h-1-t) (2*h-t) (2*h-1-t) := congrArg _ hpa
      _ = 2*h-t := natSwap_left _ _
      _ = _ := by unfold partialPartner; split_ifs <;> omega
  by_cases hib : i = 2*h+1
  · subst i
    calc
      _ = natSwap (2*h-1-t) (2*h-t) (partialPartner h t (2*h+1)) :=
        congrArg (fun x => natSwap (2*h-1-t) (2*h-t) (partialPartner h t x)) (natSwap_other _ _ _ hgb.symm hqb.symm)
      _ = natSwap (2*h-1-t) (2*h-t) (2*h-t) := congrArg _ hpb
      _ = 2*h-1-t := natSwap_right _ _ hgq
      _ = _ := by unfold partialPartner; split_ifs <;> omega
  have hpne : partialPartner h t i ≠ 2*h-1-t ∧ partialPartner h t i ≠ 2*h-t := by
    unfold partialPartner; split_ifs <;> omega
  calc
    _ = natSwap (2*h-1-t) (2*h-t) (partialPartner h t i) :=
      congrArg (fun x => natSwap (2*h-1-t) (2*h-t) (partialPartner h t x)) (natSwap_other _ _ _ hi hiq)
    _ = partialPartner h t i := natSwap_other _ _ _ hpne.1 hpne.2
    _ = _ := by unfold partialPartner; split_ifs <;> omega

lemma swap_val {N : ℕ} (g x : Fin (2*N)) :
    (Equiv.swap g (succ g) x).val = natSwap g.val (succ g).val x.val := by
  simp only [Equiv.swap_apply_def, natSwap, ← Fin.val_inj]
  split_ifs <;> rfl

lemma partial_exchange {N : ℕ} (p : Matching N) (h t : ℕ) (hh : 1 ≤ h) (ht : t < h)
    (hg : Fin (2*N)) (hgv : hg.val = 2*h-1-t) (hhN : h < N)
    (hp : ∀ i, (p.partner i).val = partialPartner h t i.val) :
    ∀ i, ((exchange p hg).partner i).val = partialPartner h (t+1) i.val := by
  intro i
  have hqv : (succ hg).val = 2*h-t := by
    simp only [succ, hgv]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  change (Equiv.swap hg (succ hg) (p.partner (Equiv.swap hg (succ hg) i))).val = _
  rw [swap_val, hp, swap_val, hgv, hqv]
  exact partial_step h t i.val hh ht

end OG.L4
