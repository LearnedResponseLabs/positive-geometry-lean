/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CyclicCrossing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace OG.L1

def meetBit (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : ℕ := if P a ∨ P b then 1 else 0

theorem meetBit_gain (P : ℕ → Prop) [DecidablePred P] (u v r s : ℕ)
    (h : meetBit P u v + meetBit P r s < meetBit P u r + meetBit P v s) :
    (P u ∧ P v ∧ ¬P r ∧ ¬P s) ∨ (¬P u ∧ ¬P v ∧ P r ∧ P s) := by
  by_cases hu : P u <;> by_cases hv : P v <;> by_cases hr : P r <;> by_cases hs : P s <;>
    simp_all [meetBit]

@[simp] theorem crossWeight_flip_left (a b : ℕ) (c : ℕ × ℕ) :
    crossWeight (a,b) c = crossWeight (b,a) c := by
  simp only [crossWeight,Raw.crosses,min_comm a b,max_comm a b]

/-- A lower chord wholly before b and the other wholly after a cannot gain
    both interval ranks at a common liftable index of a cover. -/
theorem interval_gain_contradiction (p a b A B u v r s : ℕ)
    (hba : b < a) (hap : a < p) (hBA : B < A)
    (hu : u ≤ b) (hv : v ≤ b) (hr : a ≤ r) (hs : a ≤ s)
    (hrp : r ≤ p) (hsp : s ≤ p)
    (hpa : (p = u ↔ a = v) ∧ (p = v ↔ a = u) ∧ (p = r ↔ a = s) ∧ (p = s ↔ a = r))
    (hqb : (0 = u ↔ b = v) ∧ (0 = v ↔ b = u) ∧ (0 = r ↔ b = s) ∧ (0 = s ↔ b = r))
    (hpA : (p = u → A = r) ∧ (p = v → A = s) ∧ (p = r → A = u) ∧ (p = s → A = v))
    (hqB : (0 = u → B = r) ∧ (0 = v → B = s) ∧ (0 = r → B = u) ∧ (0 = s → B = v))
    (hqout : 0 ≠ u → 0 ≠ v → 0 ≠ r → 0 ≠ s → B = b)
    (hbalance : p ≠ u → p ≠ v → p ≠ r → p ≠ s →
      crossWeight (u,r) (p,a) + crossWeight (v,s) (p,a) =
        crossWeight (u,v) (p,a) + crossWeight (r,s) (p,a)) : False := by
  by_cases hpr : p = r
  · by_cases hqu : 0 = u <;> by_cases hqv : 0 = v <;> omega
  by_cases hps : p = s
  · by_cases hqu : 0 = u <;> by_cases hqv : 0 = v <;> omega
  have har : a < r := by omega
  have has : a < s := by omega
  have hrp' : r < p := by omega
  have hsp' : s < p := by omega
  have h := hbalance (by omega) (by omega) hpr hps
  simp only [crossWeight,Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  split_ifs at h <;> omega

theorem two_interval_gain_impossible (p a b A B u v r s : ℕ)
    (hba : b < a) (hap : a < p) (hBA : B < A)
    (hup : u ≤ p) (hvp : v ≤ p) (hrp : r ≤ p) (hsp : s ≤ p)
    (hpa : (p = u ↔ a = v) ∧ (p = v ↔ a = u) ∧ (p = r ↔ a = s) ∧ (p = s ↔ a = r))
    (hqb : (0 = u ↔ b = v) ∧ (0 = v ↔ b = u) ∧ (0 = r ↔ b = s) ∧ (0 = s ↔ b = r))
    (hpA : (p = u → A = r) ∧ (p = v → A = s) ∧ (p = r → A = u) ∧ (p = s → A = v))
    (hqB : (0 = u → B = r) ∧ (0 = v → B = s) ∧ (0 = r → B = u) ∧ (0 = s → B = v))
    (hqout : 0 ≠ u → 0 ≠ v → 0 ≠ r → 0 ≠ s → B = b)
    (hbalance : p ≠ u → p ≠ v → p ≠ r → p ≠ s →
      crossWeight (u,r) (p,a) + crossWeight (v,s) (p,a) =
        crossWeight (u,v) (p,a) + crossWeight (r,s) (p,a))
    (hgain1 : meetBit (· ≤ b) u v + meetBit (· ≤ b) r s < meetBit (· ≤ b) u r + meetBit (· ≤ b) v s)
    (hgain2 : meetBit (· < a) u v + meetBit (· < a) r s < meetBit (· < a) u r + meetBit (· < a) v s) : False := by
  have h1 := meetBit_gain (· ≤ b) u v r s hgain1
  have h2 := meetBit_gain (· < a) u v r s hgain2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact interval_gain_contradiction p a b A B u v r s hba hap hBA h1.1 h1.2.1
      (by omega) (by omega) hrp hsp hpa hqb hpA hqB hqout hbalance
  · omega
  · omega
  · apply interval_gain_contradiction p a b A B r s u v hba hap hBA h1.2.2.1 h1.2.2.2
      (by omega) (by omega) hup hvp
      ⟨hpa.2.2.1,hpa.2.2.2,hpa.1,hpa.2.1⟩
      ⟨hqb.2.2.1,hqb.2.2.2,hqb.1,hqb.2.1⟩
      ⟨hpA.2.2.1,hpA.2.2.2,hpA.1,hpA.2.1⟩
      ⟨hqB.2.2.1,hqB.2.2.2,hqB.1,hqB.2.1⟩
      (fun hr hs hu hv => hqout hu hv hr hs)
    intro hr hs hu hv
    have h := hbalance hu hv hr hs
    rw [crossWeight_flip_left r u,crossWeight_flip_left s v]
    omega

end OG.L1
