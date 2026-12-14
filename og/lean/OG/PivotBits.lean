/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCNonbasis
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace OG.L1

def upperBit (u v r w B x : ℕ) : Prop :=
  x = B ∨ x ≠ 1 ∧ ((x = u ∧ x < r) ∨ (x = v ∧ x < w) ∨ (x = r ∧ x < u) ∨ (x = w ∧ x < v))
def lowerBit (u v r w b x : ℕ) : Prop :=
  x = b ∨ x ≠ 1 ∧ ((x = u ∧ x < v) ∨ (x = v ∧ x < u) ∨ (x = r ∧ x < w) ∨ (x = w ∧ x < r))

theorem upper_difference_unique (u v r w b B : ℕ)
    (huv : u ≠ v) (hur : u ≠ r) (huw : u ≠ w) (hvr : v ≠ r) (hvw : v ≠ w) (hrw : r ≠ w)
    (hcross : Raw.crosses (u,r) (v,w) = true)
    (hb : 1 < b) (hB : 1 < B)
    (hqb : (1 = u ↔ b = v) ∧ (1 = v ↔ b = u) ∧ (1 = r ↔ b = w) ∧ (1 = w ↔ b = r))
    (hqB : (1 = u ↔ B = r) ∧ (1 = v ↔ B = w) ∧ (1 = r ↔ B = u) ∧ (1 = w ↔ B = v))
    (hout : 1 ≠ u → 1 ≠ v → 1 ≠ r → 1 ≠ w → B = b)
    (x y : ℕ) (hx : x = u ∨ x = v ∨ x = r ∨ x = w) (hy : y = u ∨ y = v ∨ y = r ∨ y = w)
    (hxt : upperBit u v r w B x) (hxs : ¬lowerBit u v r w b x)
    (hyt : upperBit u v r w B y) (hys : ¬lowerBit u v r w b y) : x = y := by
  simp only [Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcross
  unfold upperBit lowerBit at *
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals split_ifs at hcross <;> omega

theorem crossWeight_zero (u v A : ℕ) (hu : 0 < u) (hv : 0 < v) :
    crossWeight (u,v) (0,A) = if (u < A ∧ A < v) ∨ (v < A ∧ A < u) then 1 else 0 := by
  simp only [crossWeight,Raw.crosses,Nat.min_zero,Nat.max_zero,min_def,max_def,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

theorem pivot_difference_order (u v r w a b A B : ℕ)
    (huv : u ≠ v) (hur : u ≠ r) (huw : u ≠ w) (hvr : v ≠ r) (hvw : v ≠ w) (hrw : r ≠ w)
    (hcross : Raw.crosses (u,r) (v,w) = true)
    (hb : 1 < b) (hba : b < a) (hB : 1 < B) (hBA : B < A)
    (hpa : (0 = u ↔ a = v) ∧ (0 = v ↔ a = u) ∧ (0 = r ↔ a = w) ∧ (0 = w ↔ a = r))
    (hpA : (0 = u ↔ A = r) ∧ (0 = v ↔ A = w) ∧ (0 = r ↔ A = u) ∧ (0 = w ↔ A = v))
    (hqb : (1 = u ↔ b = v) ∧ (1 = v ↔ b = u) ∧ (1 = r ↔ b = w) ∧ (1 = w ↔ b = r))
    (hqB : (1 = u ↔ B = r) ∧ (1 = v ↔ B = w) ∧ (1 = r ↔ B = u) ∧ (1 = w ↔ B = v))
    (hout : 1 ≠ u → 1 ≠ v → 1 ≠ r → 1 ≠ w → B = b)
    (hpout : 0 ≠ u → 0 ≠ v → 0 ≠ r → 0 ≠ w → A = a)
    (hbalance : 0 ≠ u → 0 ≠ v → 0 ≠ r → 0 ≠ w →
      crossWeight (u,r) (0,A) + crossWeight (v,w) (0,A) =
        crossWeight (u,v) (0,A) + crossWeight (r,w) (0,A))
    (x y : ℕ) (hx : x = u ∨ x = v ∨ x = r ∨ x = w) (hy : y = u ∨ y = v ∨ y = r ∨ y = w)
    (hxt : upperBit u v r w B x) (hxs : ¬lowerBit u v r w b x)
    (hyt : ¬upperBit u v r w B y) (hys : lowerBit u v r w b y) : B < x ∨ y < A := by
  by_contra hn
  push Not at hn
  simp only [upperBit,lowerBit] at hxt hxs hyt hys
  simp only [Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcross
  have hzero : 0 = u ∨ 0 = v ∨ 0 = r ∨ 0 = w ∨
      (0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ r ∧ 0 ≠ w) := by omega
  rcases hzero with h0 | h0 | h0 | h0 | h0
  all_goals first
  | (split_ifs at hcross <;> grind)
  | (have hbal := hbalance (by omega) (by omega) (by omega) (by omega)
     simp (disch := omega) only [crossWeight_zero] at hbal
     split_ifs at hcross hbal <;> grind)

end OG.L1
