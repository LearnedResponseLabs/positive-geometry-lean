/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.PotentialSteps
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

lemma jump_le_of_diff (x y : ℤ) (W : ℕ) (hl : -(W : ℤ) ≤ y-x) (hh : y-x ≤ W) : potentialJump x y ≤ W := by
  unfold potentialJump
  by_cases h : x ≤ y
  · rw [max_eq_right h,min_eq_left h]; omega
  · rw [max_eq_left (by omega),min_eq_right (by omega)]; omega

lemma jump_lt_of_diff (x y : ℤ) (W : ℕ) (hl : -(W : ℤ) < y-x) (hh : y-x < W) : potentialJump x y < W := by
  unfold potentialJump
  by_cases h : x ≤ y
  · rw [max_eq_right h,min_eq_left h]; omega
  · rw [max_eq_left (by omega),min_eq_right (by omega)]; omega

lemma potentialJump_translate (x y t : ℤ) : potentialJump (x-t) (y-t)=potentialJump x y := by
  unfold potentialJump
  by_cases h : x ≤ y
  · rw [max_eq_right h,min_eq_left h,max_eq_right (by omega),min_eq_left (by omega)]
    congr 1; ring
  · rw [max_eq_left (by omega : y ≤ x),min_eq_right (by omega : y ≤ x),
      max_eq_left (by omega),min_eq_right (by omega)]
    congr 1; ring

lemma rowLevel_bound {N : ℕ} (r : GridPair N) : rowLevel r ≤ N := by
  have h := (row_level_bounds r).1
  unfold rowLevel mu at *
  omega

lemma rowLevel_positive_rank {N : ℕ} (r : GridPair N) (ha : 0 < rowLevel r) : 4 ≤ N := by
  have h := pair_level r
  have hk := r.hk; have hkl := r.hkl; have hl := r.hl
  unfold rowLevel at ha
  omega

lemma gridPhi_E_bounds {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (anchor p c : ℕ) (up : Bool)
    (hp : 1 ≤ p) (hpN : p+1 ≤ N) (hc : c ≤ min (N-1-p) (p-1)) :
    let W := weightK N+posE p c
    let d := gridPhi r (rowLevel r) anchor up (p+1) c-gridPhi r (rowLevel r) anchor up p c
    (-(W : ℤ) ≤ d ∧ d ≤ W) ∧
      (¬ (c=rowLevel r ∧ r.k ≤ p ∧ p < r.l) → -(W : ℤ) < d ∧ d < W) := by
  dsimp only
  have hK := (weightK_bounds N hN).1
  have ha := rowLevel_bound r
  by_cases hb : c < rowLevel r
  · rw [gridPhi_horizontal_below r (rowLevel r) anchor p c up hb]
    split_ifs <;> omega
  · have hab : rowLevel r ≤ c := by omega
    rw [gridPhi_horizontal_above r (rowLevel r) anchor p c up hab]
    have he := posE_verticalRise p (rowLevel r) c hab
    cases hs : up <;> simp only [upSign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
    all_goals split_ifs <;> omega

lemma gridPhi_S_bounds {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (anchor p c : ℕ) (up : Bool)
    (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c < mu N p) (hanchor : anchor ≤ N) :
    let W := weightK N+posS p c
    let d := gridPhi r (rowLevel r) anchor up p (c+1)-gridPhi r (rowLevel r) anchor up p c
    (-(W : ℤ) ≤ d ∧ d ≤ W) ∧
      (¬ (rowLevel r ≤ c ∧ p=anchor) → -(W : ℤ) < d ∧ d < W) := by
  dsimp only
  have hK := (weightK_bounds N hN).1
  by_cases hb : c < rowLevel r
  · rw [gridPhi_vertical_below r (rowLevel r) anchor p c up hb]
    have hN4 := rowLevel_positive_rank r (by omega)
    have hbig := weightK_large N hN4
    have hcN : c < N := by unfold mu at hc; omega
    have hrise := horizontalRise_bound r p c hcN
    omega
  · have hab : rowLevel r ≤ c := by omega
    rw [gridPhi_vertical_above r (rowLevel r) anchor p c up hab]
    have hd := pointDistance_bounds N p anchor hpN hanchor
    cases hs : up <;> simp only [upSign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
    all_goals omega

end OG.L4
