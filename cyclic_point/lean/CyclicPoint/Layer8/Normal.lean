/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.BlockLift
import CyclicPoint.Layer8.PairBounds
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma zero_normal_form (n : ℕ) : SkewNormalForm (0 : Matrix (Fin n) (Fin n) ℝ) 1 (fun _ => 0) := by
  have hp : pairBlock n (fun _ => 0) = 0 := by ext i j; simp [pairBlock]
  refine ⟨?_,?_,?_,?_⟩
  · simp [Layer3.Orthonormal]
  · simp [hp]
  · simp
  · simp

theorem skewNormalForm_exists {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) : ∃ U σ, SkewNormalForm A U σ := by
  induction N using Nat.twoStepInduction with
  | zero =>
    have hz : A = 0 := Subsingleton.elim _ _
    subst A
    exact ⟨1,fun _ => 0,zero_normal_form 0⟩
  | one =>
    have hz : A = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact (isAlt_of_skew A hA).2 0
    subst A
    exact ⟨1,fun _ => 0,zero_normal_form 1⟩
  | more n ih _ =>
    by_cases hzero : A=0
    · subst A
      exact ⟨1,fun _ => 0,zero_normal_form (n+2)⟩
    obtain ⟨s,x,y,hs,hx,hy,hxy,hAx,hAy,hbound⟩ := maximal_skew_pair A hA hzero
    obtain ⟨U,hU,hU0,hU1⟩ := extend_real_pair x y hx hy hxy
    let R := U.submatrix id (fun a : Fin n => pairSplit n (Sum.inr a))
    let B := R.transpose*A*R
    have hB : B.transpose = -B := skew_compression A hA R
    obtain ⟨V,τ,hV⟩ := ih B hB
    have hC : (U.transpose*A*U).submatrix (pairSplit n) (pairSplit n) =
        Matrix.fromBlocks (!![0,s;-s,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 B := by
      apply pair_compression_split A U hA hU s
      · simpa only [hU0,hU1] using hAx
      · simpa only [hU0,hU1] using hAy
    obtain ⟨W,hW,hAW⟩ := lift_pair_frame A U B V s τ hU hV.1 hV.2.1 hC
    have hτs (a : ℕ) (ha : a < n/2) : τ a ≤ s := by
      have hsq := normal_pair_bound A W (prependPair s τ) hW hAW s hbound (a+1) (by omega)
      have hn := hV.2.2.1 a ha
      simp [prependPair] at hsq
      nlinarith
    refine ⟨W,prependPair s τ,hW,hAW,?_,?_⟩
    · intro a ha
      by_cases ha0 : a=0
      · simp [prependPair,ha0,hs.le]
      · simpa [prependPair,ha0] using hV.2.2.1 (a-1) (by omega)
    · intro a b hab hb
      by_cases hb0 : b=0
      · have ha0 : a=0 := by omega
        simp [ha0,hb0]
      by_cases ha0 : a=0
      · simp only [prependPair,ha0,if_pos rfl,if_neg hb0]
        exact hτs (b-1) (by omega)
      · simp only [prependPair,if_neg ha0,if_neg hb0]
        exact hV.2.2.2 (a-1) (b-1) (by omega) (by omega)

end CyclicPoint.Layer8
