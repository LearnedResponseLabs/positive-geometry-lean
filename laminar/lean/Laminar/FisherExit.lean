/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherFlow

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_rho_strictMono (S : ℝ) : StrictMono (rho S) :=
  strictMono_of_hasDerivAt_pos (fisher_rho_deriv S) (fun t => Real.exp_pos _)

lemma fisher_rho_inverse (S r : ℝ) (h : 0 < 1 + S * r) :
    rho S (if S = 0 then r else Real.log (1 + S * r) / S) = r := by
  by_cases hS : S = 0
  · simp [rho, hS]
  · simp only [if_neg hS, rho]
    rw [mul_div_cancel₀ _ hS, Real.exp_log h]
    field_simp
    <;> ring

theorem exit_rule (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (lam : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = 1) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, 0 ≤ t → t < T → ∀ i, 0 < fisherFlow (orientW w) lam t i) ∧
      ∀ i, (fisherFlow (orientW w) lam T i = 0 ↔ i ≠ 0 ∧ ∀ j, j ≠ 0 → lam i / w i ≤ lam j / w j) := by
  classical
  let I : Finset (Fin 4) := Finset.univ.filter (fun i => i ≠ 0)
  have hI : I.Nonempty := ⟨1, by simp [I]⟩
  let r := I.inf' hI (fun i => lam i / w i)
  have hrle (i : Fin 4) (hi : i ≠ 0) : r ≤ lam i / w i := Finset.inf'_le _ (by simp [I, hi])
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hI (fun i => lam i / w i)
  have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hr : 0 < r := by change 0 < I.inf' hI _; rw [he]; exact div_pos (hlam j) (hw j)
  let S := ∑ i, orientW w i
  have hS : S = w 0 - w 1 - w 2 - w 3 := by
    simp [S, orientW, Fin.sum_univ_succ]
    ring
  have hbound (i) (hi : i ≠ 0) : r * w i ≤ lam i := (le_div_iff₀ (hw i)).mp (hrle i hi)
  have hsum' : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have hdomain : 0 < 1 + S * r := by
    rw [hS]
    nlinarith [hbound 1 (by decide), hbound 2 (by decide), hbound 3 (by decide),
      mul_pos (hw 0) hr, hlam 0]
  let T := if S = 0 then r else Real.log (1 + S * r) / S
  have hT : rho S T = r := fisher_rho_inverse S r hdomain
  have hzero : rho S 0 = 0 := by simp [rho]
  have hTpos : 0 < T := (fisher_rho_strictMono S).lt_iff_lt.mp (by rw [hzero, hT]; exact hr)
  refine ⟨T, hTpos, ?_, ?_⟩
  · intro t ht hlt i
    by_cases hi : i = 0
    · subst i
      exact fisherFlow_source_pos w hw lam hlam t ht
    · have ht' : rho S t < r := by rw [← hT]; exact fisher_rho_strictMono S hlt
      have hh : rho S t * w i < lam i := (lt_div_iff₀ (hw i)).mp (ht'.trans_le (hrle i hi))
      unfold fisherFlow
      apply mul_pos (Real.exp_pos _)
      change 0 < lam i + orientW w i * rho S t
      rw [orientW, if_neg hi]
      nlinarith
  · intro i
    by_cases hi : i = 0
    · subst i
      have hp := fisherFlow_source_pos w hw lam hlam T hTpos.le
      simp [ne_of_gt hp]
    · have heq : fisherFlow (orientW w) lam T i = 0 ↔ lam i / w i = r := by
        unfold fisherFlow
        rw [mul_eq_zero]
        simp only [Real.exp_ne_zero, false_or]
        change lam i + orientW w i * rho S T = 0 ↔ _
        rw [hT, orientW, if_neg hi, div_eq_iff (ne_of_gt (hw i))]
        constructor <;> intro h <;> nlinarith
      rw [heq]
      constructor
      · intro hh
        exact ⟨hi, fun k hk => hh ▸ hrle k hk⟩
      · rintro ⟨_, hall⟩
        exact le_antisymm (by simpa only [← he] using hall j hj0) (hrle i hi)

end Laminar
