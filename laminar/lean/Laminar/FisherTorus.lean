/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs

noncomputable section
open scoped Matrix
open Finset Filter
namespace Laminar

lemma fisher_torus_shift (lam a : Fin 4 → ℝ) (m s : ℝ) (i : Fin 4) :
    torusOrbit lam a s i = lam i * Real.exp (s * (a i - m)) /
      ∑ j, lam j * Real.exp (s * (a j - m)) := by
  have he (j : Fin 4) : Real.exp (s * (a j - m)) = Real.exp (s * a j) * Real.exp (-s * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he, ← mul_assoc, ← Finset.sum_mul]
  exact (mul_div_mul_right _ _ (Real.exp_ne_zero _)).symm

theorem torusOrbit_tendsto (lam a : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i) :
    Filter.Tendsto (torusOrbit lam a) Filter.atBot
      (nhds fun i => if a i = Finset.univ.inf' Finset.univ_nonempty a then
        lam i / ∑ j ∈ Finset.univ.filter (fun j => a j = Finset.univ.inf' Finset.univ_nonempty a), lam j
        else 0) := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty a
  let L : Fin 4 → ℝ := fun i => if a i = m then lam i else 0
  have hmin (i) : m ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
  have hlim (i) : Tendsto (fun s : ℝ => lam i * Real.exp (s * (a i - m))) atBot (nhds (L i)) := by
    by_cases h : a i = m
    · simpa [L, h] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => lam i) atBot (nhds (lam i)))
    · have hp : 0 < a i - m := sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm h))
      have hh := Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hp).mpr tendsto_id)
      simpa [L, h] using hh.const_mul (lam i)
  have hsum : ∑ i, L i = ∑ j ∈ Finset.univ.filter (fun j => a j = m), lam j := by
    simp [L, Finset.sum_filter]
  have hpos : 0 < ∑ i, L i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    have hn : ∀ j ∈ Finset.univ, 0 ≤ L j := by
      intro j _
      dsimp [L]
      split_ifs
      · exact (hlam j).le
      · exact le_rfl
    exact Finset.sum_pos' hn ⟨i, Finset.mem_univ i, by simpa [L, show a i = m from hi.symm] using hlam i⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have hh := (hlim i).div (tendsto_finsetSum Finset.univ (fun j _ => hlim j)) (ne_of_gt hpos)
  simp_rw [fisher_torus_shift lam a m]
  convert! hh using 1 <;> simp only [hsum, L, ite_div, zero_div] <;> rfl


theorem torusOrbit_from_source (lam a : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i) (p : Fin 4 → ℝ)
    (hp : Filter.Tendsto (torusOrbit lam a) Filter.atBot (nhds p)) (hp0 : p 0 = 0) (hpi : ∀ i, i ≠ 0 → 0 < p i) :
    a 1 = a 2 ∧ a 2 = a 3 ∧ a 1 < a 0 ∧
      ∀ s, ∃ r, 0 < r ∧ r < 1 ∧ torusOrbit lam a s = fun i => (1 - r) * p i + r * (if i = 0 then 1 else 0) := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty a
  let D := ∑ j ∈ Finset.univ.filter (fun j => a j = m), lam j
  have he : p = fun i => if a i = m then lam i / D else 0 :=
    tendsto_nhds_unique hp (torusOrbit_tendsto lam a hlam)
  have hs (i : Fin 4) (hi : i ≠ 0) : a i = m := by
    by_contra h
    have hz : p i = 0 := by rw [he]; simp [h]
    exact (ne_of_gt (hpi i hi)) hz
  have hD : 0 < D := by
    apply Finset.sum_pos' (fun i _ => (hlam i).le)
    exact ⟨1, by simp [hs 1 (by decide)], hlam 1⟩
  have h0 : a 0 ≠ m := by
    intro h
    have hz := congrFun he 0
    simp only [h, if_true, hp0] at hz
    exact (ne_of_gt (div_pos (hlam 0) hD)) hz.symm
  have hm0 : m < a 0 := lt_of_le_of_ne (Finset.inf'_le a (Finset.mem_univ 0)) (Ne.symm h0)
  refine ⟨(hs 1 (by decide)).trans (hs 2 (by decide)).symm,
    (hs 2 (by decide)).trans (hs 3 (by decide)).symm, ?_, ?_⟩
  · simpa [hs 1 (by decide)] using hm0
  · intro s
    let E := lam 0 * Real.exp (s * (a 0 - m))
    have hE : 0 < E := mul_pos (hlam 0) (Real.exp_pos _)
    have hden : ∑ j, lam j * Real.exp (s * (a j - m)) = E + D := by
      have hd : D = lam 1 + lam 2 + lam 3 := by
        simp [D, Finset.sum_filter, Fin.sum_univ_succ, add_assoc, h0, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
      rw [hd]
      simp [E, Fin.sum_univ_succ, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
      ring
    refine ⟨E / (E + D), div_pos hE (add_pos hE hD), (div_lt_one (add_pos hE hD)).mpr (by linarith), ?_⟩
    funext i
    rw [fisher_torus_shift lam a m, hden, he]
    by_cases hi : i = 0
    · subst i
      simp [h0, E]
    · simp only [hs i hi, sub_self, mul_zero, Real.exp_zero, mul_one, if_true, if_neg hi, mul_zero, add_zero]
      field_simp [ne_of_gt hD, ne_of_gt (add_pos hE hD)]
      <;> ring

end Laminar
