/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherGeometry

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_slack_mix (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b)
    (x z : Fin 3 → ℝ) (u v : ℝ) (huv : u + v = 1) (i : Fin 4) :
    slack a b i (u • x + v • z) = u * slack a b i x + v * slack a b i z := by
  rw [fisher_slack_bary y hy a b hab (u • x + v • z),
    fisher_slack_bary y hy a b hab x, fisher_slack_bary y hy a b hab z,
    fisher_bary_mix y hy x z u v huv]
  ring

lemma fisher_slack_pos (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 < bary y x i) (i : Fin 4) : 0 < slack a b i x := by
  rw [fisher_slack_bary y hy a b hab]
  exact mul_pos (hab i).1 (hx i)

theorem barrier_strictConvexOn (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    StrictConvexOn ℝ {x | ∀ i, 0 < bary y x i} (barrier a b w) := by
  have hp := fisher_slack_pos y hy a b hab
  refine ⟨?_, ?_⟩
  · intro x hx z hz u v hu hv huv i
    rw [fisher_bary_mix y hy x z u v huv]
    have hxi := hx i
    have hzi := hz i
    rcases lt_or_eq_of_le hu with hu | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hu hxi) (mul_nonneg hv hzi.le)
    · simp only [zero_add] at huv
      simp [huv, hzi]
  · intro x hx z hz hne u v hu hv huv
    have hn : ∃ i, slack a b i x ≠ slack a b i z := by
      by_contra h
      push_neg at h
      apply hne
      apply fisher_bary_injective y hy
      funext i
      have hi := h i
      rw [fisher_slack_bary y hy a b hab x, fisher_slack_bary y hy a b hab z] at hi
      exact mul_left_cancel₀ (ne_of_gt (hab i).1) hi
    have hh (i : Fin 4) :
        u * (w i * Real.log (slack a b i x)) + v * (w i * Real.log (slack a b i z)) ≤
          w i * Real.log (slack a b i (u • x + v • z)) := by
      rw [fisher_slack_mix y hy a b hab x z u v huv]
      have h := strictConcaveOn_log_Ioi.concaveOn.2 (show slack a b i x ∈ Set.Ioi 0 from hp x hx i)
        (show slack a b i z ∈ Set.Ioi 0 from hp z hz i) hu.le hv.le huv
      dsimp only [smul_eq_mul] at h
      nlinarith [mul_nonneg (hw i).le (sub_nonneg.mpr h)]
    obtain ⟨i, hi⟩ := hn
    have hs :
        u * (w i * Real.log (slack a b i x)) + v * (w i * Real.log (slack a b i z)) <
          w i * Real.log (slack a b i (u • x + v • z)) := by
      rw [fisher_slack_mix y hy a b hab x z u v huv]
      have h := strictConcaveOn_log_Ioi.2 (show slack a b i x ∈ Set.Ioi 0 from hp x hx i)
        (show slack a b i z ∈ Set.Ioi 0 from hp z hz i) hi hu hv huv
      dsimp only [smul_eq_mul] at h
      nlinarith [mul_pos (hw i) (sub_pos.mpr h)]
    have ht := Finset.sum_lt_sum (fun i _ => hh i) ⟨i, Finset.mem_univ i, hs⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    change -(∑ i, w i * Real.log (slack a b i (u • x + v • z))) <
      u * (-(∑ i, w i * Real.log (slack a b i x))) + v * (-(∑ i, w i * Real.log (slack a b i z)))
    linarith

theorem barrier_min (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (hab : FacetsOf y a b) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ i, 0 < bary y (∑ v, (w v / ∑ u, w u) • y v) i) ∧
      ∀ x, (∀ i, 0 < bary y x i) → x ≠ ∑ v, (w v / ∑ u, w u) • y v →
        barrier a b w (∑ v, (w v / ∑ u, w u) • y v) < barrier a b w x := by
  let W := ∑ i, w i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  let m := ∑ v, (w v / W) • y v
  have hsum : ∑ i, w i / W = 1 := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hW)
  have hm (i) : bary y m i = w i / W := fisher_bary_combination y hy _ hsum i
  have hmp (i) : 0 < bary y m i := by rw [hm]; exact div_pos (hw i) hW
  refine ⟨hmp, ?_⟩
  intro x hx hne
  have hn : ∃ i, bary y x i ≠ w i / W := by
    by_contra h
    push_neg at h
    apply hne
    apply fisher_bary_injective y hy
    funext i
    rw [h i, hm]
  have hlog (i) :
      Real.log (slack a b i x) - Real.log (slack a b i m) =
        Real.log (bary y x i / (w i / W)) := by
    rw [fisher_slack_bary y hy a b hab x, fisher_slack_bary y hy a b hab m, hm]
    rw [Real.log_mul (ne_of_gt (hab i).1) (ne_of_gt (hx i)),
      Real.log_mul (ne_of_gt (hab i).1) (ne_of_gt (div_pos (hw i) hW)),
      Real.log_div (ne_of_gt (hx i)) (ne_of_gt (div_pos (hw i) hW))]
    ring
  have halg (i) : w i * (bary y x i / (w i / W) - 1) = W * bary y x i - w i := by
    field_simp [ne_of_gt (hw i), ne_of_gt hW]
    <;> ring
  have hle (i) : w i * (Real.log (slack a b i x) - Real.log (slack a b i m)) ≤ W * bary y x i - w i := by
    rw [hlog, ← halg]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hx i) (div_pos (hw i) hW))) (hw i).le
  obtain ⟨i, hi⟩ := hn
  have hlt : w i * (Real.log (slack a b i x) - Real.log (slack a b i m)) < W * bary y x i - w i := by
    rw [hlog, ← halg]
    apply mul_lt_mul_of_pos_left _ (hw i)
    apply Real.log_lt_sub_one_of_pos (div_pos (hx i) (div_pos (hw i) hW))
    intro hh
    apply hi
    simpa using (div_eq_iff (ne_of_gt (div_pos (hw i) hW))).mp hh
  have ht := Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, hlt⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, fisher_bary_sum y hy x,
    mul_one] at ht
  change -(∑ i, w i * Real.log (slack a b i m)) < -(∑ i, w i * Real.log (slack a b i x))
  dsimp [W] at ht
  linarith

end Laminar
