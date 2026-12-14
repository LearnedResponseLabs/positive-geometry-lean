/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityFace

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

def fiberDensity_sinkCoords (j k : Fin 4) (β : Fin 2 → ℝ) (l : Fin 4) : ℝ :=
  if l = 0 then β 0 else if l = j then β 1 else if l = k then 1-β 0-β 1 else 0

def fiberDensity_inverseCoords (w : Fin 4 → ℝ) (j k : Fin 4) (β : Fin 2 → ℝ) (l : Fin 4) : ℝ :=
  (w 0 * fiberDensity_sinkCoords j k β l - β 0 * orientW w l) /
    (w 0 - (∑ n, orientW w n) * β 0)

def fiberDensity_inverse (w : Fin 4 → ℝ) (j k : Fin 4) (β : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![fiberDensity_inverseCoords w j k β 1, fiberDensity_inverseCoords w j k β 2]

lemma fiberDensity_inverse_domain (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    0 < w 0 - (∑ n, orientW w n) * β 0 := by
  rw [fiberDensity_orient_sum]
  have hW := fisher_sinkWeight_pos w hw
  rcases hβ with ⟨h0,h1,h2⟩
  have hb : β 0 ≤ 1 := by linarith
  by_cases hz : β 0 = 0
  · simpa [hz] using hw 0
  · have hp := mul_pos hW (lt_of_le_of_ne h0 (Ne.symm hz))
    nlinarith [mul_nonneg (hw 0).le (show 0 ≤ 1-β 0 by linarith)]

lemma fiberDensity_sinkCoords_sum (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) :
    ∑ l, fiberDensity_sinkCoords j k β l = 1 := by
  rw [fisher_sum_four _ i j k hi hj hk hij hik hjk]
  simp [fiberDensity_sinkCoords, hi, hj, hk, hij, hik, Ne.symm hjk]

lemma fiberDensity_sinkCoords_nonneg (j k : Fin 4) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle)
    (l : Fin 4) : 0 ≤ fiberDensity_sinkCoords j k β l := by
  unfold fiberDensity_sinkCoords
  split_ifs
  · exact hβ.1
  · exact hβ.2.1
  · linarith [hβ.2.2]
  · exact le_rfl

lemma fiberDensity_inverseCoords_sum (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    ∑ l, fiberDensity_inverseCoords w j k β l = 1 := by
  simp only [fiberDensity_inverseCoords, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, fiberDensity_sinkCoords_sum i j k hi hj hk hij hik hjk, mul_one]
  convert div_self (ne_of_gt (fiberDensity_inverse_domain w hw β hβ)) using 1 <;> ring

lemma fiberDensity_inverseCoords_zero (w : Fin 4 → ℝ) (j k : Fin 4) (β : Fin 2 → ℝ) :
    fiberDensity_inverseCoords w j k β 0 = 0 := by
  simp [fiberDensity_inverseCoords, fiberDensity_sinkCoords, orientW, mul_comm]

lemma fiberDensity_inverseCoords_nonneg (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (j k : Fin 4) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) (l : Fin 4) :
    0 ≤ fiberDensity_inverseCoords w j k β l := by
  by_cases hl : l = 0
  · subst l
    rw [fiberDensity_inverseCoords_zero]
  · unfold fiberDensity_inverseCoords
    rw [orientW, if_neg hl]
    apply div_nonneg _ (fiberDensity_inverse_domain w hw β hβ).le
    nlinarith [mul_nonneg (hw 0).le (fiberDensity_sinkCoords_nonneg j k β hβ l), mul_nonneg (hw l).le hβ.1]

lemma fiberDensity_seed_inverse (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    seedBary (fiberDensity_inverse w j k β) = fiberDensity_inverseCoords w j k β := by
  have hs := fiberDensity_inverseCoords_sum w hw i j k hi hj hk hij hik hjk β hβ
  rw [Fin.sum_univ_four, fiberDensity_inverseCoords_zero] at hs
  ext l
  fin_cases l
  · exact (fiberDensity_inverseCoords_zero w j k β).symm
  · rfl
  · rfl
  · change 1 - fiberDensity_inverseCoords w j k β 1 - fiberDensity_inverseCoords w j k β 2 = fiberDensity_inverseCoords w j k β 3
    linarith

lemma fiberDensity_inverse_mem (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    fiberDensity_inverse w j k β ∈ paramTriangle := by
  have hn := fiberDensity_inverseCoords_nonneg w hw j k β hβ
  have hs := fiberDensity_inverseCoords_sum w hw i j k hi hj hk hij hik hjk β hβ
  rw [Fin.sum_univ_four, fiberDensity_inverseCoords_zero] at hs
  change 0 ≤ fiberDensity_inverseCoords w j k β 1 ∧
    0 ≤ fiberDensity_inverseCoords w j k β 2 ∧
    fiberDensity_inverseCoords w j k β 1 + fiberDensity_inverseCoords w j k β 2 ≤ 1
  exact ⟨hn 1,hn 2,by have := hn 3; linarith⟩

lemma fiberDensity_inverse_ratio (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    exitRatio w (seedBary (fiberDensity_inverse w j k β)) =
      β 0 / (w 0 - (∑ n, orientW w n) * β 0) := by
  rw [fiberDensity_seed_inverse w hw i j k hi hj hk hij hik hjk β hβ]
  have hd := ne_of_gt (fiberDensity_inverse_domain w hw β hβ)
  have he : fiberDensity_inverseCoords w j k β i / w i =
      β 0 / (w 0 - (∑ n, orientW w n) * β 0) := by
    unfold fiberDensity_inverseCoords
    rw [show fiberDensity_sinkCoords j k β i = 0 by simp [fiberDensity_sinkCoords,hi,hij,hik],
      show orientW w i = -w i by simp [orientW,hi]]
    field_simp [hd,ne_of_gt (hw i)]
    <;> ring
  have hb (l : Fin 4) (hl : l ≠ 0) :
      β 0 / (w 0 - (∑ n, orientW w n) * β 0) ≤ fiberDensity_inverseCoords w j k β l / w l := by
    apply (le_div_iff₀ (hw l)).mpr
    unfold fiberDensity_inverseCoords
    rw [orientW, if_neg hl]
    apply (le_div_iff₀ (fiberDensity_inverse_domain w hw β hβ)).mpr
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd]
    nlinarith [mul_nonneg (hw 0).le (fiberDensity_sinkCoords_nonneg j k β hβ l)]
  exact le_antisymm (by rw [← he]; exact fiberDensity_ratio_le w _ i hi)
    (le_min (hb 1 (by decide)) (le_min (hb 2 (by decide)) (hb 3 (by decide))))

lemma fiberDensity_flow_inverse (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) (l : Fin 4) :
    fisherFlow (orientW w) (seedBary (fiberDensity_inverse w j k β))
      (exitTime w (seedBary (fiberDensity_inverse w j k β))) l = fiberDensity_sinkCoords j k β l := by
  have hmem := fiberDensity_inverse_mem w hw i j k hi hj hk hij hik hjk β hβ
  rw [fiberDensity_flow_exit w hw _ hmem,
    fiberDensity_inverse_ratio w hw i j k hi hj hk hij hik hjk β hβ,
    fiberDensity_seed_inverse w hw i j k hi hj hk hij hik hjk β hβ]
  have hd := ne_of_gt (fiberDensity_inverse_domain w hw β hβ)
  have he : 1 + (∑ n, orientW w n) * (β 0 / (w 0 - (∑ n, orientW w n) * β 0)) =
      w 0 / (w 0 - (∑ n, orientW w n) * β 0) := by field_simp; ring
  rw [he]
  let d := w 0 - (∑ n, orientW w n) * β 0
  have hd' : d ≠ 0 := hd
  change ((w 0 * fiberDensity_sinkCoords j k β l - β 0 * orientW w l) / d +
    orientW w l * (β 0 / d)) / (w 0 / d) = fiberDensity_sinkCoords j k β l
  field_simp [hd',ne_of_gt (hw 0)]
  <;> ring

lemma fiberDensity_exit_inverse (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    exitPoint y w (fiberDensity_inverse w j k β) = sinkPoint y j k β := by
  apply fisher_bary_injective y hy
  rw [fiberDensity_exit_bary y hy]
  ext l
  rw [fiberDensity_flow_inverse w hw i j k hi hj hk hij hik hjk β hβ]
  exact (fiberDensity_sink_bary y hy i j k hi hj hk hij hik hjk β l).symm

end Laminar
