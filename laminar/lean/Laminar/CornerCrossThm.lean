/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerThm
import Laminar.CornerCross

/-! # Laminar, layer 6 (batch 4): `prop:corner`, by the crossings -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

lemma orient_uv_swap (X : Config n 3) (u v i j : Fin n) :
    orient X ![u, v, i, j] = -orient X ![u, v, j, i] := by
  simp [orient_eq_det3, det3, detR]; ring

lemma straddling_ne {X : Config n 3} {c : Fin n → Bool} {u v i j k : Fin n} (h : Straddling X c u v i j k) :
    i ≠ k ∧ i ≠ j ∧ k ≠ j := by
  obtain ⟨hiu, hiv, hju, hjv, hku, hkv, hij, hjk, hck, hcj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    unfold AngLt at hij hjk
    rw [orient_uv_swap] at hij
    linarith
  · rintro rfl; exact hcj rfl
  · rintro rfl; exact hcj hck.symm

lemma cornerW_ne (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v i j k : Fin n}
    (huv : u ≠ v) (h : Straddling X c u v i j k) : cornerW X c u v i j k ≠ 0 := by
  obtain ⟨hik, -, -⟩ := straddling_ne h
  obtain ⟨hiu, hiv, -, -, hku, hkv, -, -, -, -⟩ := h
  unfold cornerW
  split_ifs
  · exact orient_ne_zero_of_injective X hgp hiv.symm hkv.symm huv.symm hik hiu hku
  · exact orient_ne_zero_of_injective X hgp hiu.symm hku.symm huv hik hiv hkv

lemma cornerAtU_ne (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v i j k : Fin n} (huv : u ≠ v)
    (h : Straddling X c u v i j k) : cornerAtU X c u v i j k ≠ 0 := by
  have hW := cornerW_ne X hgp c huv h
  obtain ⟨hik, hij, hkj⟩ := straddling_ne h
  obtain ⟨hiu, hiv, hju, hjv, hku, hkv, -, -, -, -⟩ := h
  exact mul_ne_zero (orient_ne_zero_of_injective X hgp hiu.symm hku.symm hju.symm hik hij hkj) hW

lemma cornerAtV_ne (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v i j k : Fin n} (huv : u ≠ v)
    (h : Straddling X c u v i j k) : cornerAtV X c u v i j k ≠ 0 := by
  have hW := cornerW_ne X hgp c huv h
  obtain ⟨hik, hij, hkj⟩ := straddling_ne h
  obtain ⟨hiu, hiv, hju, hjv, hku, hkv, -, -, -, -⟩ := h
  exact mul_ne_zero (orient_ne_zero_of_injective X hgp hiv.symm hkv.symm hjv.symm hik hij hkj) hW

lemma det4_edge (X : Config n 3) (u v : Fin n) (t : ℝ) (q r s : Fin 3 → ℝ) :
    det4 (edgePt X u v t) q r s = (1 - t) * det4 (X u) q r s + t * det4 (X v) q r s := by
  simp only [det4_eq_det3, det3, detR, edgePt]
  simp
  ring

lemma det4_last_first (p q r : Fin 3 → ℝ) : det4 p q r p = 0 := by
  simp only [det4_eq_det3, det3, detR]
  simp

/-- The product in `CornerCond` is a positive multiple of `(1 - t) cornerAtU + t cornerAtV`. -/
lemma cornerCond_term (X : Config n 3) (c : Fin n → Bool) (u v i j k : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      det4 (edgePt X u v t) (X i) (X k) (X j) * det4 (edgePt X u v t) (X i) (X k) (X (colourEnd c u v j)) =
        ρ * ((1 - t) * cornerAtU X c u v i j k + t * cornerAtV X c u v i j k) := by
  unfold colourEnd cornerAtU cornerAtV cornerW
  simp only [orient_eq_det4]
  by_cases h : c u = c j
  · simp only [if_pos h]
    refine ⟨t, ht.1, ?_⟩
    rw [det4_edge X u v t (X i) (X k) (X j), det4_edge X u v t (X i) (X k) (X u), det4_last_first]
    ring
  · simp only [if_neg h]
    refine ⟨1 - t, by linarith [ht.2], ?_⟩
    rw [det4_edge X u v t (X i) (X k) (X j), det4_edge X u v t (X i) (X k) (X v), det4_last_first]
    ring

/-- The crossing of the triple, as the ratio of its two affine values. -/
lemma cornerT_eq (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v i j k : Fin n} (huv : u ≠ v)
    (h : Straddling X c u v i j k) :
    cornerT X u v i j k = cornerAtU X c u v i j k / (cornerAtU X c u v i j k - cornerAtV X c u v i j k) := by
  have hW := cornerW_ne X hgp c huv h
  unfold cornerT cornerAtU cornerAtV
  rw [← sub_mul, mul_div_mul_right _ _ hW]

end Laminar
