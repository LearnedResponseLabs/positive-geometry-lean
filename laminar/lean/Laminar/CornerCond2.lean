/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerThm

/-! # Laminar, layer 6 (batch 4): the condition of `prop:corner` with the sign of the middle colour

On a straddling triple the product in `CornerCond` is a positive multiple of `sg j * det4 (p_t, i, k, j)`. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ} {X : Config n 3} {u v : Fin n} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}

lemma cornerCond_iff2 (c : Fin n → Bool) (hc : c u ≠ c v) (hg : CornerHyp X u v g) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    CornerCond X c u v t ↔
      ∀ i j k, Straddling X c u v i j k →
        0 < cornerSg c v j * det4 (edgePt X u v t) (X i) (X k) (X j) := by
  have key : ∀ i j k, Straddling X c u v i j k →
      ∃ m : ℝ, 0 < m ∧
        det4 (edgePt X u v t) (X i) (X k) (X j) * det4 (edgePt X u v t) (X i) (X k) (X (colourEnd c u v j)) =
          m * (cornerSg c v j * det4 (edgePt X u v t) (X i) (X k) (X j)) := by
    intro i j k hstr
    obtain ⟨hi, hj, hk, h1, h2, -, -⟩ := (straddling_iff c t i j k).mp hstr
    have hDd := model_Dd_pos (cornerHyp_normal hg) (cornerHyp_gamma hg t hi) (cornerHyp_gamma hg t hj)
      (cornerHyp_gamma hg t hk) h1 h2
    obtain ⟨ρ, hρ, hvec⟩ := colourEnd_vec (X := X) c hc ht j
    refine ⟨ρ * det3 (cornerVec X u v t i) (cornerVec X u v t k) (X v - X u), mul_pos hρ hDd, ?_⟩
    rw [det4_eq_det3, det4_eq_det3]
    have e1 : X i - edgePt X u v t = cornerVec X u v t i := rfl
    have e2 : X k - edgePt X u v t = cornerVec X u v t k := rfl
    have e3 : X j - edgePt X u v t = cornerVec X u v t j := rfl
    rw [e1, e2, e3, hvec, det3_smul_last]
    ring
  constructor
  · intro H i j k hstr
    obtain ⟨m, hm, he⟩ := key i j k hstr
    have := H i j k hstr
    rw [he] at this
    exact (mul_pos_iff_of_pos_left hm).mp this
  · intro H i j k hstr
    obtain ⟨m, hm, he⟩ := key i j k hstr
    rw [he]
    exact mul_pos hm (H i j k hstr)

end Laminar
