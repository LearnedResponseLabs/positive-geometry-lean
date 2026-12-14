/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerSetup

/-! # Laminar, layer 6 (batch 4): separating planes through a point of the edge

`corner_plane_iff` and `corner_separable_iff` (`prop:corner`, LTC-33). -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ} {X : Config n 3} {u v : Fin n} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}

/-- A separating form through `p_t` is the same as a form `L` with `L d > 0` and the signs `cornerSg`. -/
lemma corner_exists_iff (c : Fin n → Bool) (hc : c u ≠ c v) (hg : CornerHyp X u v g) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, StrictlySeparates X h c ∧ h (edgePt X u v t) = 0) ↔
      ∃ L : Fin 3 → ℝ, 0 < dot3 L (X v - X u) ∧
        ∀ z ∈ cornerLabels u v, 0 < cornerSg c v z * dot3 L (cornerVec X u v t z) := by
  have hsu : cornerSgn c u = -cornerSgn c v := by
    unfold cornerSgn
    cases hu : c u <;> cases hv : c v <;> simp_all
  constructor
  · rintro ⟨h, hsep, hp⟩
    refine ⟨cornerSgn c v • cornerN h, ?_, ?_⟩
    · rw [dot3_smul_left, dot3_N, aff_sub]
      have hu' := hsep u
      have hv' := hsep v
      unfold cornerSgn
      cases hu : c u <;> cases hv : c v <;> simp_all <;> linarith
    · intro z hz
      rw [dot3_smul_left, dot3_N, cornerVec, aff_sub, hp, sub_zero]
      have hz' := hsep z
      have hsq : cornerSgn c v * cornerSgn c v = 1 := by rcases cornerSgn_cases c v with h | h <;> rw [h] <;> norm_num
      have e : cornerSg c v z * (cornerSgn c v * h (X z)) = cornerSgn c z * h (X z) := by
        unfold cornerSg
        calc _ = cornerSgn c z * (cornerSgn c v * cornerSgn c v) * h (X z) := by ring
          _ = _ := by rw [hsq]; ring
      rw [e]
      unfold cornerSgn
      cases hzc : c z <;> simp_all
  · rintro ⟨L, hLd, hL⟩
    set L' : Fin 3 → ℝ := cornerSgn c v • L with hL'
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => dot3 L' x
        map_add' := by intro x y; simp [dot3]; ring
        map_smul' := by intro r x; simp [dot3]; ring }
    have hval : ∀ x, (f.toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) (-dot3 L' (edgePt X u v t))) x =
        dot3 L' (x - edgePt X u v t) := by
      intro x; simp [f, dot3]; ring
    have hsq : cornerSgn c v * cornerSgn c v = 1 := by
      rcases cornerSgn_cases c v with h | h <;> rw [h] <;> norm_num
    have hpos : ∀ i, 0 < cornerSgn c i * (cornerSgn c v * dot3 L (X i - edgePt X u v t)) := by
      intro i
      by_cases hiu : i = u
      · subst hiu
        rw [edgePt_sub_u, dot3_smul_right, hsu]
        have e : -cornerSgn c v * (cornerSgn c v * (-t * dot3 L (X v - X i))) =
            t * dot3 L (X v - X i) * (cornerSgn c v * cornerSgn c v) := by ring
        rw [e, hsq, mul_one]
        exact mul_pos ht.1 hLd
      · by_cases hiv : i = v
        · subst hiv
          rw [edgePt_sub_v, dot3_smul_right]
          have hv1 : cornerSgn c i * (cornerSgn c i * ((1 - t) * dot3 L (X i - X u))) =
              (1 - t) * dot3 L (X i - X u) * (cornerSgn c i * cornerSgn c i) := by ring
          rw [hv1]
          have hsq' : cornerSgn c i * cornerSgn c i = 1 := by
            rcases cornerSgn_cases c i with h | h <;> rw [h] <;> norm_num
          rw [hsq', mul_one]
          exact mul_pos (by linarith [ht.2]) hLd
        · have hz : i ∈ cornerLabels u v := mem_cornerLabels.mpr ⟨hiu, hiv⟩
          have := hL i hz
          have e : cornerSgn c i * (cornerSgn c v * dot3 L (X i - edgePt X u v t)) =
              cornerSg c v i * dot3 L (cornerVec X u v t i) := by
            unfold cornerSg cornerVec; ring
          rw [e]; exact this
    refine ⟨f.toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) (-dot3 L' (edgePt X u v t)), ?_, ?_⟩
    · intro i
      rw [hval, hL', dot3_smul_left]
      have h := hpos i
      constructor
      · intro hi
        have hsi : cornerSgn c i = 1 := by simp [cornerSgn, hi]
        rw [hsi] at h; linarith
      · intro hi
        have hsi : cornerSgn c i = -1 := by simp [cornerSgn, hi]
        rw [hsi] at h; linarith
    · rw [hval, sub_self]; simp [dot3]

lemma cornerSg_straddle (c : Fin n → Bool) (v i j k : Fin n) :
    (c i = c k ∧ c j ≠ c i) ↔
      (cornerSg c v i = cornerSg c v k ∧ cornerSg c v j = -cornerSg c v i) := by
  unfold cornerSg cornerSgn
  cases hi : c i <;> cases hj : c j <;> cases hk : c k <;> cases hv : c v <;> simp <;> norm_num

lemma straddling_iff (c : Fin n → Bool) (t : ℝ) (i j k : Fin n) :
    Straddling X c u v i j k ↔
      i ∈ cornerLabels u v ∧ j ∈ cornerLabels u v ∧ k ∈ cornerLabels u v ∧
        0 < det3 (X v - X u) (cornerVec X u v t i) (cornerVec X u v t j) ∧
        0 < det3 (X v - X u) (cornerVec X u v t j) (cornerVec X u v t k) ∧
        cornerSg c v i = cornerSg c v k ∧ cornerSg c v j = -cornerSg c v i := by
  unfold Straddling AngLt
  rw [orient_uv X u v i j t, orient_uv X u v j k t, mem_cornerLabels, mem_cornerLabels, mem_cornerLabels,
    ← cornerSg_straddle]
  tauto

lemma colourEnd_vec (c : Fin n → Bool) (hc : c u ≠ c v) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j : Fin n) :
    ∃ ρ : ℝ, 0 < ρ ∧ X (colourEnd c u v j) - edgePt X u v t = (ρ * cornerSg c v j) • (X v - X u) := by
  unfold colourEnd
  by_cases h : c u = c j
  · rw [if_pos h]
    refine ⟨t, ht.1, ?_⟩
    have : cornerSg c v j = -1 := by
      unfold cornerSg cornerSgn
      cases hu : c u <;> cases hv : c v <;> cases hj : c j <;> simp_all
    rw [this, edgePt_sub_u]; congr 1; ring
  · rw [if_neg h]
    refine ⟨1 - t, by linarith [ht.2], ?_⟩
    have : cornerSg c v j = 1 := by
      unfold cornerSg cornerSgn
      cases hu : c u <;> cases hv : c v <;> cases hj : c j <;> simp_all
    rw [this, edgePt_sub_v]; congr 1; ring

end Laminar
