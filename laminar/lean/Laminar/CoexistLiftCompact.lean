/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistCompact
import Laminar.CoexistPartial

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma coexist_sign_eq_iff_mul_pos {x y : ℝ} (hy : y ≠ 0) :
    SignType.sign x = SignType.sign y ↔ 0 < y * x := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [sign_neg hy]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [sign_neg hx, mul_pos_of_neg_of_neg hy hx]
    · simp
    · simp [sign_pos hx, not_lt_of_gt (mul_neg_of_neg_of_pos hy hx)]
  · rw [sign_pos hy]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [sign_neg hx, not_lt_of_gt (mul_neg_of_pos_of_neg hy hx)]
    · simp
    · simp [sign_pos hx, mul_pos hy hx]

/-- Compact perturbation control also allows a constraint whose baseline
vanishes identically and whose first coefficient has the required sign. -/
lemma coexist_finite_uniform_mixed {α ι : Type*} [TopologicalSpace α]
    {T : Set α} (hT : IsCompact T) (hne : T.Nonempty) (J : Finset ι) (A B : ι → α → ℝ)
    (hA : ∀ i ∈ J, ContinuousOn (A i) T) (hB : ∀ i ∈ J, ContinuousOn (B i) T)
    (hm : ∀ i ∈ J, (∀ t ∈ T, 0 < A i t) ∨ (∀ t ∈ T, A i t = 0 ∧ 0 < B i t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ J, ∀ t ∈ T, ∀ u, 0 < u → u ≤ ε → 0 < A i t + u * B i t := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i J hi ih =>
    have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T, ∀ u, 0 < u → u ≤ ε → 0 < A i t + u * B i t := by
      rcases hm i (by simp) with hp | hz
      · obtain ⟨ε, hε, he⟩ := coexist_uniform_affine_positive hT hne (A i) (B i)
          (hA i (by simp)) (hB i (by simp)) hp
        exact ⟨ε, hε, fun t ht u hu heps => he t ht u ⟨hu.le, heps⟩⟩
      · refine ⟨1, by norm_num, ?_⟩
        intro t ht u hu _
        rw [(hz t ht).1, zero_add]
        exact mul_pos hu (hz t ht).2
    obtain ⟨ε, hε, he⟩ := hex
    obtain ⟨δ, hδ, hd⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj)) (fun j hj => hm j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro j hj t ht u hu hub
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact he t ht u hu (hub.trans (min_le_left _ _))
    · exact hd j hj t ht u hu (hub.trans (min_le_right _ _))

def coexistLift (γ : ℝ → Config n 3) (p : Fin n) (b w : ℝ → Fin 3 → ℝ) (ε t : ℝ) : Config n 3 :=
  Function.update (γ t) p ((1+ε) • b t + (-ε) • w t)

lemma coexistLift_continuousOn (γ : ℝ → Config n 3) (p : Fin n)
    (b w : ℝ → Fin 3 → ℝ) (ε : ℝ) {T : Set ℝ}
    (hg : ContinuousOn γ T) (hb : ContinuousOn b T) (hw : ContinuousOn w T) :
    ContinuousOn (coexistLift γ p b w ε) T := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i = p
  · subst i
    convert (hb.const_smul (1+ε)).add (hw.const_smul (-ε)) using 1
    funext t
    simp [coexistLift]
  · simpa [coexistLift, hi, Function.comp_def] using (continuous_apply i).comp_continuousOn hg

lemma coexistLift_orient (γ : ℝ → Config n 3) (p : Fin n) (b w : ℝ → Fin 3 → ℝ)
    (ε t : ℝ) (q : Fin 4 → Fin n) :
    orient (coexistLift γ p b w ε t) q =
      orient (Function.update (γ t) p (b t)) q + ε *
        (orient (Function.update (γ t) p (b t)) q - orient (Function.update (γ t) p (w t)) q) := by
  unfold coexistLift
  have he : 1+ε = 1-(-ε) := by ring
  rw [he, coexist_orient_update_affine]
  ring

end Laminar
