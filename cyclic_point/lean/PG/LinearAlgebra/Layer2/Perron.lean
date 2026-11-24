/- SPDX-License-Identifier: Apache-2.0 -/
module
public import PG.LinearAlgebra.Layer2.Rayleigh
import all PG.LinearAlgebra.Layer2.Rayleigh
public section
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma eigenline (H : Matrix ι ι ℝ) (hs : H.IsSymm) (hn : Nonnegative H)
    (hc : Connected H) (L : ℝ) (v : ι → ℝ) (hv : Positive v)
    (he : Eigen H L v) (w : ι → ℝ) :
    Eigen H L w ↔ ∃ c : ℝ, w = c • v := by
  constructor
  · intro hw
    obtain ⟨c, hc⟩ := (sumSquaresEquality H hs hn hc L v hv he w).mp
      (quadratic_eigen H L w hw)
    refine ⟨c, funext fun i => ?_⟩
    exact (div_eq_iff (ne_of_gt (hv i))).mp (hc i)
  · rintro ⟨c, rfl⟩
    exact eigen_smul H L v he c

lemma sign_of_multiple (v w : ι → ℝ) (hv : Positive v) (hw : w ≠ 0)
    (hm : ∃ c : ℝ, w = c • v) : Positive w ∨ Positive (-w) := by
  obtain ⟨c, rfl⟩ := hm
  have hc : c ≠ 0 := by intro h; apply hw; simp [h]
  rcases lt_or_gt_of_ne hc with hc | hc
  · right
    intro i
    change 0 < -(c * v i)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hc (hv i))
  · left
    intro i
    exact mul_pos hc (hv i)

lemma positive_top_exists (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) (L : ℝ) (hL : RayleighMaximum H L) :
    ∃ v, Positive v ∧ normSq v = 1 ∧ Eigen H L v := by
  obtain ⟨u, hu, hq⟩ := hL.1
  have he : Eigen H L u := (rayleighEquality H hs L hL u).mp (by rw [hu, mul_one, hq])
  have ha := absoluteEigen H hs hn L hL u he
  have hnorm : normSq (absVec u) = 1 := by rw [normSq_abs, hu]
  have hne : absVec u ≠ 0 := by
    intro h
    have hz := (normSq_eq_zero (absVec u)).mpr h
    linarith
  exact ⟨absVec u, strictPositivity H hn hc L (absVec u) (fun i => abs_nonneg _) hne ha,
    hnorm, ha⟩

theorem symmetricPerron (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) :
    ∃ L v, RayleighMaximum H L ∧ Positive v ∧ normSq v = 1 ∧ Eigen H L v ∧
      (∀ w, Eigen H L w ↔ ∃ c : ℝ, w = c • v) ∧
      (∀ w, w ≠ 0 → Eigen H L w → Positive w ∨ Positive (-w)) := by
  obtain ⟨L, hL⟩ := rayleighMaximum H hs
  obtain ⟨v, hv, hnorm, he⟩ := positive_top_exists H hs hn hc L hL
  have line := eigenline H hs hn hc L v hv he
  exact ⟨L, v, hL, hv, hnorm, he, line,
    fun w hw hew => sign_of_multiple v w hv hw ((line w).mp hew)⟩

theorem conditionalTopEigenvectorSign (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) (L : ℝ) (hL : RayleighMaximum H L)
    (w : ι → ℝ) (hw : w ≠ 0) (he : Eigen H L w) :
    Positive w ∨ Positive (-w) := by
  obtain ⟨v, hv, _, hev⟩ := positive_top_exists H hs hn hc L hL
  exact sign_of_multiple v w hv hw ((eigenline H hs hn hc L v hv hev w).mp he)
end PG.LinearAlgebra
