/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep2

/-! # Laminar, layer 6 (batch 3): one stacking step, gluing

The old map `Φ` and the model of the new tile agree on the hull facet the tile was stacked on, so they glue. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ)
include H

lemma cucb : c u ≠ c b := by rw [← H.roles.cab]; exact H.roles.cua

lemma AB_ne : ({u, a} : Finset (Fin n)) ≠ {u, b} := by
  simp [disk_pair_eq, H.roles.ua, H.roles.ub, H.roles.ab, H.roles.ua.symm, H.roles.ub.symm]

lemma F_boundary : F ∈ boundaryFaces K₀ := ⟨H.hF, H.hu⟩

/-- The old map and the model of the new tile agree on the facet. -/
lemma compat (hgp : GeneralPosition X) {qC qD : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ tileLevel X F c) :
    Φ x = Psi X hgp H.roles (τ {u, a}) (τ {u, b}) qC qD x := by
  have hFF := H.hFF
  rw [hFF, tileLevel_face X H.roles.ua H.roles.ub H.roles.ab H.roles.cua H.cucb] at hx
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
  have hα' : α = 1 - β := by linarith
  subst hα'
  have haff := H.inv.aff F H.F_boundary {u, a} H.hAm {u, b} H.hBm (by rw [hFF]; intro y hy; simp at hy ⊢; tauto)
    (by rw [hFF]; intro y hy; simp at hy ⊢; tauto) H.AB_ne β hβ (by linarith)
  rw [emidE_pair X H.roles.ua, emidE_pair X H.roles.ub] at haff
  rw [haff]
  exact (H.roles.Psi_side_AB X hgp _ _ qC qD β hβ (by linarith)).symm

end StepHyp

end Laminar
