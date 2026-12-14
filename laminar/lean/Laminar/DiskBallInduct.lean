/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep7

/-! # Laminar, layer 6 (batch 3): the induction along the stacking

Every stacked fill of a balanced colouring, in general position, has the invariant of a stage: the positions of its
edges of mixed colour on the parabola and the map of its level set. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- **The model along the stacking.** For every stage `K` of the stacking of a stacked fill `Kf` in general position
and every balanced colouring of `Kf`, the stage carries the invariant. -/
theorem disk_inv_exists (X : Config n 3) (hgp : GeneralPosition X) {c : Fin n → Bool}
    {Kf : Finset (Finset (Fin n))} (hKf : Stacking X Finset.univ Kf) (hb : Balanced Kf c)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : TetStack S K) (hsub : K ⊆ Kf) :
    ∃ τ Φ, DiskInv X c K τ Φ := by
  induction hK with
  | @tile T hT =>
    have hbal : Balanced {T} c := fun T' hT' => hb T' (hsub hT')
    obtain ⟨p, u, a, b, hR, rfl⟩ := balanced_tile_roles hT hbal
    exact disk_inv_roles X hgp hR
  | @stack S F K₀ p h hp hF hu ih =>
    obtain ⟨τ, Φ, inv⟩ := ih (fun T hT => hsub (Finset.mem_insert_of_mem hT))
    have hb0 : Balanced K₀ c := fun T hT => hb T (hsub (Finset.mem_insert_of_mem hT))
    have hbK : Balanced (insert (insert p F) K₀) c := fun T hT => hb T (hsub hT)
    obtain ⟨u, a, b, hFF, hua, hub, hab, hca, hcb, hAm, hBm, hside, hall⟩ :=
      stack_extract h hF hu hb0 inv
    have hR := stack_roles h hp hu hFF hua hub hab hca hcb hbK
    have H : StepHyp X c Kf S F K₀ p u a b τ Φ :=
      { roles := hR, hKf := hKf, hb := hb, h := h, hp := hp, hF := hF, hu := hu, hFF := hFF, hsub := hsub,
        inv := inv, hAm := hAm, hBm := hBm, hside := hside, hall := hall }
    obtain ⟨qC, qD, hti⟩ := H.choose_positions
    exact ⟨_, _, H.inv_new hti hgp⟩

end Laminar
