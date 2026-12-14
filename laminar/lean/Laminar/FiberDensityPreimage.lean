/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityInverse

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fiberDensity_inverse_of_exit (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (β : Fin 2 → ℝ)
    (hp : exitPoint y w μ = sinkPoint y j k β) : fiberDensity_inverse w j k β = μ := by
  have hflow (l : Fin 4) : fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) l =
      fiberDensity_sinkCoords j k β l := by
    have hh := congrFun (congrArg (bary y) hp) l
    rw [fiberDensity_exit_bary y hy, fiberDensity_sink_bary y hy i j k hi hj hk hij hik hjk] at hh
    exact hh
  let S := ∑ n, orientW w n
  let r := exitRatio w (seedBary μ)
  let f := 1+S*r
  have hf : f ≠ 0 := ne_of_gt (fiberDensity_exit_domain w hw μ hμ).2
  have h0 : β 0 = w 0 * r / f := by
    have hh := hflow 0
    rw [fiberDensity_flow_exit w hw μ hμ] at hh
    change (0+w 0*r)/f = β 0 at hh
    simpa using hh.symm
  have hd : w 0 - S*β 0 = w 0/f := by
    rw [h0]
    field_simp [hf]
    dsimp [f]
    ring
  have hc (l : Fin 4) : fiberDensity_inverseCoords w j k β l = seedBary μ l := by
    unfold fiberDensity_inverseCoords
    change (w 0 * fiberDensity_sinkCoords j k β l - β 0 * orientW w l) / (w 0 - S*β 0) = _
    rw [hd, h0, ← hflow l, fiberDensity_flow_exit w hw μ hμ]
    change (w 0 * ((seedBary μ l+orientW w l*r)/f) - (w 0*r/f)*orientW w l) / (w 0/f) = _
    field_simp [hf,ne_of_gt (hw 0)]
    <;> ring
  ext l
  fin_cases l
  · exact hc 1
  · exact hc 2

lemma fiberDensity_inverse_injOn (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Set.InjOn (fiberDensity_inverse w j k) paramTriangle := by
  intro β hβ γ hγ he
  have hs : sinkPoint y j k β = sinkPoint y j k γ := by
    rw [← fiberDensity_exit_inverse y hy w hw i j k hi hj hk hij hik hjk β hβ,
      ← fiberDensity_exit_inverse y hy w hw i j k hi hj hk hij hik hjk γ hγ, he]
  have hh := congrArg (fun x => (![bary y x 0,bary y x j] : Fin 2 → ℝ)) hs
  simpa only [fiberDensity_sink_parameters y hy i j k hi hj hk hij hik hjk] using hh

lemma fiberDensity_patch_preimage (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (B : Set (Fin 2 → ℝ)) (hBT : B ⊆ paramTriangle) :
    exitPoint y w ⁻¹' (sinkPoint y j k '' B) ∩ paramTriangle = fiberDensity_inverse w j k '' B := by
  ext μ
  constructor
  · rintro ⟨⟨β,hβ,hp⟩,hμ⟩
    exact ⟨β,hβ,fiberDensity_inverse_of_exit y hy w hw i j k hi hj hk hij hik hjk μ hμ β hp.symm⟩
  · rintro ⟨β,hβ,rfl⟩
    exact ⟨⟨β,hβ,(fiberDensity_exit_inverse y hy w hw i j k hi hj hk hij hik hjk β (hBT hβ)).symm⟩,
      fiberDensity_inverse_mem w hw i j k hi hj hk hij hik hjk β (hBT hβ)⟩

end Laminar
