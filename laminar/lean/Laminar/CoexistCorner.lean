/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs

noncomputable section
namespace Laminar

/-- The corner-region obstruction, including nonnegative boundary weights.
Multiplying the first coordinate by `V` and the second by `U` cancels the
coefficient of the negative-positive vertex. -/
lemma coexist_corner_necessary {A B U V W Z α β γ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hx : 0 < -α * A - β * U + γ * W)
    (hy : 0 < -α * B + β * V - γ * Z) : U * Z < W * V := by
  by_contra! h
  have hp := add_pos (mul_pos hV hx) (mul_pos hU hy)
  have hn := mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.mpr h)
  have ha := mul_nonneg hα (add_pos (mul_pos hV hA) (mul_pos hU hB)).le
  nlinarith

/-- Under the strict crossing order, every positive ratio of the two target
coordinates is achieved by strictly positive barycentric weights. This also
gives either order of crossings on the newly created opposite edge. -/
lemma coexist_corner_weights {A B U V W Z k : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (hZ : 0 < Z) (hk : 0 < k) (hcross : U * Z < W * V) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ α + β + γ = 1 ∧
      -α * A - β * U + γ * W = δ * A ∧
      -α * B + β * V - γ * Z = δ * k * B := by
  let D := W * V - U * Z
  have hD : 0 < D := sub_pos.mpr hcross
  let b := (2 * Z * A + (1 + k) * W * B) / D
  let c := (2 * V * A + (1 + k) * U * B) / D
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let s := 1 + b + c
  have hs : 0 < s := by dsimp [s]; positivity
  have hx : -A - b * U + c * W = A := by
    dsimp only [b, c]
    field_simp [ne_of_gt hD]
    <;> dsimp [D]
    <;> ring
  have hy : -B + b * V - c * Z = k * B := by
    dsimp only [b, c]
    field_simp [ne_of_gt hD]
    <;> dsimp [D]
    <;> ring
  refine ⟨1 / s, b / s, c / s, 1 / s, by positivity, by positivity,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · dsimp [s]
    field_simp
  · linear_combination hx / s
  · linear_combination hy / s

lemma coexist_corner_iff {A B U V W Z : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (hZ : 0 < Z) :
    (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      0 < -α * A - β * U + γ * W ∧ 0 < -α * B + β * V - γ * Z) ↔
      U * Z < W * V := by
  constructor
  · rintro ⟨α, β, γ, hα, _, hγ, _, hx, hy⟩
    exact coexist_corner_necessary hA hB hU hV hα.le hγ.le hx hy
  · intro h
    obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hs, hx, hy⟩ :=
      coexist_corner_weights hA hB hU hV hW hZ (k := 1) (by norm_num) h
    exact ⟨α, β, γ, hα, hβ, hγ, hs, hx ▸ mul_pos hδ hA,
      hy ▸ mul_pos (mul_pos hδ (by norm_num : (0 : ℝ) < 1)) hB⟩

end Laminar
