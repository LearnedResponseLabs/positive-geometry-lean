/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.ExtensionsUniversalKappa
import Conj43.ExtensionsNonvacuousCell
import Conj43.ExtensionsLipschitzQuotient

noncomputable section
namespace Conj43

lemma universal_triangle_cell : triangleBAP = ExtensionsNonvacuous.F3 := by
  unfold triangleBAP ExtensionsNonvacuous.F3
  congr 1
  ext i
  fin_cases i <;> decide

lemma universal_triangle_edges : crossEdges triangleBAP = [(0, 1), (1, 2), (2, 0)] := by
  rw [universal_triangle_cell, ExtensionsNonvacuous.crossEdges_F3]

lemma universal_triangle_cross {p q : Fin 3} :
    CrossEdge triangleBAP p q ↔
      (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 0) := by
  rw [← l5_mem_crossEdges, universal_triangle_edges]
  simp

lemma universal_triangle_margin (a b η : ℝ) :
    (![0, a, b] : Fin 3 → ℝ) ∈ marginSet triangleBAP η ↔
      η ≤ a ∧ η ≤ b - a ∧ η ≤ Real.pi - b := by
  constructor
  · intro h
    have h01 := h 0 1 (universal_triangle_cross.mpr (by simp))
    have h12 := h 1 2 (universal_triangle_cross.mpr (by simp))
    have h20 := h 2 0 (universal_triangle_cross.mpr (by simp))
    refine ⟨?_, ?_, ?_⟩
    · simpa [delta] using h01
    · simpa [delta] using h12
    · simpa [delta, sub_eq_add_neg, add_comm] using h20
  · rintro ⟨h01, h12, h20⟩ p q hpq
    rcases universal_triangle_cross.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [delta] using h01
    · simpa [delta] using h12
    · simpa [delta, sub_eq_add_neg, add_comm] using h20

lemma universal_triangle_admissible (a b η : ℝ) (hη : 0 < η)
    (hm : (![0, a, b] : Fin 3 → ℝ) ∈ marginSet triangleBAP η) :
    Admissible triangleBAP ![0, a, b] := by
  obtain ⟨h01, h12, h20⟩ := (universal_triangle_margin a b η).mp hm
  intro p q hpq
  rcases universal_triangle_cross.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [delta] <;> constructor <;> linarith

theorem triangle_lam :
    IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian triangleBAP) ∧ 0 < μ} 3 := by
  rw [universal_triangle_cell]
  exact ExtensionsNonvacuous.lam_F3

theorem triangle_sandwich_attained (η : ℝ) (hη : 0 < η) (hη3 : η < Real.pi / 3) :
    ∃ θ ∈ marginSet triangleBAP η, ∃ h₁ h₂ : Fin 3 → ℝ,
      0 < dotProduct h₁ ((graphLaplacian triangleBAP).mulVec h₁) ∧
      dotProduct h₁ ((hessianMatrix triangleBAP θ).mulVec h₁) =
        Real.tan η / 3 * dotProduct h₁ ((graphLaplacian triangleBAP).mulVec h₁) ∧
      0 < dotProduct h₂ ((graphLaplacian triangleBAP).mulVec h₂) ∧
      dotProduct h₂ ((hessianMatrix triangleBAP θ).mulVec h₂) =
        Real.cot η * dotProduct h₂ ((graphLaplacian triangleBAP).mulVec h₂) := by
  refine ⟨![0, η, 2 * η], (universal_triangle_margin _ _ _).mpr ⟨le_rfl, by linarith, by linarith⟩,
    ![0, 1, 2], ![0, 1, 0], ?_⟩
  have hwrap : Real.cot (Real.pi - 2 * η) = -Real.cot (2 * η) := by
    simp [Real.cot_eq_cos_div_sin, Real.sin_pi_sub, Real.cos_pi_sub, neg_div]
  have hd := universal_cot_double η hη (by linarith [Real.pi_pos])
  simp only [extensions_graph_form, hessian_matrix_form_core, hessianQ, universal_triangle_edges]
  norm_num [delta, show 2 * η - η = η by ring, show - (2 * η) + Real.pi = Real.pi - 2 * η by ring,
    hwrap]
  constructor <;> linarith

lemma universal_triangle_shift (c : Fin 3 → ℝ) :
    ComponentShift triangleBAP c ↔ c 1 = c 0 ∧ c 2 = c 0 := by
  unfold ComponentShift
  rw [← edge_constant_iff_component_constant]
  constructor
  · intro hc
    have h01 := hc 0 1 (universal_triangle_cross.mpr (by simp))
    have h12 := hc 1 2 (universal_triangle_cross.mpr (by simp))
    exact ⟨h01.symm, (h01.trans h12).symm⟩
  · rintro ⟨h1, h2⟩ p q hpq
    rcases universal_triangle_cross.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.symm
    · exact h1.trans h2.symm
    · exact h2

lemma universal_triangle_quot (v : Fin 3 → ℝ) :
    quotNorm triangleBAP v = euclidNorm (v - fun _ => (v 0 + v 1 + v 2) / 3) := by
  let μ := (v 0 + v 1 + v 2) / 3
  let c₀ : Fin 3 → ℝ := fun _ => μ
  change quotNorm triangleBAP v = euclidNorm (v - c₀)
  apply le_antisymm (extensions_lipschitz_quot_le _ _ _ (fun _ _ _ => rfl))
  apply le_csInf (extensions_lipschitz_quot_nonempty _ _)
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := (universal_triangle_shift c).mp hc
  unfold euclidNorm
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Pi.sub_apply, h1, h2, c₀]
  dsimp [μ]
  nlinarith [sq_nonneg (c 0 - (v 0 + v 1 + v 2) / 3)]

lemma universal_triangle_grad (a b : ℝ) :
    necklaceGradient triangleBAP ![0, a, b] =
      ![Real.log (Real.sin (Real.pi - b)) - Real.log (Real.sin a),
        Real.log (Real.sin a) - Real.log (Real.sin (b - a)),
        Real.log (Real.sin (b - a)) - Real.log (Real.sin (Real.pi - b))] := by
  have hb : Bmat triangleBAP = !![-1, 0, 1; 1, -1, 0; 0, 1, -1] := by
    ext i j
    change Fin 3 at j
    fin_cases i <;> fin_cases j <;> decide
  have he : (fun j : Fin 3 => edgeOf triangleBAP j) = ![(0, 1), (1, 2), (2, 0)] := by
    funext j
    fin_cases j <;> decide
  have hB : realB triangleBAP = !![(-1 : ℝ), 0, 1; 1, -1, 0; 0, 1, -1] := by
    ext i j
    change Fin 3 at j
    change (Bmat triangleBAP i j : ℝ) = _
    rw [hb]
    fin_cases i <;> fin_cases j <;> norm_num
  unfold necklaceGradient
  rw [hB]
  change Matrix.mulVec (m := Fin 3) (n := Fin 3) _
    (fun j => Real.log (Real.sin (delta ![0, a, b] ((fun k : Fin 3 => edgeOf triangleBAP k) j)))) = _
  simp only [he]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, delta, sub_eq_add_neg, add_comm]

end Conj43
