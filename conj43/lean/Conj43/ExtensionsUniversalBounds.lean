/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.ExtensionsUniversalKappa
import Conj43.ExtensionsLipschitz
import Conj43.Statements

noncomputable section
namespace Conj43
variable {n : ℕ}

lemma universal_cycle_margin (F : LooplessBAP n) (θ : Fin n → ℝ) (η : ℝ)
    (hδ : θ ∈ marginSet F η) (cycles : List (List (Fin n)))
    (hc : ∀ c ∈ cycles, 3 ≤ c.length ∧ c.Nodup ∧ winding c = n)
    (hp : (cycles.flatMap cycleEdges).Perm (crossEdges F)) :
    ∀ c ∈ cycles, η ≤ Real.pi / c.length := by
  intro c hcm
  let es := cycleEdges c
  have hlen : es.length = c.length := by simp [es, cycleEdges]
  have hpos : (0 : ℝ) < c.length := by exact_mod_cast (show 0 < c.length by
    have := (hc c hcm).1
    omega)
  have hsum : (∑ i : Fin es.length, delta θ (es.get i)) = Real.pi := by
    rw [l5_sum_get]
    exact delta_cycle_sum_core θ c (hc c hcm).1 (hc c hcm).2.1 (hc c hcm).2.2
  have hle : (∑ _i : Fin es.length, η) ≤ ∑ i : Fin es.length, delta θ (es.get i) := by
    apply Finset.sum_le_sum
    intro i _
    apply hδ
    apply (l5_mem_crossEdges F _ _).mp
    exact hp.mem_iff.mp (List.mem_flatMap.mpr ⟨c, hcm, List.get_mem _ i⟩)
  rw [hsum] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen] at hle
  exact (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hle)

lemma universal_kappa_min (cycles : List (List (Fin n))) (hn : cycles ≠ [])
    (η : ℝ) (hη : 0 < η) (hc : ∀ c ∈ cycles, 3 ≤ c.length)
    (hηZ : ∀ c ∈ cycles, η ≤ Real.pi / c.length) :
    Real.tan η / 3 ≤ kappaStarZ cycles η := by
  cases he : (cycles.map fun c => kappaStar c.length η).min? with
  | none => exact (hn (List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp he))).elim
  | some a =>
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp he).1
    simpa [kappaStarZ, he] using tan_div_three_le_kappaStar c.length (hc c hcm) η hη (hηZ c hcm)

theorem universal_laplacian_sandwich (F : LooplessBAP n) (θ : Fin n → ℝ) (η : ℝ) (hη : 0 < η)
    (hδ : θ ∈ marginSet F η) (h : Fin n → ℝ) :
    Real.tan η / 3 * dotProduct h ((graphLaplacian F).mulVec h) ≤
        dotProduct h ((hessianMatrix F θ).mulVec h) ∧
      dotProduct h ((hessianMatrix F θ).mulVec h) ≤
        Real.cot η * dotProduct h ((graphLaplacian F).mulVec h) := by
  obtain ⟨cycles, hc, hp⟩ := winding_one_partition n F
  by_cases hn : cycles = []
  · have he : crossEdges F = [] := by simpa [hn] using hp.symm
    simp [extensions_graph_form, hessian_matrix_form_core, hessianQ, he]
  · have hηZ := universal_cycle_margin F θ η hδ cycles hc hp
    have hs := sharp_laplacian_sandwich F cycles hc hp θ η hη hδ hηZ h
    refine ⟨?_, hs.2⟩
    have hL : 0 ≤ dotProduct h ((graphLaplacian F).mulVec h) := by
      rw [extensions_graph_form]
      apply List.sum_nonneg
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_right
      (universal_kappa_min cycles hn η hη (fun c hcm => (hc c hcm).1) hηZ) hL).trans hs.1

theorem universal_inverse_lipschitz (F : LooplessBAP n) (η : ℝ) (hη : 0 < η)
    (lam : ℝ) (hlam : IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian F) ∧ 0 < μ} lam)
    (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (hCm : C ⊆ marginSet F η)
    (θ θ' : Fin n → ℝ) (hθ : θ ∈ C) (hθ' : θ' ∈ C) :
    quotNorm F (θ - θ') ≤
      euclidNorm (necklaceGradient F θ - necklaceGradient F θ') / (Real.tan η / 3 * lam) := by
  obtain ⟨cycles, hc, hp⟩ := winding_one_partition n F
  have hηZ := universal_cycle_margin F θ η (hCm hθ) cycles hc hp
  have hn := extensions_lipschitz_cycles_nonempty F cycles hp lam hlam
  have hκ := universal_kappa_min cycles hn η hη (fun c hcm => (hc c hcm).1) hηZ
  have hη3 : η ≤ Real.pi / 3 := by
    obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil cycles hn
    have hcR : (3 : ℝ) ≤ c.length := by exact_mod_cast (hc c hcm).1
    exact (hηZ c hcm).trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hcR)
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hη (by linarith [Real.pi_pos, hη3])
  have hden : 0 < Real.tan η / 3 * lam := mul_pos (by positivity) hlam.1.2
  have hb := sharp_inverse_lipschitz F cycles hc hp η hη hηZ lam hlam C hC
    (fun _ hz => hCm hz) θ θ' hθ hθ'
  exact hb.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden
    (mul_le_mul_of_nonneg_right hκ hlam.1.2.le))

end Conj43
