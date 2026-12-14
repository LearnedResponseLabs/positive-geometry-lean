/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFill
import Laminar.Fixtures

noncomputable section
namespace Laminar

lemma affine_value3 (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x : Fin 3 → ℝ) :
    g x = (1 - x 0 - x 1 - x 2) * g ![0,0,0] + x 0 * g ![1,0,0] +
      x 1 * g ![0,1,0] + x 2 * g ![0,0,1] := by
  have hx : x = x 0 • ![1,0,0] + x 1 • ![0,1,0] + x 2 • ![0,0,1] := by
    ext i; fin_cases i <;> simp
  have hl : g.linear x = x 0 * g.linear ![1,0,0] + x 1 * g.linear ![0,1,0] +
      x 2 * g.linear ![0,0,1] := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [g.decomp]
  simp only [Pi.add_apply]
  rw [hl, show (![0,0,0] : Fin 3 → ℝ) = 0 by ext i; fin_cases i <;> rfl, g.linear.map_zero]
  ring

end Laminar
namespace Laminar.StackFixtures
open Laminar Laminar.SeparatorFixtures
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma stack6_affine (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :
    g (stack6 4) = (8/5) * g (stack6 0) + (1/5) * g (stack6 1) + (1/5) * g (stack6 2) - g (stack6 3) ∧
    g (stack6 5) = (7/20) * g (stack6 0) + (1/5) * g (stack6 1) - (1/20) * g (stack6 2) + (1/2) * g (stack6 3) := by
  constructor
  · convert affine_value3 g (stack6 4) using 1 <;> norm_num [stack6] <;> ring
  · convert affine_value3 g (stack6 5) using 1 <;> norm_num [stack6] <;> ring

lemma stack6_beyond_first : BeyondOnly stack6 {0,1,2,3} {0,1,2} 4 := by
  refine ⟨⟨by decide, by decide, axis 2, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro i hi hn; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro g hz hp
    have z0 := hz 0 (by simp)
    have z1 := hz 1 (by simp)
    have z2 := hz 2 (by simp)
    have p3 := hp 3 (by simp) (by decide)
    have hh := stack6_affine g
    linarith [hh.1, hh.2]
  · intro G hG hne g hz hp
    have hc : G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,2,3} ∨ G = {1,2,3} := by
      exact (by decide +kernel : ∀ G : Finset (Fin 6), G ⊆ {0,1,2,3} → G.card = 3 →
        G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,2,3} ∨ G = {1,2,3}) G hG.1 hG.2.1
    rcases hc with rfl | rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z1 := hz 1 (by simp)
      have z3 := hz 3 (by simp)
      have p2 := hp 2 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have p1 := hp 1 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      linarith [hh.1, hh.2]

lemma stack6_beyond_second : BeyondOnly stack6 {0,1,2,3,4} {0,1,3} 5 := by
  refine ⟨⟨by decide, by decide, axis 1, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro i hi hn; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro g hz hp
    have z0 := hz 0 (by simp)
    have z1 := hz 1 (by simp)
    have z3 := hz 3 (by simp)
    have p2 := hp 2 (by simp) (by decide)
    have p4 := hp 4 (by simp) (by decide)
    have hh := stack6_affine g
    linarith [hh.1, hh.2]
  · intro G hG hne g hz hp
    have hc : G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,3,4} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,3,4} ∨ G = {2,3,4} := by
      exact (by decide +kernel : ∀ G : Finset (Fin 6), G ⊆ {0,1,2,3,4} → G.card = 3 →
        G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,3,4} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,3,4} ∨ G = {2,3,4}) G hG.1 hG.2.1
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have p3 := hp 3 (by simp) (by decide)
      have p4 := hp 4 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · exact False.elim (hne rfl)
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z1 := hz 1 (by simp)
      have z4 := hz 4 (by simp)
      have p2 := hp 2 (by simp) (by decide)
      have p3 := hp 3 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have p1 := hp 1 (by simp) (by decide)
      have p4 := hp 4 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z2 := hz 2 (by simp)
      have z4 := hz 4 (by simp)
      have p1 := hp 1 (by simp) (by decide)
      have p3 := hp 3 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z0 := hz 0 (by simp)
      have z3 := hz 3 (by simp)
      have z4 := hz 4 (by simp)
      have p1 := hp 1 (by simp) (by decide)
      have p2 := hp 2 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      have p4 := hp 4 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have z4 := hz 4 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      have p3 := hp 3 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z1 := hz 1 (by simp)
      have z3 := hz 3 (by simp)
      have z4 := hz 4 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      have p2 := hp 2 (by simp) (by decide)
      linarith [hh.1, hh.2]
    · have hh := stack6_affine g
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have z4 := hz 4 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      have p1 := hp 1 (by simp) (by decide)
      linarith [hh.1, hh.2]

theorem stack6_stacking :
    Stacking SeparatorFixtures.stack6 Finset.univ FillFixtures.stack6Tiles := by
  have h0 : Stacking stack6 {0,1,2,3} {{0,1,2,3}} := Stacking.simplex (by decide)
  have h1 := Stacking.stack h0 (p := 4) (by decide) stack6_beyond_first
  have h1' : Stacking stack6 {0,1,2,3,4} {{0,1,2,3},{0,1,2,4}} := by
    convert h1 using 1 <;> decide
  have h2 := Stacking.stack h1' (p := 5) (by decide) stack6_beyond_second
  convert h2 using 1 <;> decide

theorem moment6_positive : AllPositive Fixtures.moment6 := by
  intro s hs
  have hm : homog (Fixtures.moment6 ∘ s) = Matrix.vandermonde (fun i => (s i : ℝ)) := by
    ext i j
    fin_cases j <;> simp [homog, Fixtures.moment6, Matrix.vandermonde, Function.comp_def]
  unfold orient
  rw [hm, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  apply sub_pos.mpr
  exact_mod_cast hs (Finset.mem_Ioi.mp hj)

end Laminar.StackFixtures
