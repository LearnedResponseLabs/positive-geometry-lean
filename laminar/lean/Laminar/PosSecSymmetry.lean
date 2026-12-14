/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecBasic

noncomputable section
open scoped Matrix
namespace Laminar

def posSecBipyramid : Config 5 3 :=
  ![![0, 0, 1], ![0, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1, 0, 0]]

def posSecCycle : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![z 1, z 2, z 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

def posSecPerm : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 0 2

lemma posSecBipyramid_positive : AllPositive posSecBipyramid := by
  intro s hs
  have h01 := hs (show (0 : Fin 4) < 1 by decide)
  have h12 := hs (show (1 : Fin 4) < 2 by decide)
  have h23 := hs (show (2 : Fin 4) < 3 by decide)
  have he : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [he, orient_eq_det3]
  generalize h0 : s 0 = a at *
  generalize h1 : s 1 = b at *
  generalize h2 : s 2 = c at *
  generalize h3 : s 3 = d at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.lt_def] at * <;>
    norm_num [posSecBipyramid, det3, detR, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

lemma posSecCycle_det : LinearMap.det posSecCycle = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  norm_num [Matrix.det_fin_three, LinearMap.toMatrix'_apply, posSecCycle, Pi.single_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq]

lemma posSecCycle_orient {n : ℕ} (X : Config n 3) (s : Fin 4 → Fin n) :
    orient (fun i => posSecCycle (X i)) s = orient X s := by
  have he : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [he]
  simp [orient_eq_det3, det3, detR, posSecCycle]
  ring

lemma posSecPerm_action (i : Fin 5) :
    posSecBipyramid (posSecPerm i) = posSecCycle (posSecBipyramid i) := by
  fin_cases i <;> rfl

theorem positive_bipyramid_symmetry :
    ∃ X : Config 5 3, AllPositive X ∧ ∃ (A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)) (σ : Equiv.Perm (Fin 5)),
      0 < LinearMap.det A.linear ∧ (∀ z, A (A (A z)) = z) ∧ (∀ i, X (σ i) = A (X i)) ∧
      relabelTiles σ (positiveTiles 1) = positiveTiles 1 ∧
      σ 0 = 2 ∧ σ 2 = 4 ∧ σ 4 = 0 ∧ σ 1 = 1 ∧ σ 3 = 3 := by
  refine ⟨posSecBipyramid, posSecBipyramid_positive, posSecCycle.toAffineMap, posSecPerm,
    ?_, ?_, posSecPerm_action, ?_, ?_⟩
  · change 0 < LinearMap.det posSecCycle
    rw [posSecCycle_det]
    norm_num
  · intro z
    ext i
    fin_cases i <;> rfl
  · decide
  · decide

theorem no_spine_rule_five :
    ¬ ∃ ρ : Config 5 3 → Finset (Fin 5),
      (∀ (X : Config 5 3) (A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)), AllPositive X → 0 < LinearMap.det A.linear →
        ρ (fun i => A (X i)) = ρ X) ∧
      (∀ (X : Config 5 3) (σ : Equiv.Perm (Fin 5)), AllPositive X → AllPositive (fun i => X (σ i)) →
        relabelTiles σ (positiveTiles 1) = positiveTiles 1 →
        ρ (fun i => X (σ i)) = (ρ X).map σ.symm.toEmbedding) ∧
      ∀ X : Config 5 3, AllPositive X → ρ X ∈ ({{0, 4}, {0, 2}, {2, 4}} : Finset (Finset (Fin 5))) := by
  rintro ⟨ρ, hinv, heq, hchoices⟩
  have ha : (fun i => posSecBipyramid (posSecPerm i)) =
      (fun i => posSecCycle.toAffineMap (posSecBipyramid i)) := funext posSecPerm_action
  have hp : AllPositive (fun i => posSecBipyramid (posSecPerm i)) := by
    rw [ha]
    intro s hs
    change 0 < orient (fun i => posSecCycle (posSecBipyramid i)) s
    rw [posSecCycle_orient]
    exact posSecBipyramid_positive s hs
  have hdet : 0 < LinearMap.det posSecCycle.toAffineMap.linear := by
    change 0 < LinearMap.det posSecCycle
    rw [posSecCycle_det]
    norm_num
  have hfix := heq posSecBipyramid posSecPerm posSecBipyramid_positive hp (by decide)
  rw [ha, hinv posSecBipyramid posSecCycle.toAffineMap posSecBipyramid_positive hdet] at hfix
  have hc := hchoices posSecBipyramid posSecBipyramid_positive
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with hc | hc | hc <;> rw [hc] at hfix <;>
    exact absurd hfix (by decide)

end Laminar
