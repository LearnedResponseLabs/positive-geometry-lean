/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionFixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem hull_inter_eq_of_disjoint_interiors (X : Config n k) (hgp : GeneralPosition X) (A B : Finset (Fin n))
    (hA : k + 1 ≤ A.card) (hB : k + 1 ≤ B.card)
    (hd : Disjoint (interior (convexHull ℝ (X '' (A : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (B : Set (Fin n)))))) :
    convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n))) =
      convexHull ℝ (X '' ((A ∩ B : Finset (Fin n)) : Set (Fin n))) := by
  sorry

theorem splitWitness_neg (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    SplitWitness X C inh τ (-g) := by
  sorry

theorem childPts_subset (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    childPts X C τ g ⊆ C := by
  sorry

theorem children_interiors_disjoint (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    Disjoint (interior (convexHull ℝ (X '' (childPts X C τ g : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (childPts X C τ (-g) : Set (Fin n))))) := by
  sorry

theorem reached_inherited_supporting (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hr : Reached X C inh) : ∀ F ∈ inh, SupportingIn X C F := by
  sorry

theorem cellConfig_gp (X : Config n k) (hgp : GeneralPosition X) (C : Finset (Fin n)) (hC : C.card = k + 2) :
    GeneralPosition (cellConfig X C hC) := by
  sorry

theorem reached_cell_supporting (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    ∀ Fs ∈ cellInh C hC inh, Supporting (cellConfig X C hC) Fs := by
  sorry

theorem reached_terminal_iff_frozen (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    Terminal X C inh ↔ Frozen (cellConfig X C hC) (cellInh C hC inh) := by
  sorry

theorem reached_terminal_iff (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    Terminal X C inh ↔
      ((posSide (cellConfig X C hC)).card ≤ 1 ∨
          3 ≤ (touched (posSide (cellConfig X C hC)) (cellInh C hC inh)).card) ∧
        ((negSide (cellConfig X C hC)).card ≤ 1 ∨
          3 ≤ (touched (negSide (cellConfig X C hC)) (cellInh C hC inh)).card) := by
  sorry

end Laminar
namespace Laminar.BisectionFixtures
open Laminar

theorem bipyramid_gp : GeneralPosition bipyramid := by
  sorry

theorem bipyramid_contact :
    convexHull ℝ (bipyramid '' ({0, 1, 2, 3} : Set (Fin 5))) ∩ convexHull ℝ (bipyramid '' ({0, 1, 2, 4} : Set (Fin 5))) =
      convexHull ℝ (bipyramid '' ({0, 1, 2} : Set (Fin 5))) := by
  sorry

theorem octo_gp : GeneralPosition octo := by
  sorry

theorem octo_reached : Reached octo octoCell octoInh := by
  sorry

theorem octo_terminal : Terminal octo octoCell octoInh := by
  sorry

end Laminar.BisectionFixtures
