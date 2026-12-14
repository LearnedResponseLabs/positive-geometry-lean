/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorDefs
import Laminar.SeparatorFixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem section_iff_cover (X : Config n k) {S τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X S ∅ τ g) :
    convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))) ↔
      convexHull ℝ (X '' (childPts X S τ g : Set (Fin n))) ∪
          convexHull ℝ (X '' (childPts X S τ (-g) : Set (Fin n))) =
        convexHull ℝ (X '' (S : Set (Fin n))) := by
  sorry

theorem separatingIn_iff_section (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) :
    SeparatingIn X S τ ↔
      convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))) := by
  sorry

theorem separating_avoids_supporting (X : Config n k) (hgp : GeneralPosition X) {S τ F : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ) (hF : SupportingIn X S F) :
    ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))), g y ≠ 0 := by
  sorry

theorem reached_separating_admissible (X : Config n k) (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hτ : SeparatingIn X C τ) :
    AdmissibleSplit X C inh τ := by
  sorry

theorem separating_relint_disjoint (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S σ τ : Finset (Fin n)} (hσ : SeparatingIn X S σ) (hτ : SeparatingIn X S τ) (hne : σ ≠ τ) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (X '' (σ : Set (Fin n)))))
      (intrinsicInterior ℝ (convexHull ℝ (X '' (τ : Set (Fin n))))) := by
  sorry

theorem child_separating_iff (X : Config n k) (hgp : GeneralPosition X) {S τ σ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ) (hne : σ ≠ τ) :
    SeparatingIn X (childPts X S τ g) σ ↔ SeparatingIn X S σ ∧ σ ⊆ childPts X S τ g := by
  sorry

end Laminar
namespace Laminar.SeparatorFixtures
open Laminar Laminar.BisectionFixtures

theorem bipyramid_separating : SeparatingIn bipyramid Finset.univ {0, 1, 2} := by
  sorry

theorem stack6_gp : GeneralPosition stack6 := by
  sorry

theorem stack6_separating :
    SeparatingIn stack6 Finset.univ {0, 1, 2} ∧ SeparatingIn stack6 Finset.univ {0, 1, 3} := by
  sorry

end Laminar.SeparatorFixtures
