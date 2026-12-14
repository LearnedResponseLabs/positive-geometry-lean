/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Fixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem convexPosition_iff_convexIndependent (X : Config n k) :
    ConvexPosition X ↔ ConvexIndependent ℝ X := by
  sorry

theorem hull_isCompact (X : Config n k) : IsCompact (hull X) := by
  sorry

theorem generalPosition_iff_orient_ne_zero (hn : k + 1 ≤ n) (X : Config n k) :
    GeneralPosition X ↔ ∀ s : Fin (k + 1) → Fin n, Function.Injective s → orient X s ≠ 0 := by
  sorry

theorem orient_continuous (s : Fin (k + 1) → Fin n) : Continuous fun X : Config n k => orient X s := by
  sorry

theorem orient_sign_const (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (s : Fin (k + 1) → Fin n) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, orient (X t) s ≠ 0) :
    SignType.sign (orient (X 1) s) = SignType.sign (orient (X 0) s) := by
  sorry

theorem gp_path_orient (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t))
    (s : Fin (k + 1) → Fin n) (hs : Function.Injective s) :
    SignType.sign (orient (X 1) s) = SignType.sign (orient (X 0) s) := by
  sorry

theorem circuit_relation (X : Config n k) (s : Fin (k + 2) → Fin n) :
    (∑ i, circuitCoeff X s i = 0) ∧ ∑ i, circuitCoeff X s i • X (s i) = 0 := by
  sorry

theorem not_separable_of_circuit (X : Config n k) (col : Fin n → Bool) (s : Fin (k + 2) → Fin n)
    (h : (∀ i, (col (s i) = true → 0 < circuitCoeff X s i) ∧ (col (s i) = false → circuitCoeff X s i < 0)) ∨
      (∀ i, (col (s i) = true → circuitCoeff X s i < 0) ∧ (col (s i) = false → 0 < circuitCoeff X s i))) :
    ¬ Separable X col := by
  sorry

theorem gp_path_keeps_block (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t)) (col : Fin n → Bool)
    (s : Fin (k + 2) → Fin n) (hs : Function.Injective s)
    (h : (∀ i, (col (s i) = true → 0 < circuitCoeff (X 0) s i) ∧ (col (s i) = false → circuitCoeff (X 0) s i < 0)) ∨
      (∀ i, (col (s i) = true → circuitCoeff (X 0) s i < 0) ∧ (col (s i) = false → 0 < circuitCoeff (X 0) s i))) :
    ¬ Separable (X 1) col := by
  sorry

end Laminar
namespace Laminar.Fixtures
open Laminar

theorem moment6_gp : GeneralPosition moment6 := by
  sorry

theorem moment6_circuit : circuitCoeff moment6 first5 = ![12, -48, 72, -48, 12] := by
  sorry

theorem moment6_blocked : ¬ Separable moment6 alternating6 := by
  sorry

theorem moment6_stays_blocked (X : ℝ → Config 6 3) (hX : ContinuousOn X (Set.Icc 0 1)) (h0 : X 0 = moment6)
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t)) : ¬ Separable (X 1) alternating6 := by
  sorry

theorem fillAB_gp : GeneralPosition fillA ∧ GeneralPosition fillB := by
  sorry

theorem fillAB_same_fill_orientations :
    ∀ q ∈ fillQuads, SignType.sign (orient fillA q) = SignType.sign (orient fillB q) := by
  sorry

theorem fillA_blocked : ¬ Separable fillA colourAB := by
  sorry

theorem fillB_separable : Separable fillB colourAB := by
  sorry

theorem no_gp_path_fillA_fillB :
    ¬ ∃ X : ℝ → Config 6 3, ContinuousOn X (Set.Icc 0 1) ∧ X 0 = fillA ∧ X 1 = fillB ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t) := by
  sorry

theorem zero_plus_control :
    var ![(0 : SignType), 1] = 0 ∧ maxVar ![(0 : SignType), 1] = 1 ∧
      ∀ v ∈ Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)}, (fun i => SignType.sign (v i)) ≠ ![0, 1] := by
  sorry

theorem mixed_weights_control :
    deriv (fun x : ℝ => Real.log |x| - 2 * Real.log |x - 1|) (-1) = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun x : ℝ => Real.log |x| - 2 * Real.log |x - 1|) x ≠ 0 := by
  sorry

theorem empty_family_control (X : Config 6 3) (P : Finset (Fin 6) → Prop) :
    (∀ t ∈ (∅ : Finset (Finset (Fin 6))), P t) ∧
      (⋃ t ∈ (∅ : Finset (Finset (Fin 6))), convexHull ℝ (X '' (t : Set (Fin 6)))) ≠ hull X := by
  sorry

theorem interval_feasible_iff (lo hi : Finset ℝ) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ lo, a < t) ∧ ∀ b ∈ hi, t < b) ↔
      (∀ a ∈ lo, a < 1) ∧ (∀ b ∈ hi, 0 < b) ∧ ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
  sorry

theorem interval_controls :
    (¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ ({3/4} : Finset ℝ), a < t) ∧ ∀ b ∈ ({1/4} : Finset ℝ), t < b) ∧
      ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ ({1/2} : Finset ℝ), a < t) ∧ ∀ b ∈ ({1/2} : Finset ℝ), t < b := by
  sorry

end Laminar.Fixtures
