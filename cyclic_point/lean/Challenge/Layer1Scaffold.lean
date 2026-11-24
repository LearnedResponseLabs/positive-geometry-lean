/- SPDX-License-Identifier: Apache-2.0
Immutable L1 targets. Only this challenge and its scaffold allow placeholders. -/
import CyclicPoint.Layer1.Defs
noncomputable section
open scoped BigOperators
open Classical
namespace CyclicPoint.Layer1
variable {n r k : ℕ}
theorem disjointEven (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (hd : ∀ a b, x a ≠ y b) (he : Even r) (hr : 0 < r) :
    (orderedSign x y).det = if alternating x y then (2 : ℝ)^(r-1) else 0 := by sorry

theorem emptyMinor (x y : Fin 0 → ℤ) : (orderedSign x y).det = 1 := by sorry

theorem tieIdentity (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y) :
    (orderedSign x y).det = tieAverage x y := by sorry

theorem perturbOrder (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (e : Fin r → Bool) :
    StrictMono (fun a => 3 * x a) ∧ StrictMono (perturbed x y e) ∧
    (∀ a b, 3 * x a ≠ perturbed x y e b) ∧
    (∀ a b, x a ≠ y b →
      signEntry (3 * x a) (perturbed x y e b) = signEntry (x a) (y b)) := by sorry

theorem evenNonnegative (he : Even r) (I J : Bases n r) :
    0 ≤ compound (signMatrix n) I J := by sorry

theorem strictEdge (he : Even r) (hr : 0 < r) (I J : Bases n r) (h : exchange I J) :
    0 < compound (signMatrix n) I J := by sorry

theorem diagonalScaling (M : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (I J : Bases n r) :
    compound (Matrix.diagonal s * M * Matrix.diagonal s) I J =
      minorScale s I * minorScale s J * compound M I J := by sorry

theorem scalePositive (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (I : Bases n r) :
    0 < minorScale s I := by sorry

theorem exchangeConnected (hr : 0 < r) (hrn : r < n) (I J : Bases n r) :
    Relation.ReflTransGen exchange I J := by sorry

theorem endpointVertices (I J : Bases n r) (h : r = 0 ∨ r = n) : I = J := by sorry

theorem evenSymmetric (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (he : Even r) (I J : Bases n r) :
    compound M I J = compound M J I := by sorry

/-- Stronger than the requested odd case: valid for every positive size. -/
theorem borderCofactor (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (v u : Fin (k+1) → ℝ) : (starBorder B v u).det = cofactor B v u := by sorry

theorem borderScaling (B : Matrix (Fin r) (Fin r) ℝ) (s t : Fin r → ℝ) :
    (starBorder (fun a b => s a * B a b * t b) s t).det =
      (∏ a, s a) * (∏ b, t b) * (starBorder B (fun _ => 1) (fun _ => 1)).det := by sorry

theorem oddFactorization (s : Fin n → ℝ) (I J : Bases n (k+1)) :
    contracted (weightedSign s) (distinguished s) I J =
      minorScale s I * minorScale s J *
        (starBorder ((signMatrix n).submatrix (TP.index I) (TP.index J))
          (fun _ => 1) (fun _ => 1)).det := by sorry

theorem oddNonnegative (hk : Even k) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (I J : Bases n (k+1)) : 0 ≤ contracted (weightedSign s) s I J := by sorry

theorem oddStrictEdge (hk : Even k) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (I J : Bases n (k+1)) (h : exchange I J) :
    0 < contracted (weightedSign s) s I J := by sorry

theorem contractionCoordinates (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    epsilon (k:=k) g * compound M * iota g = contracted M g := by sorry

theorem projectionElimination (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (hg : g ≠ 0) :
    epsilon (k:=k) g * compound (projection g * M * projection g) * iota g =
      epsilon g * compound M * iota g := by sorry
end CyclicPoint.Layer1
