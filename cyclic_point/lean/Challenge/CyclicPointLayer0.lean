/- SPDX-License-Identifier: Apache-2.0
   Frozen targets. Placeholders are permitted here only, never in solutions. -/
import CyclicPoint.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace PG
variable {ι : Type*} (F : Finset ι) (p : ι → ℝ)
theorem cleanBound (hF : F.Nonempty) (hp : ∀ i ∈ F, 0 < p i) :
    0 < squares F p ∧ (total F p)^2 ≤ (F.card : ℝ) * squares F p ∧
    ((total F p)^2 = (F.card : ℝ) * squares F p ↔ ConstantOn F p) := by sorry

theorem uniformPart (hF : F.Nonempty) (c : ℝ) (hc : c ≠ 0)
    (hp : ∀ i ∈ F, p i = c) : participation F p = F.card := by sorry

theorem varianceIdentity (hF : F.Nonempty) :
    (∑ i ∈ F, (p i - mean F p)^2) = squares F p - (total F p)^2 / F.card ∧
    ((∑ i ∈ F, (p i - mean F p)^2) = 0 ↔ ConstantOn F p) := by sorry

theorem averaging (hF : F.Nonempty) (hp : ∀ i ∈ F, 0 < p i)
    (A A2 B B2 : ℝ) (hA : 0 < A) (hA2 : 0 < A2) (hB : 0 ≤ B) (hB2 : 0 ≤ B2) :
    let m := mean F p
    let N := (total F p * A + B)^2
    let D := squares F p * A2 + B2
    let Dm := squares F (fun _ => m) * A2 + B2
    0 < m ∧ total F (fun _ => m) = total F p ∧
    (total F (fun _ => m) * A + B)^2 = N ∧
    0 < D ∧ 0 < Dm ∧ Dm ≤ D ∧
    (Dm = D ↔ ConstantOn F p) ∧
    N / D ≤ N / Dm ∧ (N / D < N / Dm ↔ ¬ ConstantOn F p) := by sorry

theorem scalePart (c : ℝ) (hc : c ≠ 0) :
    participation F (fun i => c * p i) = participation F p := by sorry
end PG
namespace CyclicPoint
variable {n k : ℕ}
theorem cleanRepresentative (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (hsub : F ⊆ bases n k) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ I ∈ F, TP.maxMinor X I = c)
    (hzero : ∀ I ∈ bases n k, I ∉ F → TP.maxMinor X I = 0) :
    part X = F.card := by sorry

theorem cleanRepresentativeBound (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (hsub : F ⊆ bases n k) (hp : ∀ I ∈ F, 0 < TP.maxMinor X I)
    (hzero : ∀ I ∈ bases n k, I ∉ F → TP.maxMinor X I = 0) :
    part X ≤ F.card ∧ (part X = F.card ↔ PG.ConstantOn F (TP.maxMinor X)) := by sorry

theorem endpoint_minors (D : OrderedBlocks n k) (I : Bases n k) :
    plucker (endpointMatrix D) I = if Transversal D I then 1 else 0 := by sorry

theorem endpoint_count (D : OrderedBlocks n k) :
    (support (endpointMatrix D)).card = ∏ a, blockSize D a := by sorry

theorem endpoint_fullRank (D : OrderedBlocks n k) : FullRowRank (endpointMatrix D) := by sorry

theorem endpoint_part (D : OrderedBlocks n k) :
    part (endpointMatrix D) = (∏ a, blockSize D a : ℕ) := by sorry

theorem rowChangeMinor (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (I : Bases n k) :
    plucker (R * X) I = R.det * plucker X I := by sorry

theorem rowChangePart (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : R.det ≠ 0) : part (R * X) = part X := by sorry

theorem rankOnePart (w : Fin n → ℝ) :
    part (fun (_ : Fin 1) j => w j) = PG.participation Finset.univ w := by sorry

theorem endpoint21 :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1,1,0; 0,0,1]
    part X = 2 ∧
    (X.submatrix id ![0,1]).det = 0 ∧ (X.submatrix id ![0,2]).det = 1 ∧
    (X.submatrix id ![1,2]).det = 1 ∧
    (∀ J : Finset (Fin 2), J.card = 2 → (0 : Fin 2) ∈ J) := by sorry

theorem signTwo : (signMatrix 2).det = 1 := by sorry

theorem signedWrap :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1,1,0; 0,1,1]
    ((twistedShift X).submatrix id ![1,2]).det = 1 ∧
    ((Matrix.of fun i j => X i (finRotate 3 j)).submatrix id ![1,2]).det = -1 := by sorry

theorem controls :
    (1 * 1 - 1 * 1 + 1 * 1 : ℝ) ≠ 0 ∧
    ¬ (0 < (0 : ℝ)) ∧
    ((1 + 3 : ℝ)^2 * 0 + 1) / ((1^2 + 3^2 : ℝ) * 0 + 1) =
      ((2 + 2 : ℝ)^2 * 0 + 1) / ((2^2 + 2^2 : ℝ) * 0 + 1) ∧
    PG.participation (Finset.univ : Finset (Fin 2)) ![1,1] ≠
      PG.participation Finset.univ ![1,2] ∧
    PG.participation (Finset.univ : Finset (Fin 2)) ![1,-1] ≠
      PG.participation Finset.univ ![1,1] := by sorry
end CyclicPoint
