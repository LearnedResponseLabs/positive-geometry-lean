/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

/-- The ordered coordinate frame belonging to a subset. -/
def coord (I : Bases N d) : Matrix (Fin d) (Fin N) ℝ :=
  fun i => Pi.single (TP.index I i) 1

lemma coord_minor (I J : Bases N d) : plucker (coord I) J = if I=J then 1 else 0 := by
  classical
  have h := congrFun (congrFun (compound_one N d) I) J
  have he : (coord I).submatrix id (TP.index J) =
      (1 : Matrix (Fin N) (Fin N) ℝ).submatrix (TP.index I) (TP.index J) := by
    ext i j
    simp [coord,Matrix.submatrix_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [plucker,he]
  exact h

lemma formEval_coord (α : Bases N d → ℝ) (I : Bases N d) : formEval α (coord I) = α I := by
  classical
  simp [formEval, coord_minor]

lemma formEval_ext (α β : Bases N d → ℝ)
    (h : ∀ Z, formEval α Z = formEval β Z) : α=β := by
  funext I
  simpa only [formEval_coord] using h (coord I)

/-- The alternating multilinear map represented by subset coefficients. -/
def formAlt (α : Bases N d → ℝ) : (Fin N → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ :=
  ∑ I, α I • Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi (fun i => LinearMap.proj (TP.index I i)))

lemma formAlt_apply (α : Bases N d → ℝ) (Z : Matrix (Fin d) (Fin N) ℝ) :
    formAlt α Z = formEval α Z := by
  classical
  have hs (s : Finset (Bases N d)) (f : Bases N d → (Fin N → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ) :
      (∑ I ∈ s, f I) Z = ∑ I ∈ s, f I Z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      change f a Z + (∑ I ∈ s, f I) Z = _
      rw [ih]
  rw [formAlt,hs]
  apply Finset.sum_congr rfl
  intro I _
  rfl

/-- Port of the accepted ordered-index deletion argument; order and orientation are unchanged. -/
lemma index_eraseAt (J : Bases N (d+1)) (i : Fin (d+1)) :
    TP.index (eraseAt J i) = TP.index J ∘ i.succAbove := by
  have hi : Function.Injective (TP.index J) :=
    Subtype.val_injective.comp (J.1.orderIsoOfFin J.2).injective
  exact (Finset.orderEmbOfFin_unique (eraseAt J i).2 (f := TP.index J ∘ i.succAbove)
    (fun a => by
      simp only [eraseAt, Function.comp_apply, Finset.mem_erase]
      exact ⟨fun h => Fin.succAbove_ne i a (hi h), (J.1.orderIsoOfFin J.2 _).2⟩)
    ((J.1.orderEmbOfFin J.2).strictMono.comp (Fin.strictMono_succAbove i))).symm

lemma coord_remove (J : Bases N (d+1)) (i : Fin (d+1)) :
    (coord J).submatrix i.succAbove id = coord (eraseAt J i) := by
  ext a b
  simp [coord, index_eraseAt, Matrix.submatrix_apply]

lemma formEval_zero (Z : Matrix (Fin d) (Fin N) ℝ) : formEval (0 : Bases N d → ℝ) Z = 0 := by
  simp [formEval]

lemma formEval_smul (a : ℝ) (α : Bases N d → ℝ) (Z : Matrix (Fin d) (Fin N) ℝ) :
    formEval (a • α) Z = a * formEval α Z := by
  simp [formEval, Finset.mul_sum, mul_assoc]

end CyclicPoint.Layer8b
