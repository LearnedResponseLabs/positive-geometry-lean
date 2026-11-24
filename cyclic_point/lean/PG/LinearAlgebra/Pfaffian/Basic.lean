/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.PfaffianDefs

noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]

theorem pf_zero (A : Matrix (Fin 0) (Fin 0) R) : pf (m := 0) A = 1 := rfl

theorem pf_two (A : Matrix (Fin 2) (Fin 2) R) : pf (m := 1) A = A 0 1 := by
  simp [pf, pfPartner]

theorem pf_expand {m : ℕ} (A : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) :
    pf A = ∑ j : Fin (2*m+1), (-1 : R)^j.val * A 0 (pfPartner j) *
      pf (A.submatrix (pfDelete j) (pfDelete j)) := rfl

theorem pfDelete_strictMono {m : ℕ} (j : Fin (2*m+1)) : StrictMono (pfDelete j) := by
  intro a b hab
  change (if a.val < j.val then a.val + 1 else a.val + 2) <
    (if b.val < j.val then b.val + 1 else b.val + 2)
  have := Fin.lt_def.mp hab
  split <;> split <;> omega

theorem isAlt_submatrix {ι κ : Type*} (A : Matrix ι ι R) (hA : IsAlt A)
    (f : κ → ι) (_hf : Function.Injective f) : IsAlt (A.submatrix f f) := by
  constructor
  · ext i j
    exact congrFun (congrFun hA.1 (f i)) (f j)
  · exact fun i => hA.2 (f i)

lemma alt_entry {ι : Type*} {A : Matrix ι ι R} (hA : IsAlt A) (i j : ι) :
    A j i = -A i j := congrFun (congrFun hA.1 i) j

lemma alt_quadratic {ι : Type*} [Fintype ι] {A : Matrix ι ι R} (hA : IsAlt A)
    (v : ι → R) : ∑ i, ∑ j, v i * A i j * v j = 0 := by
  classical
  rw [← Finset.sum_product']
  apply Finset.sum_involution (fun ij _ => (ij.2, ij.1))
  · intro ij _
    dsimp
    rw [alt_entry hA ij.1 ij.2]
    ring
  · intro ij _ hn he
    have h : ij.1 = ij.2 := congrArg Prod.snd he
    apply hn
    simp [h, hA.2]
  · simp
  · simp

theorem isAlt_congr {ι κ : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hA : IsAlt A) (B : Matrix κ ι R) : IsAlt (B * A * B.transpose) := by
  constructor
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.1,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact alt_quadratic hA (B i)

end PG.LinearAlgebra
