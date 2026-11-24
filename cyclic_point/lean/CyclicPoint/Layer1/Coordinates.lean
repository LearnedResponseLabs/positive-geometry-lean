/- SPDX-License-Identifier: Apache-2.0
Signed deletion in the sorted subset basis, tied to the double cofactor operator. -/
import CyclicPoint.Layer1.Augmented
noncomputable section
open scoped BigOperators
open Classical
namespace CyclicPoint.Layer1
variable {n k : ℕ}
def eraseBasis (I : Bases n (k+1)) (a : Fin (k+1)) : Bases n k :=
  ⟨I.1.erase (TP.index I a), by
    have hm : TP.index I a ∈ I.1 := (I.1.orderIsoOfFin I.2 a).property
    rw [Finset.card_erase_of_mem hm,I.2]
    omega⟩

lemma indexErase (I : Bases n (k+1)) (a : Fin (k+1)) :
    TP.index (eraseBasis I a) = TP.index I ∘ a.succAbove := by
  apply (Finset.orderEmbOfFin_unique (eraseBasis I a).2 _ _).symm
  · intro b
    apply Finset.mem_erase.mpr
    refine ⟨?_, (I.1.orderIsoOfFin I.2 (a.succAbove b)).property⟩
    exact (I.1.orderEmbOfFin I.2).injective.ne (Fin.succAbove_ne a b)
  · exact (I.1.orderEmbOfFin I.2).strictMono.comp a.strictMono_succAbove

lemma iotaEntry (g : Fin n → ℝ) (H : Bases n k) (I : Bases n (k+1)) :
    iota g H I = ∑ a : Fin (k+1),
      if H = eraseBasis I a then (-1:ℝ)^a.val * g (TP.index I a) else 0 := by
  unfold iota
  apply Finset.sum_congr rfl
  intro a _
  have h : H.1 = I.1.erase (TP.index I a) ↔ H = eraseBasis I a :=
    ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
  simp only [h]

lemma epsilonMul {β : Type*} (g : Fin n → ℝ) (A : Matrix (Bases n k) β ℝ)
    (I : Bases n (k+1)) (j : β) :
    (epsilon (k:=k) g * A) I j = ∑ a : Fin (k+1),
      (-1:ℝ)^a.val * g (TP.index I a) * A (eraseBasis I a) j := by
  simp only [Matrix.mul_apply, epsilon, Matrix.transpose_apply, iotaEntry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

lemma mulIota {α : Type*} (g : Fin n → ℝ) (A : Matrix α (Bases n k) ℝ)
    (i : α) (J : Bases n (k+1)) :
    (A * iota (k:=k) g) i J = ∑ b : Fin (k+1),
      A i (eraseBasis J b) * ((-1:ℝ)^b.val * g (TP.index J b)) := by
  simp only [Matrix.mul_apply, iotaEntry, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp

theorem contractionCoordinates (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    epsilon (k:=k) g * compound M * iota g = contracted M g := by
  ext I J
  rw [Matrix.mul_assoc,epsilonMul]
  simp_rw [mulIota, Finset.mul_sum]
  unfold contracted cofactor
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hm : M.submatrix (TP.index (eraseBasis I a)) (TP.index (eraseBasis J b)) =
      (M.submatrix (TP.index I) (TP.index J)).submatrix a.succAbove b.succAbove := by
    rw [indexErase,indexErase]
    rfl
  simp only [compound,hm,Function.comp_apply,pow_add]
  ring
end CyclicPoint.Layer1
