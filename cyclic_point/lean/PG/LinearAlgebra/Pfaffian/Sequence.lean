/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.SequenceDefs
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R α β : Type*} [CommRing R]

lemma pairingRec_comp {n : ℕ} (A : α → α → R) (f : β → α) (v : Fin n → β) :
    pairingRec (fun a b => A (f a) (f b)) v = pairingRec A (f ∘ v) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₁ ih₂ =>
    simp only [pairingRec, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih₁]
    rfl

lemma pairingRec_cast {n k : ℕ} (h : n = k) (A : α → α → R) (v : Fin k → α) :
    pairingRec A (v ∘ Fin.cast h) = pairingRec A v := by
  subst k
  rfl

theorem pf_eq_pairingRec {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf A = pairingRec A id := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pf_expand]
    have h : 2*m+2 = 2*(m+1) := by omega
    rw [← pairingRec_cast h A id]
    simp only [pairingRec, Function.comp_apply, id_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    simp only [Matrix.submatrix]
    change (-1 : R)^j.val * A 0 (pfPartner j) * pairingRec (fun a b => A (pfDelete j a) (pfDelete j b)) id = _
    rw [pairingRec_comp (fun a b => A a b) (pfDelete j) id]
    congr 2
    funext i
    simp only [Function.comp_apply, id_eq, pfDelete_eq]
    rfl

lemma succAbove_succ_succ' {n : ℕ} (a : Fin (n+1)) (b : Fin n) :
    a.succ.succAbove b.succ = (a.succAbove b).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split <;> split <;> simp_all only [Fin.val_castSucc, Fin.val_succ] <;> omega

lemma double_delete_comm {n : ℕ} (i j : Fin (n+1)) (h : i ≤ j) (k : Fin n) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have hij := Fin.le_def.mp h
  split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ]
  all_goals try omega
  all_goals simp_all

lemma pairingRec_double {n : ℕ} (A : α → α → R) (v : Fin (n+4) → α) :
    pairingRec A v =
      A (v 0) (v 1) * pairingRec A (fun i : Fin (n+2) => v i.succ.succ) +
      ∑ a : Fin (n+2), ∑ b : Fin (n+1),
        (-1 : R)^(a.val+1+b.val) * A (v 0) (v a.succ.succ) *
          A (v 1) (v (a.succAbove b).succ.succ) *
          pairingRec A (fun k => v (a.succAbove (b.succAbove k)).succ.succ) := by
  rw [pairingRec, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
    Fin.succAbove_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [pairingRec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.val_succ, succAbove_succ_succ', Fin.succ_succAbove_zero,
    pow_add, Fin.succ_zero_eq_one]
  ring

theorem pairingRec_twoRow {n : ℕ} (A : α → α → R) (v : Fin (n+4) → α) :
    pairingRec A v =
      A (v 0) (v 1) * pairingRec A (fun i : Fin (n+2) => v i.succ.succ) +
      ∑ i : Fin (n+1), ∑ j ≥ i,
        (-1 : R)^(i.val+j.val+1) *
          (A (v 0) (v i.castSucc.succ.succ) * A (v 1) (v j.succ.succ.succ) -
           A (v 0) (v j.succ.succ.succ) * A (v 1) (v i.castSucc.succ.succ)) *
          pairingRec A (fun k => v (i.castSucc.succAbove (j.succAbove k)).succ.succ) := by
  rw [pairingRec_double, Fin.sum_sum_eq_sum_triangle_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using hij),
    Fin.succAbove_of_castSucc_lt _ _ (by simpa using hij)]
  simp only [Fin.val_castSucc, Fin.val_succ, double_delete_comm i j hij, pow_add, pow_one]
  ring
end PG.LinearAlgebra
