/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.MatchingDefs
import PG.LinearAlgebra.Pfaffian.Basic
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]

lemma pfPartner_ne_zero {m : ℕ} (j : Fin (2*m+1)) : pfPartner j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [pfPartner] at this

lemma pfDelete_ne_zero {m : ℕ} (j : Fin (2*m+1)) (i : Fin (2*m)) :
    pfDelete j i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [pfDelete, Fin.val_zero] at this
  split at this <;> omega

lemma pfDelete_ne_partner {m : ℕ} (j : Fin (2*m+1)) (i : Fin (2*m)) :
    pfDelete j i ≠ pfPartner j := by
  intro h
  have := congrArg Fin.val h
  simp only [pfDelete, pfPartner] at this
  split at this <;> omega

lemma matchingVertex_injective {m : ℕ} (M : PfMatching m) :
    Function.Injective (matchingVertex M) := by
  induction m with
  | zero => intro a; exact Fin.elim0 a.1
  | succ m ih =>
    rintro ⟨i,b⟩ ⟨k,c⟩ h
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero =>
        cases b <;> cases c <;> simp_all [matchingVertex, pfPartner_ne_zero,
          Ne.symm (pfPartner_ne_zero M.1)]
      | succ k =>
        cases b <;> simp only [matchingVertex, Fin.cases_zero, Fin.cases_succ,
          Bool.false_eq_true, ite_false, ite_true] at h
        · exact False.elim (pfDelete_ne_zero _ _ h.symm)
        · exact False.elim (pfDelete_ne_partner _ _ h.symm)
    | succ i =>
      cases k using Fin.cases with
      | zero =>
        cases c <;> simp only [matchingVertex, Fin.cases_zero, Fin.cases_succ,
          Bool.false_eq_true, ite_false, ite_true] at h
        · exact False.elim (pfDelete_ne_zero _ _ h)
        · exact False.elim (pfDelete_ne_partner _ _ h)
      | succ k =>
        have h' := ih M.2 ((pfDelete_strictMono M.1).injective h)
        have he : (i,b) = (k,c) := h'
        apply Prod.ext
        · exact congrArg (fun x : Fin m × Bool => x.1.succ) he
        · exact congrArg (fun x : Fin m × Bool => x.2) he

theorem matchingVertex_bijective {m : ℕ} (M : PfMatching m) :
    Function.Bijective (matchingVertex M) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨matchingVertex_injective M, by simp [Nat.mul_comm]⟩

theorem pf_matching_sum {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf A = ∑ M : PfMatching m, (-1 : R)^(matchingParity M) *
      ∏ i : Fin m, A (matchingVertex M (i,false)) (matchingVertex M (i,true)) := by
  induction m with
  | zero =>
    letI : Unique (PfMatching 0) := inferInstanceAs (Unique Unit)
    simp [pf, matchingParity]
  | succ m ih =>
    change pf A = ∑ M : Fin (2*m+1) × PfMatching m, _
    rw [pf_expand, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M _
    simp only [matchingParity, Fin.prod_univ_succ, matchingVertex, Fin.cases_zero,
      Fin.cases_succ, Bool.false_eq_true, ite_false, ite_true, pow_add, Matrix.submatrix_apply]
    ring

end PG.LinearAlgebra
