/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.PairExtension
import CyclicPoint.Layer8.BlockSplit
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma pair_compression_split {n : ℕ} (A U : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (hA : A.transpose = -A) (hU : Orthonormal U) (s : ℝ)
    (h0 : A.mulVec (fun i => U i 0) = (-s) • (fun i => U i 1))
    (h1 : A.mulVec (fun i => U i 1) = s • (fun i => U i 0)) :
    let R := U.submatrix id (fun a : Fin n => pairSplit n (Sum.inr a))
    (U.transpose * A * U).submatrix (pairSplit n) (pairSplit n) =
      Matrix.fromBlocks (!![0,s;-s,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (R.transpose*A*R) := by
  classical
  dsimp only
  let C := U.transpose * A * U
  have hsk : C.transpose = -C := skew_compression A hA U
  have hcol0 (i : Fin (n+2)) : C i 0 = if i=1 then -s else 0 := by
    have h := congrArg U.transpose.mulVec h0
    rw [Matrix.mulVec_smul] at h
    have hu (j : Fin (n+2)) : U.transpose.mulVec (fun i => U i j) = Pi.single j 1 := by
      funext i
      have hh := congrFun (congrFun hU i) j
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hh
    rw [hu, Matrix.mulVec_mulVec] at h
    have hh := congrFun h i
    change C i 0 = _ at hh
    simpa [Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] using hh
  have hcol1 (i : Fin (n+2)) : C i 1 = if i=0 then s else 0 := by
    have h := congrArg U.transpose.mulVec h1
    rw [Matrix.mulVec_smul] at h
    have hu (j : Fin (n+2)) : U.transpose.mulVec (fun i => U i j) = Pi.single j 1 := by
      funext i
      have hh := congrFun (congrFun hU i) j
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hh
    rw [hu, Matrix.mulVec_mulVec] at h
    have hh := congrFun h i
    change C i 1 = _ at hh
    simpa [Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] using hh
  have hrow (i j : Fin (n+2)) : C i j = -C j i := by
    exact congrFun (congrFun hsk j) i
  have e0 : pairSplit n (Sum.inl 0) = 0 := by apply Fin.ext; simp [pairSplit]
  have e1 : pairSplit n (Sum.inl 1) = 1 := by apply Fin.ext; simp [pairSplit]
  have er0 (a : Fin n) : pairSplit n (Sum.inr a) ≠ 0 := by
    intro h; have hh := congrArg Fin.val h; simp [pairSplit] at hh
  have er1 (a : Fin n) : pairSplit n (Sum.inr a) ≠ 1 := by
    intro h; have hh := congrArg Fin.val h; simp [pairSplit] at hh
  ext a b
  change C (pairSplit n a) (pairSplit n b) = _
  cases a with
  | inl a =>
    fin_cases a
    · cases b with
      | inl b => fin_cases b <;> simp [e0,e1,hcol0,hcol1,er0,er1]
      | inr b =>
        rw [hrow]
        simp [e0,e1,hcol0,er0,er1]
    · cases b with
      | inl b => fin_cases b <;> simp [e0,e1,hcol0,hcol1,er0,er1]
      | inr b =>
        rw [hrow]
        simp [e0,e1,hcol1,er0,er1]
  | inr a =>
    cases b with
    | inl b => fin_cases b <;> simp [e0,e1,hcol0,hcol1,er0,er1]
    | inr b => rfl

end CyclicPoint.Layer8
