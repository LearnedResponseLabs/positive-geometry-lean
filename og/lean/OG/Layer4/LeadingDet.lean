/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.PairIndex
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

def canonicalMatrix {N : ℕ} : Matrix (GridMove N) (GridMove N) ℤ := fun r m => pathMatrix (moveRow r) m

def rowIndexEquiv (N : ℕ) (hN : 3 ≤ N) : GridMove N ≃ Fin (N.choose 2) :=
  (moveRowEquiv N).trans (pairIndexEquiv N hN).symm

lemma leading_canonical (N : ℕ) (hN : 3 ≤ N) :
    (leadingMatrix N).submatrix (rowIndexEquiv N hN) (moveIndexEquiv N hN)=canonicalMatrix := by
  ext r m
  have hr : pairIndexEquiv N hN (rowIndexEquiv N hN r)=moveRow r := (pairIndexEquiv N hN).apply_symm_apply _
  have hc : (moveIndexEquiv N hN m).val+1=movePos m := moveEdge_pos hN m
  simpa only [leadingMatrix,Matrix.submatrix_apply,Matrix.of_apply,pairIndex_getD N hN,hr,hc,canonicalMatrix] using
    pathMatrix_mem hN (moveRow r) m

lemma canonical_column (N : ℕ) :
    (@canonicalMatrix N)*(rowChange spikeCoeff spikePred).transpose=levelIncidence := by
  ext r m
  rw [mul_rowChange_transpose]
  exact (pathMatrix_column (moveRow r) m).trans (levelPath_incidence r m)

lemma canonical_det_abs (N : ℕ) (hN : 3 ≤ N) : |(@canonicalMatrix N).det|=2^vCount N := by
  have hc := congrArg Matrix.det (canonical_column N)
  rw [Matrix.det_mul,Matrix.det_transpose,
    det_rowChange (@spikeCoeff N) spikePred movePos (movePos_injective hN) spikePred_rank,mul_one] at hc
  rw [hc]
  exact level_det_abs hN

lemma leading_matrix_det_candidate (N : ℕ) (hN : 3 ≤ N) : |(leadingMatrix N).det|=2^vCount N := by
  have hh := Matrix.abs_det_submatrix_equiv_equiv (rowIndexEquiv N hN) (moveIndexEquiv N hN) (leadingMatrix N)
  rw [leading_canonical N hN] at hh
  rw [← hh]
  exact canonical_det_abs N hN

end OG.L4
