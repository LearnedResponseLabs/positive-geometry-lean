/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.EvenSign
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

def adjoinColumn {n r : ℕ} (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin (r+1)) ℝ := fun i => Fin.cons (u i) (Q i)
def headBlock {r : ℕ} (c : ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Fin.cons (Fin.cons c (fun _ => 0)) (fun a => Fin.cons 0 (D a))

lemma outer_mulVec {n : ℕ} (u x : Fin n → ℝ) :
    (Matrix.vecMulVec u u).mulVec x = dotProduct u x • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma outer_mul_frame {n r : ℕ} (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hp : columnsPerp u Q) : Matrix.vecMulVec u u * Q = 0 := by
  ext i j
  change (∑ k, (u i*u k)*Q k j) = 0
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hp j, mul_zero]

lemma adjoin_orthonormal {n r : ℕ} (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hu : dotProduct u u = 1) (hQ : Orthonormal Q) (hp : columnsPerp u Q) :
    Orthonormal (adjoinColumn u Q) := by
  unfold Orthonormal
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hu
  · exact hp j
  · change (∑ x, Q x i * u x) = 0
    simpa only [mul_comm] using hp i
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, adjoinColumn, Matrix.one_apply] using
      congrFun (congrFun hQ i) j

lemma adjoin_mulVec {n r : ℕ} (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (v : Fin (r+1) → ℝ) :
    (adjoinColumn u Q).mulVec v = v 0 • u + Q.mulVec (fun j => v j.succ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, adjoinColumn, Fin.sum_univ_succ, mul_comm]

lemma adjoin_invariant {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (c : ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (hu : A.mulVec u = c • u) (hQ : A*Q=Q*D) :
    A*adjoinColumn u Q = adjoinColumn u Q * headBlock c D := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, adjoinColumn, headBlock, Fin.sum_univ_succ, mul_comm] using congrFun hu i
  · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, adjoinColumn, headBlock, Fin.sum_univ_succ] using congrFun (congrFun hQ i) j

lemma headBlock_quadratic {r : ℕ} (c : ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (v : Fin (r+1) → ℝ) :
    quadratic (headBlock c D) v = c*(v 0*v 0) + quadratic D (fun j => v j.succ) := by
  simp only [quadratic, dotProduct, Matrix.mulVec, headBlock, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  ring

lemma adjoin_perp {n r : ℕ} (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) (hx : perpendicular (adjoinColumn u Q) x) :
    perpendicular Q x ∧ dotProduct u x = 0 := by
  constructor
  · rintro y ⟨v,rfl⟩
    apply hx
    refine ⟨Fin.cons 0 v, ?_⟩
    simp [adjoin_mulVec]
  · have hh := hx ((adjoinColumn u Q).mulVec (Pi.single 0 1)) ⟨_,rfl⟩
    have he : (adjoinColumn u Q).col 0 = u := by rfl
    rw [Matrix.mulVec_single_one, he, dotProduct_comm] at hh
    exact hh

lemma adjoin_top {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hu : dotProduct u u = 1) (hAu : A.mulVec u = 0)
    (hQ : IsTopEigenspace A Q) (hp : columnsPerp u Q) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ IsTopEigenspace (A + c^2 • Matrix.vecMulVec u u) (adjoinColumn u Q) := by
  classical
  letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨D,hD⟩ := hQ.2.2.1
  obtain ⟨a,hl,hupp⟩ := top_lower_value A Q hQ D hD
  let c := |a|+1
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : a ≤ c^2 := by
    have h := le_abs_self a
    have hn := abs_nonneg a
    dsimp [c]
    nlinarith
  let H := A + c^2 • Matrix.vecMulVec u u
  let F := adjoinColumn u Q
  have hF : Orthonormal F := adjoin_orthonormal u Q hu hQ.2.1 hp
  have hHu : H.mulVec u = c^2 • u := by
    simp [H, Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, hu, hAu]
  have hHQ : H*Q = Q*D := by
    simp [H, Matrix.add_mul, Matrix.smul_mul, outer_mul_frame u Q hp, hD]
  have hHF : H*F = F*headBlock (c^2) D := adjoin_invariant H u Q _ D hHu hHQ
  refine ⟨c,hc,?_,hF,⟨_,hHF⟩,?_⟩
  · change H.transpose=H
    simp [H, Matrix.transpose_add, Matrix.transpose_smul, hQ.1.eq, Matrix.transpose_vecMulVec]
  · intro y hy x hx hy0 hx0
    obtain ⟨hxQ,hxu⟩ := adjoin_perp u Q x hx
    have hqx : quadratic H x = quadratic A x := by
      simp [quadratic, H, Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, hxu]
    have hlow : a * dotProduct y y ≤ quadratic H y := by
      obtain ⟨v,rfl⟩ := hy
      rw [frame_dot F hF, frame_quadratic H F hF _ hHF, headBlock_quadratic]
      have hh := hl (fun j => v j.succ)
      have hnorm : dotProduct v v = v 0*v 0 + dotProduct (fun j : Fin r => v j.succ) (fun j : Fin r => v j.succ) :=
        Fin.sum_univ_succ _
      rw [hnorm]
      have hh' := mul_le_mul_of_nonneg_right hca (mul_self_nonneg (v 0))
      nlinarith
    have hupper : quadratic H x < a * dotProduct x x := by
      rw [hqx]; exact hupp x hxQ hx0
    have hny : 0 < dotProduct y y := by
      rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos y hy0
    have hnx : 0 ≤ dotProduct x x := by
      rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_nonneg x
    have h1 := mul_lt_mul_of_pos_right hupper hny
    have h2 := mul_le_mul_of_nonneg_right hlow hnx
    nlinarith

end CyclicPoint.Layer3
