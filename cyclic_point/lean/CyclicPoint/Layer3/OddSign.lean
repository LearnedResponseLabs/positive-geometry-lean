/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Adjoin
import CyclicPoint.Layer3.RankOne
import CyclicPoint.Layer1.Projection
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma invariant_top_compound_rayleigh {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) (hInv : M*Q=Q*B) (hd : 0 ≤ B.det) :
    PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) M) B.det := by
  let C := Layer1.compound (r:=r) M
  have hdet : B.det ^ 2 = (Q.transpose*gram M*Q).det :=
    invariant_gram_det M Q B hQ.2.1 hInv
  constructor
  · refine ⟨pluckerOf Q, ?_, ?_⟩
    · rw [pg_norm_eq_dot, plucker_unit Q hQ.2.1]
    · rw [pg_quadratic_eq_dot, invariantPlucker M Q B hInv,
        dotProduct_smul, plucker_unit Q hQ.2.1, smul_eq_mul, mul_one]
  · intro x
    rw [pg_quadratic_eq_dot, pg_norm_eq_dot]
    have hn : 0 ≤ dotProduct x x := by
      rw [← pg_norm_eq_dot]
      exact PG.LinearAlgebra.normSq_nonneg x
    have hcs : (dotProduct x (C.mulVec x))^2 ≤
        dotProduct x x * dotProduct (C.mulVec x) (C.mulVec x) := by
      simpa only [dotProduct, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (C.mulVec x)
    have hnorm : dotProduct (C.mulVec x) (C.mulVec x) =
        dotProduct x ((Layer1.compound (gram M)).mulVec x) := by
      calc
        dotProduct (C.mulVec x) (C.mulVec x) =
            dotProduct (C.transpose.mulVec (C.mulVec x)) x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct x ((C.transpose*C).mulVec x) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec]
        _ = _ := by rw [← compound_transpose, ← compound_mul]; rfl
    have hb := compound_gram_top_bound M Q hQ x
    rw [← hdet, ← hnorm] at hb
    have hsq : (dotProduct x (C.mulVec x))^2 ≤ (B.det * dotProduct x x)^2 := by
      have hh := mul_le_mul_of_nonneg_left hb hn
      nlinarith
    have hnn := mul_nonneg hd hn
    change dotProduct x (C.mulVec x) ≤ B.det * dotProduct x x
    nlinarith

lemma gram_rankOne_lift {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (u : Fin n → ℝ) (hu : dotProduct u u = 1)
    (hMu : M.mulVec u = 0) (c : ℝ) :
    gram (M + c • Matrix.vecMulVec u u) = gram M + c^2 • Matrix.vecMulVec u u := by
  have hMo : M * Matrix.vecMulVec u u = 0 := by
    rw [Matrix.mul_vecMulVec, hMu]; simp
  have hoM : Matrix.vecMulVec u u * M = 0 := by
    have hh := congrArg Matrix.transpose hMo
    simpa [Matrix.transpose_mul, hM] using hh
  have hoo : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hu, one_smul]
  simp [gram, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hM, hMo, hoM,
    hoo, smul_smul, pow_two]

lemma headBlock_det {r : ℕ} (c : ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    (headBlock c B).det = c * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [headBlock, Matrix.submatrix]
  exact Or.inl rfl

lemma compound_adjoin_kernel {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) (hMu : M.mulVec u = 0) :
    (Layer1.compound M).mulVec (pluckerOf (adjoinColumn u Q)) = 0 := by
  rw [← plucker_mul]
  funext I
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro a
  change (∑ j, M (TP.index I a) j * u j) = 0
  exact congrFun hMu (TP.index I a)

lemma odd_compound_skew {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (hr : Odd r) :
    (Layer1.compound (r:=r) M).transpose = -Layer1.compound M := by
  rw [← compound_transpose, hM]
  ext I J
  change ((-M).submatrix (TP.index I) (TP.index J)).det = _
  have hh : (-M).submatrix (TP.index I) (TP.index J) = -(M.submatrix (TP.index I) (TP.index J)) := rfl
  rw [hh, Matrix.det_neg]
  simp [hr.neg_one_pow, Layer1.compound]

lemma skew_dot_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hM : M.transpose = -M) (x : ι → ℝ) : dotProduct x (M.mulVec x) = 0 := by
  have h : dotProduct x (M.mulVec x) = -dotProduct x (M.mulVec x) := by
    calc
      dotProduct x (M.mulVec x) = dotProduct (M.transpose.mulVec x) x := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = -dotProduct (M.mulVec x) x := by rw [hM, Matrix.neg_mulVec, neg_dotProduct]
      _ = -dotProduct x (M.mulVec x) := by rw [dotProduct_comm]
  linarith

lemma contracted_smul_vector {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (t : ℝ) :
    Layer1.contracted (k:=r) M (t • u) = t^2 • Layer1.contracted M u := by
  ext I J
  simp only [Matrix.smul_apply, Layer1.contracted, Layer1.cofactor, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma contracted_unit_top {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (u : Fin n → ℝ) (hu : dotProduct u u = 1)
    (hMu : M.mulVec u = 0) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) (hp : columnsPerp u Q)
    (hr : Even r) (hr0 : 0 < r) :
    PG.LinearAlgebra.RayleighMaximum (Layer1.contracted (k:=r) M u) (Q.transpose*M*Q).det ∧
    (Layer1.contracted M u).mulVec (pluckerOf (adjoinColumn u Q)) =
      (Q.transpose*M*Q).det • pluckerOf (adjoinColumn u Q) := by
  let B := Q.transpose*M*Q
  let F := adjoinColumn u Q
  let T := Layer1.contracted (k:=r) M u
  have hF : Orthonormal F := adjoin_orthonormal u Q hu hQ.2.1 hp
  have hAu : (gram M).mulVec u = 0 := by simp [gram, ← Matrix.mulVec_mulVec, hMu]
  obtain ⟨c,hc,htop⟩ := adjoin_top (gram M) u Q hu hAu hQ hp hr0
  let N := M+c • Matrix.vecMulVec u u
  have htop' : IsTopEigenspace (gram N) F := by
    rw [gram_rankOne_lift M hM u hu hMu c]; exact htop
  have hNu : N.mulVec u = c • u := by
    simp [N, Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, hu, hMu]
  have hNQ : N*Q = Q*B := by
    simp [N, Matrix.add_mul, Matrix.smul_mul, outer_mul_frame u Q hp,
      skew_top_invariant M hM Q hQ, B]
  have hInv : N*F = F*headBlock c B := adjoin_invariant N u Q c B hNu hNQ
  have hd : 0 ≤ B.det := skew_det_nonneg B (skew_compression M hM Q)
  have hRay := invariant_top_compound_rayleigh N F (headBlock c B) htop' hInv
    (by rw [headBlock_det]; exact mul_nonneg hc.le hd)
  rw [headBlock_det] at hRay
  have he : T.mulVec (pluckerOf F) = B.det • pluckerOf F := by
    have hh := invariantPlucker N F (headBlock c B) hInv
    rw [headBlock_det, compound_rankOne_update, Matrix.add_mulVec, Matrix.smul_mulVec,
      compound_adjoin_kernel M u Q hMu, zero_add] at hh
    ext I
    have hi := congrFun hh I
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact (mul_left_cancel₀ (ne_of_gt hc) (by simpa [mul_assoc] using hi))
  refine ⟨⟨?_, ?_⟩, he⟩
  · refine ⟨pluckerOf F, ?_, ?_⟩
    · rw [pg_norm_eq_dot, plucker_unit F hF]
    · rw [pg_quadratic_eq_dot, he, dotProduct_smul, plucker_unit F hF, smul_eq_mul, mul_one]
  · intro x
    have hh := hRay.2 x
    rw [pg_quadratic_eq_dot, compound_rankOne_update, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      skew_dot_zero _ (odd_compound_skew M hM hr.add_one) x, zero_add, smul_eq_mul] at hh
    rw [pg_quadratic_eq_dot]
    exact (mul_le_mul_iff_right₀ hc).mp (by simpa [mul_assoc] using hh)

lemma compressed_skew {n : ℕ} (s : Fin n → ℝ) :
    (compressed s).transpose = -compressed s := by
  have hp : (Layer1.projection s).transpose = Layer1.projection s := by
    ext i j
    simp [Layer1.projection, eq_comm, mul_comm]
  simp [compressed, Matrix.transpose_mul, hp, Layer2.weightedSkew, Matrix.mul_assoc]

lemma pg_quadratic_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    PG.LinearAlgebra.quadratic (t • A) x = t * PG.LinearAlgebra.quadratic A x := by
  simp only [pg_quadratic_eq_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem oddPositivity {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m+1 ≤ n) (Q : Matrix (Fin n) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram (compressed s)) Q) :
    columnsPerp s Q ∧ OneStrictSign (lineFrame s Q) := by
  have hp : columnsPerp s Q := oddColumnsPerp s Q hQ (by omega)
  have hs0 : s ≠ 0 := by
    intro hz
    have hh := hs ⟨0,by omega⟩
    simp [hz] at hh
  have hF : Orthonormal (lineFrame s Q) := lineFrame_orthonormal s hs0 Q hQ.2.1 hp
  refine ⟨hp, ?_⟩
  rcases lt_or_eq_of_le hn with hlt | heq
  · have hnpos : 0 < Layer1.normSq s := by
      change 0 < dotProduct s s
      rw [← pg_norm_eq_dot]
      exact PG.LinearAlgebra.normSq_pos s hs0
    have hroot : Real.sqrt (Layer1.normSq s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnpos)
    let u : Fin n → ℝ := fun i => s i / Real.sqrt (Layer1.normSq s)
    have hu : dotProduct u u = 1 := congrFun (congrFun hF 0) 0
    have hKu : (compressed s).mulVec u = 0 := by
      have he : u = (Real.sqrt (Layer1.normSq s))⁻¹ • s := by
        ext i; simp [u, div_eq_mul_inv, mul_comm]
      rw [he, Matrix.mulVec_smul, compressed_kills, smul_zero]
    have hpu : columnsPerp u Q := by
      intro j
      change (∑ i, (s i / Real.sqrt (Layer1.normSq s)) * Q i j) = 0
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
      rw [← Finset.sum_mul, hp j, zero_mul]
    have hback : Real.sqrt (Layer1.normSq s) • u = s := by
      ext i
      change Real.sqrt (Layer1.normSq s) * (s i / Real.sqrt (Layer1.normSq s)) = s i
      field_simp
    obtain ⟨hRay,hEig⟩ := contracted_unit_top (compressed s) (compressed_skew s) u hu hKu Q hQ hpu
      (⟨m,by omega⟩) (by omega)
    have hscale : Layer1.contracted (k:=2*m) (weightedSign s) s =
        Layer1.normSq s • Layer1.contracted (compressed s) u := by
      have hproj : Layer1.contracted (k:=2*m) (compressed s) s = Layer1.contracted (weightedSign s) s := by
        ext I J
        exact Layer1.contractedProjection _ _ I J
      rw [← hproj]
      calc
        _ = Layer1.contracted (compressed s) (Real.sqrt (Layer1.normSq s) • u) :=
          congrArg (Layer1.contracted (compressed s)) hback.symm
        _ = _ := by rw [contracted_smul_vector, Real.sq_sqrt hnpos.le]
    let L := (Q.transpose*compressed s*Q).det
    apply oddPositivity_of_topContracted s hs (⟨m,by omega⟩) hlt Q hF (Layer1.normSq s * L)
    · rw [hscale]
      constructor
      · obtain ⟨v,hv,hval⟩ := hRay.1
        refine ⟨v,hv,?_⟩
        rw [pg_quadratic_smul, hval]
      · intro x
        rw [pg_quadratic_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hRay.2 x) hnpos.le
    · intro I
      have hh := congrFun hEig I
      have he : (Layer1.contracted (k:=2*m) (weightedSign s) s).mulVec (pluckerOf (lineFrame s Q)) =
          (Layer1.normSq s * L) • pluckerOf (lineFrame s Q) := by
        rw [hscale, Matrix.smul_mulVec]
        change Layer1.normSq s • ((Layer1.contracted (compressed s) u).mulVec
          (pluckerOf (adjoinColumn u Q))) = _
        rw [hEig, smul_smul]
        rfl
      exact congrFun he I
  · subst n
    exact fullFrame_sign _ hF

end CyclicPoint.Layer3
