/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Algebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma quadratic_eq_pg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic A x = PG.LinearAlgebra.quadratic A x := by
  simp only [quadratic, PG.LinearAlgebra.quadratic, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma dot_self_eq_pg {n : ℕ} (x : Fin n → ℝ) :
    dotProduct x x = PG.LinearAlgebra.normSq x := by
  simp [dotProduct, PG.LinearAlgebra.normSq, pow_two]

lemma frame_dot {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (v w : Fin r → ℝ) :
    dotProduct (Q.mulVec v) (Q.mulVec w) = dotProduct v w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma compression_eq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q)
    (D : Matrix (Fin r) (Fin r) ℝ) (hInv : A*Q=Q*D) :
    D = Q.transpose * A * Q := by
  calc
    D = (Q.transpose * Q) * D := by rw [hQ, Matrix.one_mul]
    _ = Q.transpose * (A*Q) := by rw [hInv, Matrix.mul_assoc]
    _ = _ := (Matrix.mul_assoc _ _ _).symm

lemma compression_symmetric {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hA : A.IsSymm) :
    (Q.transpose * A * Q).IsSymm := by
  change (Q.transpose * A * Q).transpose = Q.transpose * A * Q
  simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]

lemma frame_quadratic {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q)
    (D : Matrix (Fin r) (Fin r) ℝ) (hInv : A*Q=Q*D) (v : Fin r → ℝ) :
    quadratic A (Q.mulVec v) = quadratic D v := by
  unfold quadratic
  rw [Matrix.mulVec_mulVec, hInv, ← Matrix.mulVec_mulVec, frame_dot Q hQ]

lemma quadratic_neg_matrix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    PG.LinearAlgebra.quadratic (-D) v = -PG.LinearAlgebra.quadratic D v := by
  simp [PG.LinearAlgebra.quadratic, Finset.sum_neg_distrib, neg_mul]

/-- A lower Rayleigh value attained in the frame; every perpendicular vector lies strictly below. -/
lemma top_lower_value {n r : ℕ} [Nonempty (Fin r)] (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (D : Matrix (Fin r) (Fin r) ℝ) (hInv : A*Q=Q*D) :
    ∃ a : ℝ, (∀ v, a * dotProduct v v ≤ quadratic D v) ∧
      (∀ x, perpendicular Q x → x ≠ 0 → quadratic A x < a * dotProduct x x) := by
  have hD : D.IsSymm := by
    rw [compression_eq A Q hQ.2.1 D hInv]
    exact compression_symmetric A Q hQ.1
  have hnD : (-D).IsSymm := hD.neg
  obtain ⟨L, ⟨⟨v, hv, he⟩, hb⟩⟩ := PG.LinearAlgebra.rayleighMaximum (-D) hnD
  have he' : quadratic D v = -L := by
    rw [quadratic_neg_matrix] at he
    rw [quadratic_eq_pg]
    linarith
  have hn : dotProduct (Q.mulVec v) (Q.mulVec v) = 1 := by
    rw [frame_dot Q hQ.2.1, dot_self_eq_pg, hv]
  have hne : Q.mulVec v ≠ 0 := by
    intro hh
    simp [hh] at hn
  refine ⟨-L, ?_, ?_⟩
  · intro w
    have h := hb w
    rw [quadratic_neg_matrix, ← quadratic_eq_pg, ← dot_self_eq_pg] at h
    linarith
  · intro x hx hx0
    have h := hQ.2.2.2 (Q.mulVec v) ⟨v, rfl⟩ x hx hne hx0
    rw [hn, mul_one, frame_quadratic A Q hQ.2.1 D hInv, he'] at h
    exact h

lemma projection_commutes {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q) :
    A * (Q * Q.transpose) = (Q * Q.transpose) * A := by
  obtain ⟨D, hInv⟩ := hQ.2.2.1
  have hD : D.IsSymm := by
    rw [compression_eq A Q hQ.2.1 D hInv]
    exact compression_symmetric A Q hQ.1
  have ht : Q.transpose * A = D * Q.transpose := by
    have ht := congrArg Matrix.transpose hInv
    simpa only [Matrix.transpose_mul, hQ.1.eq, hD.eq] using ht
  calc
    A * (Q * Q.transpose) = (A * Q) * Q.transpose := (Matrix.mul_assoc _ _ _).symm
    _ = (Q * D) * Q.transpose := by rw [hInv]
    _ = Q * (Q.transpose * A) := by rw [ht, Matrix.mul_assoc]
    _ = _ := (Matrix.mul_assoc _ _ _).symm

lemma perpendicular_of_transpose_zero {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) (hx : Q.transpose.mulVec x = 0) : perpendicular Q x := by
  rintro y ⟨v, rfl⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx, zero_dotProduct]

def frobenius {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  ∑ j, dotProduct (fun i => C i j) (fun i => C i j)

lemma frobenius_rows {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) :
    frobenius C = ∑ i, dotProduct (C i) (C i) := by
  exact Finset.sum_comm

lemma column_nonzero {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) (hC : C ≠ 0) :
    ∃ j, (fun i => C i j) ≠ 0 := by
  classical
  by_contra h
  simp only [not_exists, not_not] at h
  apply hC
  ext i j
  exact congrFun (h j) i

lemma intertwining_quadratic_sum {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin n) (Fin r) ℝ)
    (h : A*C=C*D) :
    (∑ j, quadratic A (fun i => C i j)) = ∑ i, quadratic D (C i) := by
  have he : ∀ j, A.mulVec (fun i => C i j) = fun i => (C*D) i j := by
    intro j
    funext i
    exact congrFun (congrFun h i) j
  simp only [quadratic]
  simp_rw [he]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A rectangular intertwiner cannot connect strictly separated Rayleigh ranges. -/
lemma separated_intertwiner_zero {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin n) (Fin r) ℝ) (a : ℝ)
    (h : A*C=C*D) (lower : ∀ v, a * dotProduct v v ≤ quadratic D v)
    (upper : ∀ j, (fun i => C i j) ≠ 0 →
      quadratic A (fun i => C i j) < a * dotProduct (fun i => C i j) (fun i => C i j)) :
    C = 0 := by
  classical
  by_contra hc
  obtain ⟨j, hj⟩ := column_nonzero C hc
  have hu : (∑ j, quadratic A (fun i => C i j)) < a * frobenius C := by
    rw [frobenius, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : (fun i => C i k) = 0
      · simp [hk, quadratic]
      · exact (upper k hk).le
    · exact ⟨j, Finset.mem_univ _, upper j hj⟩
  have hl : a * frobenius C ≤ ∑ i, quadratic D (C i) := by
    rw [frobenius_rows, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => lower (C i))
  rw [intertwining_quadratic_sum A D C h] at hu
  exact (not_lt_of_ge hl) hu

lemma commuting_preserves_top {n r : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (hB : A*B=B*A) : B*Q = Q*(Q.transpose*(B*Q)) := by
  classical
  by_cases hr : r = 0
  · subst r
    ext i j
    exact Fin.elim0 j
  letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  obtain ⟨D, hInv⟩ := hQ.2.2.1
  obtain ⟨a, lower, upper⟩ := top_lower_value A Q hQ D hInv
  let P := Q * Q.transpose
  let C := (1-P)*B*Q
  have hP : A*P=P*A := projection_commutes A Q hQ
  have hPc : A*(1-P)=(1-P)*A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP]
  have hQT : Q.transpose*(1-P)=0 := by
    simp [P, Matrix.mul_sub, ← Matrix.mul_assoc,
      show Q.transpose * Q = 1 from hQ.2.1]
  have hc : A*C=C*D := by
    calc
      A*C = (A*(1-P))*B*Q := by simp [C, Matrix.mul_assoc]
      _ = ((1-P)*A)*B*Q := by rw [hPc]
      _ = (1-P)*(A*B)*Q := by simp [Matrix.mul_assoc]
      _ = (1-P)*(B*A)*Q := by rw [hB]
      _ = (1-P)*B*(A*Q) := by simp [Matrix.mul_assoc]
      _ = (1-P)*B*(Q*D) := by rw [hInv]
      _ = C*D := by simp [C, Matrix.mul_assoc]
  have hz : Q.transpose*C=0 := by
    calc
      Q.transpose*C = (Q.transpose*(1-P))*B*Q := by simp [C, Matrix.mul_assoc]
      _ = 0 := by rw [hQT]; simp
  have hzero : C=0 := by
    apply separated_intertwiner_zero A D C a hc lower
    intro j hj
    apply upper _ _ hj
    apply perpendicular_of_transpose_zero
    funext k
    exact congrFun (congrFun hz k) j
  have hh : B*Q - Q*(Q.transpose*(B*Q))=0 := by
    simpa [C, P, Matrix.sub_mul, Matrix.mul_assoc] using hzero
  exact sub_eq_zero.mp hh

lemma frobenius_trace {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) :
    frobenius C = (C.transpose*C).trace := by
  rfl

lemma frobenius_eq_zero {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) :
    frobenius C = 0 ↔ C=0 := by
  constructor
  · intro h
    have hn : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ dotProduct (fun i => C i j) (fun i => C i j) := by
      intro j _
      rw [dot_self_eq_pg]
      exact PG.LinearAlgebra.normSq_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h
    ext i j
    exact congrFun (dotProduct_self_eq_zero.mp (hz j (Finset.mem_univ _))) i
  · rintro rfl
    simp [frobenius]

def frameResidual {n r : ℕ} (Q R : Matrix (Fin n) (Fin r) ℝ) :=
  Q - R*(R.transpose*Q)

lemma residual_gram {n r : ℕ} (Q R : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (hR : Orthonormal R) :
    (frameResidual Q R).transpose * frameResidual Q R =
      1 - (R.transpose*Q).transpose*(R.transpose*Q) := by
  have hr : R.transpose*(R*(R.transpose*Q))=R.transpose*Q := by
    rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  simp only [frameResidual, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc, hr]
  rw [hQ]
  abel

lemma residual_norm_equal {n r : ℕ} (Q R : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (hR : Orthonormal R) :
    frobenius (frameResidual Q R) = frobenius (frameResidual R Q) := by
  rw [frobenius_trace, frobenius_trace, residual_gram Q R hQ hR,
    residual_gram R Q hR hQ, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  have ht : (R.transpose*Q).transpose = Q.transpose*R := by simp
  rw [← ht, Matrix.transpose_transpose]
  exact Matrix.trace_mul_comm _ _

lemma residual_perp {n r : ℕ} (Q R : Matrix (Fin n) (Fin r) ℝ)
    (hR : Orthonormal R) (j : Fin r) :
    perpendicular R (fun i => frameResidual Q R i j) := by
  have hz : R.transpose * frameResidual Q R = 0 := by
    simp [frameResidual, Matrix.mul_sub, ← Matrix.mul_assoc,
      show R.transpose * R = 1 from hR]
  apply perpendicular_of_transpose_zero
  funext k
  exact congrFun (congrFun hz k) j

lemma residual_in_top {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q R : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (hR : IsTopEigenspace A R) (j : Fin r) :
    (fun i => frameResidual Q R i j) ∈ columnSpace Q := by
  have h := commuting_preserves_top A (R*R.transpose) Q hQ (projection_commutes A R hR)
  have hh : R*(R.transpose*Q) = Q*(Q.transpose*(R*(R.transpose*Q))) := by
    simpa only [Matrix.mul_assoc] using h
  have hr : frameResidual Q R = Q*(1-Q.transpose*(R*(R.transpose*Q))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← hh]
    rfl
  refine ⟨fun k => ((1-Q.transpose*(R*(R.transpose*Q))) : Matrix (Fin r) (Fin r) ℝ) k j, ?_⟩
  rw [hr]
  rfl

lemma space_subset_of_residual_zero {n r : ℕ} (Q R : Matrix (Fin n) (Fin r) ℝ)
    (h : frameResidual Q R = 0) : columnSpace Q ⊆ columnSpace R := by
  have hm : R*(R.transpose*Q)=Q := (sub_eq_zero.mp h).symm
  rintro x ⟨v, rfl⟩
  refine ⟨R.transpose.mulVec (Q.mulVec v), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hm]

theorem topEigenspace_unique {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q R : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (hR : IsTopEigenspace A R) : columnSpace Q = columnSpace R := by
  classical
  have hn := residual_norm_equal Q R hQ.2.1 hR.2.1
  have hy : frameResidual Q R = 0 := by
    by_contra hy
    have hx : frameResidual R Q ≠ 0 := by
      intro hx
      apply hy
      apply (frobenius_eq_zero _).mp
      rw [hn, (frobenius_eq_zero _).mpr hx]
    obtain ⟨i, hi⟩ := column_nonzero _ hy
    obtain ⟨j, hj⟩ := column_nonzero _ hx
    have h1 := hQ.2.2.2 _ (residual_in_top A Q R hQ hR i) _
      (residual_perp R Q hQ.2.1 j) hi hj
    have h2 := hR.2.2.2 _ (residual_in_top A R Q hR hQ j) _
      (residual_perp Q R hR.2.1 i) hj hi
    exact lt_asymm h1 h2
  have hx : frameResidual R Q = 0 := by
    apply (frobenius_eq_zero _).mp
    rw [← hn, (frobenius_eq_zero _).mpr hy]
  exact Set.Subset.antisymm (space_subset_of_residual_zero Q R hy)
    (space_subset_of_residual_zero R Q hx)

end CyclicPoint.Layer3
