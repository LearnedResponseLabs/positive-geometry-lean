/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.EvenSign
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma even_principal_positive {n r : ℕ} (hr : Even r) (hr0 : 0 < r)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (I : Bases n r) :
    0 < Layer1.compound (weightedSign s) I I := by
  classical
  rw [weightedSign, Layer1.diagonalScaling]
  apply mul_pos (mul_pos (Layer1.scalePositive s hs I) (Layer1.scalePositive s hs I))
  let x : Fin r → ℤ := fun a => (TP.index I a).val
  let e : Fin r → Bool := fun _ => true
  have hx := Layer1.labelStrict I
  have ht := Layer1.perturbOrder x x hx hx e
  have he : ∀ q, Layer1.perturbed x x e q = 3*x q+1 := by
    intro q
    simp [Layer1.perturbed, e]
  have halt : Layer1.alternating (fun p => 3*x p) (Layer1.perturbed x x e) := by
    left
    intro p
    have hpred : ∀ q, Layer1.perturbed x x e q < 3*x p ↔ TP.index I q < TP.index I p := by
      intro q
      rw [he]
      dsimp [x]
      change _ ↔ (TP.index I q).val < (TP.index I p).val
      omega
    simp only [Layer1.belowCount, hpred]
    rw [Layer1.indexFilterCard I (fun j => j < TP.index I p), Layer1.indexPrefixCard]
  have hp : 0 < (Layer1.orderedSign (fun p => 3*x p) (Layer1.perturbed x x e)).det := by
    rw [Layer1.disjointEven _ _ ht.1 ht.2.1 ht.2.2.1 hr hr0, if_pos halt]
    positivity
  unfold Layer1.compound
  rw [Layer1.signCoordinate, Layer1.tieIdentity _ _ hx hx]
  unfold Layer1.tieAverage
  apply div_pos _ (by positivity)
  apply Finset.sum_pos'
  · intro f _
    have hf := Layer1.perturbOrder x x hx hx f
    exact Layer1.orderedEvenNonnegative _ _ hf.1 hf.2.1 hr
  · exact ⟨e,Finset.mem_univ e,hp⟩

lemma even_gram_compound_perron {n r : ℕ} (hr : Even r) (hr0 : 0 < r) (hrn : r < n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (L : ℝ) (v : Bases n r → ℝ), 0 < L ∧
      PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) (gram (weightedSign s))) L ∧
      PG.LinearAlgebra.Eigen (Layer1.compound (gram (weightedSign s))) L v ∧ v ≠ 0 ∧
      (∀ w, PG.LinearAlgebra.Eigen (Layer1.compound (gram (weightedSign s))) L w ↔
        ∃ c : ℝ, w = c • v) := by
  classical
  letI := Layer2.bases_nonempty hrn.le
  let C := Layer1.compound (r:=r) (weightedSign s)
  have hC : ∀ I J, 0 ≤ C I J := by
    intro I J
    dsimp [C]
    rw [weightedSign, Layer1.diagonalScaling]
    exact mul_nonneg (mul_nonneg (Layer1.scalePositive s hs I).le
      (Layer1.scalePositive s hs J).le) (Layer1.evenNonnegative hr I J)
  have hdiag : ∀ I, 0 < C I I := even_principal_positive hr hr0 s hs
  have he : ∀ I J, Layer1.exchange I J → 0 < C I J := by
    intro I J h
    dsimp [C]
    rw [weightedSign, Layer1.diagonalScaling]
    exact mul_pos (mul_pos (Layer1.scalePositive s hs I) (Layer1.scalePositive s hs J))
      (Layer1.strictEdge hr hr0 I J h)
  have hsym : C.IsSymm := by
    apply Matrix.IsSymm.ext
    intro I J
    exact Layer1.evenSymmetric _ (Layer2.weightedSkew s) hr J I
  have hsq : Layer1.compound (r:=r) (gram (weightedSign s)) = C*C := by
    rw [gram, compound_mul, compound_transpose, hsym.eq]
  have hn : PG.LinearAlgebra.Nonnegative (C*C) := by
    intro I J
    change 0 ≤ ∑ K, C I K * C K J
    exact Finset.sum_nonneg (fun K _ => mul_nonneg (hC I K) (hC K J))
  have hc : PG.LinearAlgebra.Connected (C*C) := by
    apply Layer2.connected_of_exchange _ hr0 hrn
    intro I J h
    exact lt_of_lt_of_le (mul_pos (hdiag I) (he I J h))
      (Finset.single_le_sum (fun K _ => mul_nonneg (hC I K) (hC K J)) (Finset.mem_univ I))
  have hss : (C*C).IsSymm := by
    change (C*C).transpose = C*C
    simp [Matrix.transpose_mul, hsym.eq]
  obtain ⟨L,v,hL,hv,hvn,hev,hline,_⟩ := PG.LinearAlgebra.symmetricPerron (C*C) hss hn hc
  have hpos : 0 < L := by
    let I : Bases n r := Classical.arbitrary _
    have hh := hL.2 (Pi.single I 1)
    rw [pg_quadratic_eq_dot, pg_norm_eq_dot] at hh
    simp only [single_one_dotProduct, Matrix.mulVec_single_one, Pi.single_eq_same,
      Matrix.col_apply, mul_one] at hh
    have hp : 0 < (C*C) I I := lt_of_lt_of_le (mul_pos (hdiag I) (hdiag I))
      (Finset.single_le_sum (fun K _ => mul_nonneg (hC I K) (hC K I)) (Finset.mem_univ I))
    exact hp.trans_le hh
  rw [hsq]
  refine ⟨L,v,hpos,hL,hev,?_,hline⟩
  intro hz
  have hh := congrArg PG.LinearAlgebra.normSq hz
  rw [hvn] at hh
  simp [PG.LinearAlgebra.normSq] at hh

lemma coordinate_top {n r : ℕ} (d : Fin n → ℝ) (I : Bases n r)
    (horder : ∀ i ∈ I.1, ∀ j ∉ I.1, d j < d i) :
    IsTopEigenspace (Matrix.diagonal d)
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (TP.index I)) := by
  classical
  let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (TP.index I)
  have hinj : Function.Injective (TP.index I) := (I.1.orderEmbOfFin I.2).injective
  have hcol : ∀ a, E.mulVec (Pi.single a 1) = Pi.single (TP.index I a) 1 := by
    intro a
    ext i
    simp [E, Matrix.mulVec_single_one, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.col_apply, Pi.single_apply, eq_comm]
  refine ⟨Matrix.isSymm_diagonal d, ?_, ?_, ?_⟩
  · change E.transpose * E = 1
    ext a b
    simp [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, hinj.eq_iff]
  · refine ⟨Matrix.diagonal (fun a => d (TP.index I a)), ?_⟩
    ext i a
    simp [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
      Matrix.one_apply]
    split_ifs <;> simp_all
  · intro y hy x hx hy0 hx0
    have hxs : ∀ i ∈ I.1, x i = 0 := by
      intro i hi
      obtain ⟨a,ha⟩ := (I.1.orderIsoOfFin I.2).surjective ⟨i,hi⟩
      have ha' : TP.index I a = i := congrArg Subtype.val ha
      have hh := hx (E.mulVec (Pi.single a 1)) ⟨_,rfl⟩
      rw [hcol, dotProduct_single_one, ha'] at hh
      exact hh
    have hys : ∀ i ∉ I.1, y i = 0 := by
      intro i hi
      obtain ⟨v,rfl⟩ := hy
      change ∑ a, E i a * v a = 0
      apply Finset.sum_eq_zero
      intro a _
      have hne : i ≠ TP.index I a := by
        intro he
        exact hi (he ▸ (I.1.orderIsoOfFin I.2 a).property)
      simp [E, Matrix.submatrix_apply, Matrix.one_apply, hne]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy0
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx0
    have hi' : i ∈ I.1 := by
      by_contra hh
      exact hi (hys i hh)
    have hj' : j ∉ I.1 := fun hh => hj (hxs j hh)
    have hterm : ∀ a b, 0 ≤ (d a-d b) * (y a*y a) * (x b*x b) := by
      intro a b
      by_cases ha : a ∈ I.1
      · by_cases hb : b ∈ I.1
        · simp [hxs b hb]
        · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (horder a ha b hb).le)
            (mul_self_nonneg _)) (mul_self_nonneg _)
      · simp [hys a ha]
    have hp : 0 < ∑ a, ∑ b, (d a-d b) * (y a*y a) * (x b*x b) := by
      apply Finset.sum_pos'
      · intro a _; exact Finset.sum_nonneg (fun b _ => hterm a b)
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro b _; exact hterm i b
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          exact mul_pos (mul_pos (sub_pos.mpr (horder i hi' j hj'))
            (mul_self_pos.mpr hi)) (mul_self_pos.mpr hj)
    have he : (∑ a, ∑ b, (d a-d b) * (y a*y a) * (x b*x b)) =
        quadratic (Matrix.diagonal d) y * dotProduct x x -
        quadratic (Matrix.diagonal d) x * dotProduct y y := by
      simp only [quadratic, dotProduct, Matrix.mulVec_diagonal]
      calc
        _ = ∑ a, (((d a * (y a*y a)) * ∑ b, x b*x b) -
            ((y a*y a) * ∑ b, d b*(x b*x b))) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          congr 1 <;> simp only [← mul_assoc, mul_comm, mul_left_comm, mul_assoc]
    rw [he] at hp
    linarith

lemma compound_simple_max_subset {n r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) (d : Fin n → ℝ)
    (hdiag : U.transpose*A*U = Matrix.diagonal d)
    (L : ℝ) (v : Bases n r → ℝ)
    (hL : PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) A) L)
    (hev : PG.LinearAlgebra.Eigen (Layer1.compound A) L v) (hv : v ≠ 0)
    (hline : ∀ w, PG.LinearAlgebra.Eigen (Layer1.compound A) L w ↔ ∃ c : ℝ, w = c • v) :
    ∃ I : Bases n r, ∀ J : Bases n r, J ≠ I →
      (∏ a, d (TP.index J a)) < ∏ a, d (TP.index I a) := by
  classical
  let H := Layer1.compound (r:=r) A
  let V := Layer1.compound (r:=r) U
  let D := Matrix.diagonal (fun I : Bases n r => ∏ a, d (TP.index I a))
  have hV : V.transpose*V = 1 := compound_orthogonal U hU
  have hVt : V*V.transpose = 1 := mul_eq_one_comm.mp hV
  have hD : V.transpose*H*V = D := by
    rw [← compound_transpose, ← compound_mul, ← compound_mul, hdiag, compound_diagonal]
  have hHV : H*V = V*D := by
    rw [← hD]
    simp only [← Matrix.mul_assoc, hVt, Matrix.one_mul]
  have hVT : V.transpose*H = D*V.transpose := by
    rw [← hD]
    simp only [Matrix.mul_assoc, hVt, Matrix.mul_one]
  let z := V.transpose.mulVec v
  have hz : z ≠ 0 := by
    intro hh
    have h := congrArg V.mulVec hh
    apply hv
    simpa [z, Matrix.mulVec_mulVec, hVt] using h
  have hez : D.mulVec z = L • z := by
    have hh := congrArg V.transpose.mulVec (show H.mulVec v = L • v from funext hev)
    rw [Matrix.mulVec_mulVec, hVT, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hh
    exact hh
  obtain ⟨I,hI⟩ := Function.ne_iff.mp hz
  have hIL : (∏ a, d (TP.index I a)) = L := by
    have hh := congrFun hez I
    have hh' : (∏ a, d (TP.index I a))*z I = L*z I := by
      simpa only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using hh
    exact mul_right_cancel₀ hI hh'
  refine ⟨I, ?_⟩
  intro J hJI
  rw [hIL]
  have hle : (∏ a, d (TP.index J a)) ≤ L := by
    have hh := hL.2 (V.mulVec (Pi.single J 1))
    rw [pg_quadratic_eq_dot, pg_norm_eq_dot, orthogonal_norm V hV,
      ← conjugate_quadratic, hD] at hh
    simpa only [D, single_one_dotProduct, Matrix.mulVec_diagonal, Pi.single_eq_same,
      mul_one] using hh
  apply lt_of_le_of_ne hle
  intro heq
  have hjd : D.mulVec (Pi.single J 1) = L • Pi.single J 1 := by
    ext K
    simp [D, Matrix.diagonal_mulVec_single, Pi.single_apply, Pi.smul_apply, heq]
  have hew : H.mulVec (V.mulVec (Pi.single J 1)) = L • V.mulVec (Pi.single J 1) := by
    rw [Matrix.mulVec_mulVec, hHV, ← Matrix.mulVec_mulVec, hjd, Matrix.mulVec_smul]
  obtain ⟨c,hc⟩ := (hline (V.mulVec (Pi.single J 1))).mp (fun K => congrFun hew K)
  have hh := congrArg V.transpose.mulVec hc
  rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_smul] at hh
  have hi := congrFun hh I
  have hi' : 0 = c*z I := by simpa [Pi.single_apply, hJI] using hi
  have hc0 : c = 0 := (mul_eq_zero.mp hi'.symm).resolve_right hI
  have hj := congrFun hh J
  simp [hc0] at hj

lemma unique_product_order {n r : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (I : Bases n r)
    (hmax : ∀ J : Bases n r, J ≠ I →
      (∏ a, d (TP.index J a)) < ∏ a, d (TP.index I a)) :
    ∀ i ∈ I.1, ∀ j ∉ I.1, d j < d i := by
  classical
  intro i hi j hj
  have hji : j ≠ i := by intro h; exact hj (h ▸ hi)
  have hje : j ∉ I.1.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  let J : Bases n r := ⟨insert j (I.1.erase i), by
    rw [Finset.card_insert_of_notMem hje, Finset.card_erase_of_mem hi, I.2]
    have hp : 0 < r := by rw [← I.2]; exact Finset.card_pos.mpr ⟨i,hi⟩
    omega⟩
  have hne : J ≠ I := by
    intro h
    have hh : j ∈ J.1 := Finset.mem_insert_self _ _
    rw [h] at hh
    exact hj hh
  have hh := hmax J hne
  rw [subset_product_index, subset_product_index] at hh
  change (∏ a ∈ insert j (I.1.erase i), d a) < ∏ a ∈ I.1, d a at hh
  rw [Finset.prod_insert hje, ← Finset.mul_prod_erase I.1 d hi] at hh
  have hp : 0 ≤ ∏ a ∈ I.1.erase i, d a := Finset.prod_nonneg (fun a _ => hd a)
  by_contra h
  have hm := mul_le_mul_of_nonneg_right (le_of_not_gt h) hp
  exact (not_lt_of_ge hm) hh

theorem evenExistence {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin (2*m)) ℝ, IsTopEigenspace (gram (weightedSign s)) Q := by
  have hsym : (gram (weightedSign s)).IsSymm := by
    simp [gram, Matrix.IsSymm, Matrix.transpose_mul]
  rcases lt_or_eq_of_le hn with hlt | heq
  · obtain ⟨L,v,_,hL,hev,hv,hline⟩ :=
      even_gram_compound_perron (⟨m,by omega⟩) (by omega) hlt s hs
    have hA : (gram (weightedSign s)).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let d := hA.eigenvalues
    have hstar : (star hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = U.transpose := by
      simp [U, Matrix.star_eq_conjTranspose]
    have hU : Orthonormal U := by
      have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rw [hstar] at h
      exact h
    have hUt : U*U.transpose = 1 := mul_eq_one_comm.mp hU
    have hdiag : U.transpose * gram (weightedSign s) * U = Matrix.diagonal d := by
      have h := hA.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [Unitary.conjStarAlgAut_star_apply, hstar, Function.comp_def,
        RCLike.ofReal_real_eq_id, id_eq] using h
    have hd : ∀ i, 0 ≤ d i := by
      intro i
      have h := PG.LinearAlgebra.normSq_nonneg ((weightedSign s).mulVec (U.mulVec (Pi.single i 1)))
      rw [← dot_self_eq_pg, ← gram_quadratic, quadratic,
        ← conjugate_quadratic, hdiag] at h
      simpa [Matrix.mulVec_diagonal, single_one_dotProduct] using h
    obtain ⟨I,hmax⟩ := compound_simple_max_subset _ U hU d hdiag L v hL hev hv hline
    let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (TP.index I)
    have hE := coordinate_top d I (unique_product_order d hd I hmax)
    have ht := top_conjugate (Matrix.diagonal d) U.transpose (by
      change U.transpose.transpose * U.transpose = 1
      simpa using hUt) E hE
    have hback : U * Matrix.diagonal d * U.transpose = gram (weightedSign s) := by
      rw [← hdiag]
      calc
        _ = (U*U.transpose)*gram (weightedSign s)*(U*U.transpose) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUt]; simp
    refine ⟨U*E, ?_⟩
    simpa only [Matrix.transpose_transpose, hback] using ht
  · subst n
    exact ⟨1, fullFrame_top _ hsym⟩

end CyclicPoint.Layer3
