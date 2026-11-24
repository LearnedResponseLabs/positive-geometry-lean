/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.EvenExist
import CyclicPoint.Layer3.OddSign
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma compound_contracted_annihilate {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (hu : A.mulVec u = 0) :
    Layer1.compound (r:=r+1) A * Layer1.contracted (k:=r) A u = 0 := by
  have hao : A*Matrix.vecMulVec u u = 0 := by rw [Matrix.mul_vecMulVec, hu]; simp
  have hupdate : Layer1.compound (r:=r+1) (A+Matrix.vecMulVec u u) =
      Layer1.compound A+Layer1.contracted A u := by
    simpa using compound_rankOne_update (k:=r) A u 1
  have hh : Layer1.compound (r:=r+1) A *
      (Layer1.compound A+Layer1.contracted A u) = Layer1.compound A*Layer1.compound A := by
    rw [← hupdate, ← compound_mul, Matrix.mul_add, hao, add_zero, compound_mul]
  rw [Matrix.mul_add] at hh
  exact add_left_cancel (hh.trans (add_zero _).symm)

lemma contracted_gram_unit {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (u : Fin n → ℝ) (hu : dotProduct u u = 1)
    (hMu : M.mulVec u = 0) (hr : Even r) :
    Layer1.contracted (k:=r) (gram M) u =
      Layer1.contracted (k:=r) M u * Layer1.contracted M u := by
  let C := Layer1.compound (r:=r+1) M
  let T := Layer1.contracted (k:=r) M u
  have hCs : C.transpose = -C := odd_compound_skew M hM hr.add_one
  have hTs : T.transpose = T := (Layer2.oddContractedSymmetric M hM hr u).eq
  have hCT : C*T=0 := compound_contracted_annihilate M u hMu
  have hTC : T*C=0 := by
    have hh := congrArg Matrix.transpose hCT
    simpa [Matrix.transpose_mul, hCs, hTs] using hh
  have hupdate : Layer1.compound (r:=r+1) (M+Matrix.vecMulVec u u) = C+T := by
    simpa [C,T] using compound_rankOne_update (k:=r) M u 1
  have hh : Layer1.compound (r:=r+1) (gram M) + Layer1.contracted (gram M) u =
      (C+T).transpose*(C+T) := by
    calc
      _ = Layer1.compound (r:=r+1) (gram M+Matrix.vecMulVec u u) := by
        simpa using (compound_rankOne_update (k:=r) (gram M) u 1).symm
      _ = Layer1.compound (r:=r+1) (gram (M+Matrix.vecMulVec u u)) := by
        congr 1
        simpa using (gram_rankOne_lift M hM u hu hMu 1).symm
      _ = _ := by rw [gram, compound_mul, compound_transpose, hupdate]
  have hCA : Layer1.compound (r:=r+1) (gram M) = -(C*C) := by
    rw [gram, compound_mul, compound_transpose, hCs, Matrix.neg_mul]
  rw [hCA, Matrix.transpose_add, hCs, hTs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.neg_mul, Matrix.neg_mul, hCT, hTC, neg_zero, add_zero, zero_add] at hh
  exact add_left_cancel hh

lemma dominant_disjoint_sum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (C S : Matrix ι ι ℝ) (hC : C.IsSymm) (hS : S.IsSymm) (hCS : C*S=0)
    (R L : ℝ) (hR : PG.LinearAlgebra.RayleighMaximum C R)
    (hL : PG.LinearAlgebra.RayleighMaximum S L) (hLp : 0 < L)
    (v : ι → ℝ) (hv : PG.LinearAlgebra.Eigen S L v) (hvn : PG.LinearAlgebra.normSq v = 1)
    (hline : ∀ w, PG.LinearAlgebra.Eigen S L w ↔ ∃ c : ℝ, w = c • v)
    (t : ℝ) (ht : 0 < t) (hdom : R < t*L) :
    PG.LinearAlgebra.RayleighMaximum (C+t • S) (t*L) ∧
    PG.LinearAlgebra.Eigen (C+t • S) (t*L) v ∧
    (∀ w, PG.LinearAlgebra.Eigen (C+t • S) (t*L) w ↔ ∃ c : ℝ, w = c • v) := by
  have hz : ∀ w a, PG.LinearAlgebra.Eigen S a w → a ≠ 0 → C.mulVec w = 0 := by
    intro w a hw ha
    have hh := congrArg C.mulVec (show S.mulVec w = a • w from funext hw)
    rw [Matrix.mulVec_mulVec, hCS, Matrix.zero_mulVec, Matrix.mulVec_smul] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left ha
  have hCv : C.mulVec v = 0 := hz v L hv (ne_of_gt hLp)
  have hev : PG.LinearAlgebra.Eigen (C+t • S) (t*L) v := by
    have he : (C+t • S).mulVec v = (t*L) • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hCv, zero_add,
        show S.mulVec v = L • v from funext hv, smul_smul]
    exact fun i => congrFun he i
  have hsym : (C+t • S).IsSymm := by
    change (C+t • S).transpose = C+t • S
    simp [Matrix.transpose_add, Matrix.transpose_smul, hC.eq, hS.eq]
  have heig : ∀ w a, PG.LinearAlgebra.Eigen (C+t • S) a w → R < a →
      C.mulVec w = 0 := by
    intro w a hw ha
    have hh := congrArg C.mulVec (show (C+t • S).mulVec w = a • w from funext hw)
    have heC : C.mulVec (C.mulVec w) = a • C.mulVec w := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hCS] using hh
    by_contra hn
    have hquad := PG.LinearAlgebra.quadratic_eigen C a (C.mulVec w) (fun i => congrFun heC i)
    have hb := hR.2 (C.mulVec w)
    rw [hquad] at hb
    have hnorm := PG.LinearAlgebra.normSq_pos (C.mulVec w) hn
    nlinarith
  have htoS : ∀ w a, PG.LinearAlgebra.Eigen (C+t • S) a w → C.mulVec w = 0 →
      t * PG.LinearAlgebra.quadratic S w = a * PG.LinearAlgebra.normSq w := by
    intro w a hw hcw
    have hh := PG.LinearAlgebra.quadratic_eigen (C+t • S) a w hw
    simpa [pg_quadratic_eq_dot, Matrix.add_mulVec, Matrix.smul_mulVec, hcw,
      dotProduct_smul, smul_eq_mul] using hh
  obtain ⟨a,ha⟩ := PG.LinearAlgebra.rayleighMaximum (C+t • S) hsym
  have hle : t*L ≤ a := by
    have hh := ha.2 v
    rw [PG.LinearAlgebra.quadratic_eigen _ _ _ hev, hvn, mul_one, mul_one] at hh
    exact hh
  obtain ⟨w,hwn,hwq⟩ := ha.1
  have hw : PG.LinearAlgebra.Eigen (C+t • S) a w :=
    (PG.LinearAlgebra.rayleighEquality _ hsym a ha w).mp (by rw [hwn,mul_one,hwq])
  have hcw := heig w a hw (hdom.trans_le hle)
  have hh := htoS w a hw hcw
  have hb := mul_le_mul_of_nonneg_left (hL.2 w) ht.le
  rw [hwn,mul_one] at hh hb
  have heq : a=t*L := by linarith
  rw [heq] at ha
  refine ⟨ha,hev,?_⟩
  intro w
  constructor
  · intro hw
    have hcw := heig w (t*L) hw hdom
    apply (hline w).mp
    intro i
    have hh := congrFun (show (C+t • S).mulVec w = (t*L) • w from funext hw) i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hcw, zero_add,
      Pi.smul_apply, smul_eq_mul] at hh
    change S.mulVec w i = L * w i
    exact mul_left_cancel₀ (ne_of_gt ht) (by simpa only [mul_assoc] using hh)
  · rintro ⟨c,rfl⟩
    exact PG.LinearAlgebra.eigen_smul _ _ v hev c

lemma square_perron {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hs : T.IsSymm) (hn : PG.LinearAlgebra.Nonnegative T)
    (hc : PG.LinearAlgebra.Connected T) (hd : ∀ i, 0 < T i i) :
    ∃ L v, 0 < L ∧ PG.LinearAlgebra.RayleighMaximum (T*T) L ∧
      PG.LinearAlgebra.Eigen (T*T) L v ∧ PG.LinearAlgebra.normSq v = 1 ∧
      (∀ w, PG.LinearAlgebra.Eigen (T*T) L w ↔ ∃ c : ℝ, w = c • v) := by
  have hnn : PG.LinearAlgebra.Nonnegative (T*T) := by
    intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hn i k) (hn k j))
  have hcc : PG.LinearAlgebra.Connected (T*T) := by
    intro i j
    apply Relation.ReflTransGen.mono (r:=PG.LinearAlgebra.adjacency T) _ i j (hc i j)
    intro a b hab
    exact ⟨hab.1, lt_of_lt_of_le (mul_pos (hd a) hab.2)
      (Finset.single_le_sum (fun k _ => mul_nonneg (hn a k) (hn k b)) (Finset.mem_univ a))⟩
  have hss : (T*T).IsSymm := by
    change (T*T).transpose=T*T
    simp [Matrix.transpose_mul, hs.eq]
  obtain ⟨L,v,hL,hv,hvn,hev,hline,_⟩ := PG.LinearAlgebra.symmetricPerron _ hss hnn hcc
  refine ⟨L,v,?_,hL,hev,hvn,hline⟩
  let i : ι := Classical.arbitrary _
  have hh := hL.2 (Pi.single i 1)
  rw [pg_quadratic_eq_dot, pg_norm_eq_dot] at hh
  simp only [single_one_dotProduct, Matrix.mulVec_single_one, Pi.single_eq_same,
    Matrix.col_apply, mul_one] at hh
  exact (lt_of_lt_of_le (mul_pos (hd i) (hd i))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hn i k) (hn k i)) (Finset.mem_univ i))).trans_le hh

lemma unit_top_lift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (u : Fin n → ℝ) (hu : dotProduct u u = 1) (hAu : A.mulVec u = 0)
    (R t : ℝ) (hR : PG.LinearAlgebra.RayleighMaximum A R) (ht : R < t) :
    IsTopEigenspace (A+t • Matrix.vecMulVec u u) (fun i (_ : Fin 1) => u i) := by
  classical
  let U : Matrix (Fin n) (Fin 1) ℝ := fun i _ => u i
  let H := A+t • Matrix.vecMulVec u u
  have hU : Orthonormal U := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i; subst j
    exact hu
  have hHu : H.mulVec u = t • u := by
    simp [H, Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, hu, hAu]
  have hInv : H*U=U*Matrix.diagonal (fun _ : Fin 1 => t) := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.mul_diagonal,
      Fin.sum_univ_one, mul_comm] using congrFun hHu i
  refine ⟨?_,hU,⟨_,hInv⟩,?_⟩
  · change H.transpose=H
    simp [H, Matrix.transpose_add, Matrix.transpose_smul, hA.eq]
  · intro y hy x hx hy0 hx0
    have hxu : dotProduct u x = 0 := by
      have hh := hx u ⟨fun _ => 1, by ext i; simp [U, Matrix.mulVec, dotProduct,Fin.sum_univ_one]⟩
      rwa [dotProduct_comm] at hh
    have hqx : quadratic H x ≤ R*dotProduct x x := by
      have hh := hR.2 x
      rw [pg_quadratic_eq_dot, pg_norm_eq_dot] at hh
      simpa [quadratic,H,Matrix.add_mulVec,Matrix.smul_mulVec,outer_mulVec,hxu] using hh
    have hqy : quadratic H y = t*dotProduct y y := by
      obtain ⟨v,rfl⟩ := hy
      rw [frame_dot U hU, frame_quadratic H U hU _ hInv]
      simp [quadratic,dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_one,mul_assoc,mul_comm,mul_left_comm]
    have hnx : 0 < dotProduct x x := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos x hx0
    have hny : 0 < dotProduct y y := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos y hy0
    rw [hqy]
    have hh := mul_lt_mul_of_pos_right (lt_of_le_of_lt hqx (mul_lt_mul_of_pos_right ht hnx)) hny
    nlinarith

lemma positive_compound_product {n r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) (d : Fin n → ℝ) (hdiag : U.transpose*A*U=Matrix.diagonal d)
    (L : ℝ) (hL : 0 < L) (v : Bases n r → ℝ) (hv : v ≠ 0)
    (he : PG.LinearAlgebra.Eigen (Layer1.compound A) L v) :
    ∃ I : Bases n r, 0 < ∏ a, d (TP.index I a) := by
  classical
  let V := Layer1.compound (r:=r) U
  have hV : V.transpose*V=1 := compound_orthogonal U hU
  have hVt : V*V.transpose=1 := mul_eq_one_comm.mp hV
  have hD : V.transpose*Layer1.compound A*V =
      Matrix.diagonal (fun I : Bases n r => ∏ a, d (TP.index I a)) := by
    rw [← compound_transpose, ← compound_mul, ← compound_mul, hdiag, compound_diagonal]
  have hz : V.transpose.mulVec v ≠ 0 := by
    intro hh
    apply hv
    have h := congrArg V.mulVec hh
    simpa [Matrix.mulVec_mulVec,hVt] using h
  obtain ⟨I,hI⟩ := Function.ne_iff.mp hz
  have hh := congrArg V.transpose.mulVec (show (Layer1.compound A).mulVec v=L • v from funext he)
  have hEq : (Matrix.diagonal (fun I : Bases n r => ∏ a, d (TP.index I a))).mulVec
      (V.transpose.mulVec v) = L • V.transpose.mulVec v := by
    rw [← hD]
    simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc,hVt,Matrix.mul_one,Matrix.mulVec_smul] using hh
  have hi := congrFun hEq I
  have hi' : (∏ a, d (TP.index I a)) = L := by
    apply mul_right_cancel₀ hI
    simpa only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using hi
  exact ⟨I,hi' ▸ hL⟩

lemma remove_lifted_direction {n r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hU : Orthonormal U) (u d : Fin n → ℝ)
    (hu : dotProduct u u = 1) (hAu : A.mulVec u = 0)
    (R t : ℝ) (hR : PG.LinearAlgebra.RayleighMaximum A R) (ht : R < t)
    (hdiag : U.transpose*(A+t • Matrix.vecMulVec u u)*U=Matrix.diagonal d)
    (hd : ∀ i, 0 ≤ d i) (I : Bases n (r+1))
    (hprod : 0 < ∏ a, d (TP.index I a))
    (horder : ∀ i ∈ I.1, ∀ j ∉ I.1, d j < d i) :
    ∃ Q : Matrix (Fin n) (Fin r) ℝ, IsTopEigenspace A Q := by
  classical
  let G : Matrix (Fin n) (Fin 1) ℝ := fun i _ => u i
  let W := U.transpose*G
  let w := U.transpose.mulVec u
  have hUt : U*U.transpose=1 := mul_eq_one_comm.mp hU
  have hW : IsTopEigenspace (Matrix.diagonal d) W := by
    have hh := top_conjugate (A+t • Matrix.vecMulVec u u) U hU G
      (unit_top_lift A hA u hu hAu R t hR ht)
    rwa [hdiag] at hh
  obtain ⟨I0,hI0⟩ := Function.ne_iff.mp (plucker_ne_zero W hW.2.1)
  obtain ⟨j0,hj0⟩ := Finset.card_eq_one.mp I0.2
  obtain ⟨hin,hout⟩ := diagonal_top_support d W hW I0 hI0
  have hmem : j0 ∈ I0.1 := by rw [hj0]; simp
  have hentry : ∀ j, W j 0 = w j := by intro j; rfl
  have hw0 : w j0 * w j0 = 1 := by
    have hh := congrFun (single_range_projection W hW.2.1 j0 (hin j0 hmem)) j0
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hentry, Pi.single_eq_same] using hh
  have hw0n : w j0 ≠ 0 := by intro h; rw [h] at hw0; norm_num at hw0
  have hwout : ∀ j, j ≠ j0 → w j = 0 := by
    intro j hj
    have hh := hout j (by simpa [hj0] using hj)
    exact (hentry j).symm.trans (congrFun hh 0)
  have hd0 : d j0=t := by
    have hHu : (A+t • Matrix.vecMulVec u u).mulVec u=t • u := by
      simp [Matrix.add_mulVec,Matrix.smul_mulVec,outer_mulVec,hu,hAu]
    have hUT : U.transpose*(A+t • Matrix.vecMulVec u u)=Matrix.diagonal d*U.transpose := by
      rw [← hdiag]
      simp only [Matrix.mul_assoc,hUt,Matrix.mul_one]
    have hh := congrArg U.transpose.mulVec hHu
    rw [Matrix.mulVec_mulVec,hUT,← Matrix.mulVec_mulVec,Matrix.mulVec_smul] at hh
    have hi := congrFun hh j0
    apply mul_right_cancel₀ hw0n
    simpa only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using hi
  have houter : U.transpose*Matrix.vecMulVec u u*U =
      Matrix.diagonal (fun i => if i=j0 then (1:ℝ) else 0) := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.mulVec_transpose]
    change Matrix.vecMulVec w w = _
    ext i j
    by_cases hi : i=j0 <;> by_cases hj : j=j0
    · subst i; subst j; simpa [Matrix.vecMulVec_apply] using hw0
    · subst i; simp [Matrix.vecMulVec_apply,hwout j hj,Matrix.diagonal_apply,Ne.symm hj]
    · subst j; simp [Matrix.vecMulVec_apply,hwout i hi,Matrix.diagonal_apply,hi]
    · simp [Matrix.vecMulVec_apply,hwout i hi,Matrix.diagonal_apply,hi]
  let e : Fin n → ℝ := fun i => if i=j0 then 0 else d i
  have hdiagA : U.transpose*A*U=Matrix.diagonal e := by
    have hh : U.transpose*A*U + t • (U.transpose*Matrix.vecMulVec u u*U)=Matrix.diagonal d := by
      simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] using hdiag
    rw [houter] at hh
    rw [eq_sub_of_add_eq hh]
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : i=j0
      · subst i; simp [e,hd0]
      · simp [e,hi]
    · simp [Matrix.diagonal_apply,hij,e]
  have hjI : j0 ∈ I.1 := by
    by_contra hh
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<I.1.card by rw [I.2]; omega)
    have hne : i ≠ j0 := by intro h; exact hh (h ▸ hi)
    have h1 := horder i hi j0 hh
    have h2 := diagonal_top_order d W hW I0 hI0 j0 hmem i (by simpa [hj0] using hne)
    exact lt_asymm h1 h2
  let J : Bases n r := ⟨I.1.erase j0, by rw [Finset.card_erase_of_mem hjI,I.2]; omega⟩
  have hselected : ∀ i ∈ I.1, 0 < d i := by
    rw [subset_product_index] at hprod
    intro i hi
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt hprod) i hi
    exact lt_of_le_of_ne (hd i) hne.symm
  have hJorder : ∀ i ∈ J.1, ∀ j ∉ J.1, e j < e i := by
    intro i hi j hj
    obtain ⟨hi0,hiI⟩ := Finset.mem_erase.mp hi
    by_cases hj0 : j=j0
    · subst j
      simpa [e,hi0] using hselected i hiI
    · have hjI' : j ∉ I.1 := fun hh => hj (Finset.mem_erase.mpr ⟨hj0,hh⟩)
      simpa [e,hi0,hj0] using horder i hiI j hjI'
  let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (TP.index J)
  have hE := coordinate_top e J hJorder
  have htop := top_conjugate (Matrix.diagonal e) U.transpose (by
    change U.transpose.transpose*U.transpose=1
    simpa using hUt) E hE
  have hback : U*Matrix.diagonal e*U.transpose=A := by
    rw [← hdiagA]
    calc
      _ = (U*U.transpose)*A*(U*U.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUt]; simp
  exact ⟨U*E, by simpa only [Matrix.transpose_transpose,hback] using htop⟩

lemma odd_principal_positive {n r : ℕ} (hr : Even r)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (I : Bases n (r+1)) :
    0 < Layer1.contracted (weightedSign s) s I I := by
  change 0 < Layer1.contracted (weightedSign s) (distinguished s) I I
  rw [Layer1.oddFactorization,← Layer1.starCompound]
  apply mul_pos (mul_pos (Layer1.scalePositive s hs I) (Layer1.scalePositive s hs I))
  have hh := even_principal_positive
    (show Even (r+1+1) by simpa [Nat.add_assoc] using hr.add (show Even 2 from ⟨1,rfl⟩))
    (by omega) (fun _ : Fin (n+1) => (1:ℝ)) (by intro i; norm_num) (Layer1.starSubset I)
  simpa [weightedSign] using hh

theorem oddExistence {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m+1 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin (2*m)) ℝ, IsTopEigenspace (gram (compressed s)) Q := by
  classical
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  letI := Layer2.bases_nonempty hn
  have hr : Even (2*m) := ⟨m,by omega⟩
  have hs0 : s ≠ 0 := by
    intro hz
    have hh := hs ⟨0,by omega⟩
    simp [hz] at hh
  have hnpos : 0 < Layer1.normSq s := by
    change 0 < dotProduct s s
    rw [← pg_norm_eq_dot]
    exact PG.LinearAlgebra.normSq_pos s hs0
  have hroot : Real.sqrt (Layer1.normSq s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnpos)
  let u : Fin n → ℝ := fun i => s i / Real.sqrt (Layer1.normSq s)
  have hu : dotProduct u u = 1 := by
    change (∑ i, (s i / Real.sqrt (Layer1.normSq s)) * (s i / Real.sqrt (Layer1.normSq s))) = 1
    simp_rw [div_mul_div_comm, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← pow_two, Real.sq_sqrt hnpos.le]
    exact mul_inv_cancel₀ (ne_of_gt hnpos)
  have hback : Real.sqrt (Layer1.normSq s) • u = s := by
    ext i
    change Real.sqrt (Layer1.normSq s) * (s i / Real.sqrt (Layer1.normSq s)) = s i
    field_simp
  let K := compressed s
  let A := gram K
  have hKu : K.mulVec u = 0 := by
    have he : u = (Real.sqrt (Layer1.normSq s))⁻¹ • s := by
      ext i; simp [u,div_eq_mul_inv,mul_comm]
    rw [he,Matrix.mulVec_smul,compressed_kills,smul_zero]
  have hAu : A.mulVec u = 0 := by simp [A,gram,← Matrix.mulVec_mulVec,hKu]
  have hA : A.IsSymm := by simp [A,gram,Matrix.IsSymm,Matrix.transpose_mul]
  let T := Layer1.contracted (k:=2*m) K u
  let S := Layer1.contracted (k:=2*m) A u
  let C := Layer1.compound (r:=2*m+1) A
  have hscale : Layer1.contracted (k:=2*m) (weightedSign s) s = Layer1.normSq s • T := by
    have hproj : Layer1.contracted (k:=2*m) K s = Layer1.contracted (weightedSign s) s := by
      ext I J; exact Layer1.contractedProjection _ _ I J
    rw [← hproj]
    calc
      _ = Layer1.contracted K (Real.sqrt (Layer1.normSq s) • u) :=
        congrArg (Layer1.contracted K) hback.symm
      _ = _ := by rw [contracted_smul_vector,Real.sq_sqrt hnpos.le]
  have hTs : T.IsSymm := Layer2.oddContractedSymmetric K (compressed_skew s) hr u
  have hTn : PG.LinearAlgebra.Nonnegative T := by
    intro I J
    have hh := Layer1.oddNonnegative hr s hs I J
    rw [hscale,Matrix.smul_apply,smul_eq_mul] at hh
    exact (mul_nonneg_iff_of_pos_left hnpos).mp hh
  have hTd : ∀ I, 0 < T I I := by
    intro I
    have hh := odd_principal_positive hr s hs I
    rw [hscale,Matrix.smul_apply,smul_eq_mul] at hh
    exact (mul_pos_iff_of_pos_left hnpos).mp hh
  have hTc : PG.LinearAlgebra.Connected T := by
    rcases lt_or_eq_of_le hn with hlt | heq
    · apply Layer2.connected_of_exchange _ (by omega) hlt
      intro I J h
      have hh := Layer1.oddStrictEdge hr s hs I J h
      rw [hscale,Matrix.smul_apply,smul_eq_mul] at hh
      exact (mul_pos_iff_of_pos_left hnpos).mp hh
    · intro I J
      have he := Layer1.endpointVertices I J (Or.inr heq)
      subst J
      exact Relation.ReflTransGen.refl
  have hS : S=T*T := contracted_gram_unit K (compressed_skew s) u hu hKu hr
  obtain ⟨L,v,hLp,hL,hev,hvn,hline⟩ := square_perron T hTs hTn hTc hTd
  rw [← hS] at hL hev hline
  have hSs : S.IsSymm := by
    rw [hS]
    change (T*T).transpose=T*T
    simp [Matrix.transpose_mul,hTs.eq]
  have hCs : C.IsSymm := by
    change C.transpose=C
    rw [← compound_transpose,hA.eq]
  have hCS : C*S=0 := compound_contracted_annihilate A u hAu
  obtain ⟨RA,hRA⟩ := PG.LinearAlgebra.rayleighMaximum A hA
  obtain ⟨RC,hRC⟩ := PG.LinearAlgebra.rayleighMaximum C hCs
  let t := |RA|+|RC|/L+2
  have ht : 0<t := by dsimp [t]; positivity
  have htA : RA<t := by
    have h1 := le_abs_self RA
    have h2 : 0 ≤ |RC|/L := div_nonneg (abs_nonneg _) hLp.le
    dsimp [t]; linarith
  have htC : RC<t*L := by
    have h1 := le_abs_self RC
    have h2 := abs_nonneg RA
    have h3 := div_mul_cancel₀ (abs RC) (ne_of_gt hLp)
    dsimp [t]; nlinarith
  obtain ⟨hSum,hSumE,hSumLine⟩ := dominant_disjoint_sum C S hCs hSs hCS RC L hRC hL hLp v hev hvn hline t ht htC
  let H := A+t • Matrix.vecMulVec u u
  have hComp : Layer1.compound (r:=2*m+1) H = C+t • S := compound_rankOne_update A u t
  rw [← hComp] at hSum hSumE hSumLine
  have hv0 : v ≠ 0 := by intro hz; simp [hz,PG.LinearAlgebra.normSq] at hvn
  have hH : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    change H.transpose=H
    simp [H,Matrix.transpose_add,Matrix.transpose_smul,hA.eq])
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)=U.transpose := by
    simp [U,Matrix.star_eq_conjTranspose]
  have hU : Orthonormal U := by
    have hh := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [hstar] at hh
    exact hh
  have hdiag : U.transpose*H*U=Matrix.diagonal d := by
    have hh := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply,hstar,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hh
  have hnonneg : ∀ x, 0 ≤ dotProduct x (H.mulVec x) := by
    intro x
    have ha : 0 ≤ quadratic A x := by
      rw [gram_quadratic,← pg_norm_eq_dot]
      exact PG.LinearAlgebra.normSq_nonneg _
    have hb : 0 ≤ t*(dotProduct u x)^2 := mul_nonneg ht.le (sq_nonneg _)
    simp only [H,Matrix.add_mulVec,Matrix.smul_mulVec,outer_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul]
    rw [dotProduct_comm x u]
    change 0 ≤ quadratic A x + t*(dotProduct u x * dotProduct u x)
    nlinarith
  have hd : ∀ i, 0≤d i := by
    intro i
    have hh := hnonneg (U.mulVec (Pi.single i 1))
    rw [← conjugate_quadratic,hdiag] at hh
    simpa [Matrix.mulVec_diagonal,single_one_dotProduct] using hh
  obtain ⟨I,hmax⟩ := compound_simple_max_subset H U hU d hdiag (t*L) v hSum hSumE hv0 hSumLine
  obtain ⟨J,hJ⟩ := positive_compound_product H U hU d hdiag (t*L) (mul_pos ht hLp) v hv0 hSumE
  have hprod : 0<∏ a,d (TP.index I a) := by
    by_cases hJI : J=I
    · simpa [hJI] using hJ
    · exact hJ.trans (hmax J hJI)
  exact remove_lifted_direction A U hA hU u d hu hAu RA t hRA htA hdiag hd I hprod
    (unique_product_order d hd I hmax)

end CyclicPoint.Layer3
