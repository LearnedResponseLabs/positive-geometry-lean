/- SPDX-License-Identifier: Apache-2.0
   Sorted-minor sign transport for the frozen layer-1 identity. -/
import OG.PluckerRows
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix BigOperators
namespace OG.L1

/-- Inversion sign of an ordered column word. -/
def wordSign {k m : ℕ} (f : Fin k → Fin m) : ℤ :=
  ∏ j, ∏ i, if i < j then (if f i < f j then 1 else -1) else 1

theorem wordSign_snoc {k m : ℕ} (f : Fin k → Fin m) (a : Fin m) :
    wordSign (Fin.snoc f a) = wordSign f * ∏ i, (if f i < a then (1 : ℤ) else -1) := by
  simp [wordSign, Fin.prod_univ_castSucc, show ∀ x : Fin k, ¬ Fin.last k < x.castSucc by intro x; exact not_lt.mpr (Fin.le_last _)]

theorem wordSign_mono {k m : ℕ} (f : Fin k → Fin m) (hf : StrictMono f) :
    wordSign f = 1 := by
  apply Finset.prod_eq_one
  intro j _
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i < j
  · simp [h, hf h]
  · simp [h]

theorem det_word {R : Type*} [CommRing R] {k m : ℕ}
    (X : Matrix (Fin k) (Fin m) R) (f : Fin k → Fin m)
    (J : Finset (Fin m)) (hJ : J.card = k) (hf : Function.Injective f)
    (hr : Finset.univ.image f = J) :
    (X.submatrix id f).det = (wordSign f : R) * TP.maxMinor X J := by
  let e : Fin k ≃ J := Equiv.ofBijective (fun i => ⟨f i, by rw [← hr]; simp⟩) (by
    constructor
    · intro i j h
      exact hf (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Finset.univ.image f := by rw [hr]; exact x.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩)
  let σ : Equiv.Perm (Fin k) := e.trans (J.orderIsoOfFin hJ).symm.toEquiv
  have hindex (i) : TP.index ⟨J,hJ⟩ (σ i) = f i := by
    change ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).symm (e i))).val = f i
    rw [OrderIso.apply_symm_apply]
    rfl
  have hlt (i j) : σ i < σ j ↔ f i < f j := by
    rw [← hindex i, ← hindex j]
    exact (J.orderEmbOfFin hJ).lt_iff_lt.symm
  have hs : (σ.sign : ℤ) = wordSign f := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    simp only [Units.coe_prod, apply_ite, Units.val_one, Units.val_neg]
    unfold wordSign
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_filter]
    apply Finset.prod_congr
    · ext i; simp
    · intro i _; simp [hlt]
  rw [TP.maxMinor_eq_old_body, dif_pos hJ, ← hs]
  convert Matrix.det_permute' σ (X.submatrix id (TP.index ⟨J,hJ⟩)) using 1
  congr 1
  ext i j
  simp [Matrix.submatrix, hindex]

/-- Sorted K followed by two distinguished columns. -/
def pairWord {m : ℕ} (K : Finset (Fin m)) (a b : Fin m) : Fin (K.card + 2) → Fin m :=
  Fin.snoc (Fin.snoc (K.orderEmbOfFin rfl) a) b

theorem sorted_tail_sign {m : ℕ} (K : Finset (Fin m)) (a : Fin m) (ha : a ∉ K) :
    (∏ i : Fin K.card, if K.orderEmbOfFin rfl i < a then (1 : ℤ) else -1) =
      (-1) ^ (K.filter (a < ·)).card := by
  have hprod : (∏ i : Fin K.card, if K.orderEmbOfFin rfl i < a then (1 : ℤ) else -1) =
      ∏ z ∈ K, if z < a then (1 : ℤ) else -1 := by
    rw [← Finset.prod_attach K (fun z => if z < a then (1 : ℤ) else -1)]
    exact Fintype.prod_equiv (K.orderIsoOfFin rfl).toEquiv _ _ (fun i => rfl)
  rw [hprod]
  have he : (∏ z ∈ K, if z < a then (1 : ℤ) else -1) =
      ∏ z ∈ K, if a < z then (-1 : ℤ) else 1 := by
    apply Finset.prod_congr rfl
    intro z hz
    have hne : z ≠ a := by intro h; subst z; exact ha hz
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt.mpr h.le]
  rw [he, ← Finset.prod_filter]
  simp

theorem pairWord_sign {m : ℕ} (K : Finset (Fin m)) (a b : Fin m)
    (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) :
    wordSign (pairWord K a b) = pairSign K a b := by
  rw [pairWord, wordSign_snoc, wordSign_snoc,
    wordSign_mono _ (K.orderEmbOfFin rfl).strictMono,
    sorted_tail_sign K a ha, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  rw [sorted_tail_sign K b hb]
  unfold pairSign
  rw [pow_add, pow_add]
  rcases lt_or_gt_of_ne hab with h | h <;> simp [h, not_lt.mpr h.le]

theorem pairWord_injective {m : ℕ} (K : Finset (Fin m)) (a b : Fin m)
    (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) : Function.Injective (pairWord K a b) := by
  apply Fin.snoc_injective_iff.mpr
  constructor
  · apply Fin.snoc_injective_iff.mpr
    exact ⟨(K.orderEmbOfFin rfl).injective, by simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe]⟩
  · simpa only [Fin.range_snoc, Finset.range_orderEmbOfFin, Set.mem_insert_iff,
      Finset.mem_coe, not_or] using And.intro hab.symm hb

theorem pairWord_range {m : ℕ} (K : Finset (Fin m)) (a b : Fin m) :
    Finset.univ.image (pairWord K a b) = insert a (insert b K) := by
  apply Finset.coe_injective
  simp [pairWord, Fin.range_snoc, Finset.range_orderEmbOfFin, Set.insert_comm]

theorem pairWord_det {R : Type*} [CommRing R] {m : ℕ}
    (K : Finset (Fin m)) (X : Matrix (Fin (K.card+2)) (Fin m) R) (a b : Fin m)
    (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) :
    (X.submatrix id (pairWord K a b)).det = orientedMinor X K a b := by
  rw [det_word X (pairWord K a b) (insert a (insert b K))
    (by simp [ha, hb, hab, Nat.add_assoc])
    (pairWord_injective K a b ha hb hab) (pairWord_range K a b),
    pairWord_sign K a b ha hb hab]
  rfl

end OG.L1

namespace OG
open L1

theorem plucker_three_term {R : Type*} [CommRing R] {k m : ℕ}
    (X : Matrix (Fin k) (Fin m) R) (K : Finset (Fin m)) (a b c d : Fin m)
    (hK : K.card + 2 = k) (ha : a ∉ K) (hb : b ∉ K) (hc : c ∉ K) (hd : d ∉ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orientedMinor X K a b * orientedMinor X K c d -
      orientedMinor X K a c * orientedMinor X K b d +
      orientedMinor X K a d * orientedMinor X K b c = 0 := by
  subst k
  let i : Fin (K.card + 2) := (Fin.last K.card).castSucc
  let j : Fin (K.card + 2) := Fin.last (K.card + 1)
  have hij : i ≠ j := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  let M : Matrix (Fin (K.card+2)) (Fin (K.card+2)) R :=
    Fin.snoc (Fin.snoc (fun l r => X r (K.orderEmbOfFin rfl l)) 0) 0
  have hdet (x y : Fin m) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y) :
      ((M.updateRow i (fun r => X r x)).updateRow j (fun r => X r y)).det =
        orientedMinor X K x y := by
    rw [← pairWord_det K X x y hx hy hxy, ← Matrix.det_transpose (X.submatrix id (pairWord K x y))]
    congr 1
    funext l r
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp [j, Matrix.transpose_apply, Matrix.submatrix, pairWord]
    · refine Fin.lastCases ?_ (fun l => ?_) l
      · simp [i, j, Matrix.transpose_apply, Matrix.submatrix, pairWord, Matrix.updateRow_apply]
      · simp [i, j, M, Matrix.transpose_apply, Matrix.submatrix, pairWord, Matrix.updateRow, Matrix.of_apply]
  have h := plucker_three_term_rows M i j hij
    (fun r => X r a) (fun r => X r b) (fun r => X r c) (fun r => X r d)
  simpa only [hdet a b ha hb hab, hdet c d hc hd hcd, hdet a c ha hc hac,
    hdet b d hb hd hbd, hdet a d ha hd had, hdet b c hb hc hbc] using h

end OG
#print axioms OG.plucker_three_term
