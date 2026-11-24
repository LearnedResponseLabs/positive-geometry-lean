/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Complexification
import CyclicPoint.Layer8.PairBounds
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

def pairEven {n : ℕ} (a : Fin (n/2)) : Fin n := ⟨2*a.val,by have := a.isLt; omega⟩
def pairOdd {n : ℕ} (a : Fin (n/2)) : Fin n := ⟨2*a.val+1,by have := a.isLt; omega⟩
def pairVector {n : ℕ} (a : Fin (n/2)) (ε : ℝ) : Fin n → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (Pi.single (pairEven a) 1 + ((ε : ℂ)*Complex.I) • Pi.single (pairOdd a) 1)

lemma pairEven_injective {n : ℕ} : Function.Injective (pairEven (n:=n)) := by
  intro a b h; apply Fin.ext
  have h' := congrArg Fin.val h
  dsimp [pairEven] at h'
  omega
lemma pairOdd_injective {n : ℕ} : Function.Injective (pairOdd (n:=n)) := by
  intro a b h; apply Fin.ext
  have h' := congrArg Fin.val h
  dsimp [pairOdd] at h'
  omega
lemma pairEven_ne_pairOdd {n : ℕ} (a b : Fin (n/2)) : pairEven a ≠ pairOdd b := by
  intro h
  have h' := congrArg Fin.val h
  dsimp [pairEven,pairOdd] at h'
  omega

lemma star_single_one {n : ℕ} (i : Fin n) : star (Pi.single i (1:ℂ) : Fin n → ℂ) = Pi.single i 1 := by
  funext j
  simp [Pi.single_apply]

lemma pairVector_inner {n : ℕ} (a b : Fin (n/2)) (ε η : ℝ) :
    dotProduct (star (pairVector a ε)) (pairVector b η) =
      if a=b then ((1+ε*η)/2 : ℝ) else 0 := by
  have hroot : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hroot0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  simp only [pairVector, star_smul, star_add, star_single_one, star_inv, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, smul_dotProduct,
    dotProduct_smul, add_dotProduct, dotProduct_add, single_one_dotProduct,
    Pi.single_apply, smul_eq_mul]
  have he := pairEven_injective (n:=n)
  have ho := pairOdd_injective (n:=n)
  simp only [he.eq_iff,ho.eq_iff,pairEven_ne_pairOdd,Ne.symm (pairEven_ne_pairOdd b a),
    if_false,mul_zero,zero_mul,add_zero,zero_add]
  split_ifs <;> push_cast <;> field_simp <;> ring_nf <;> simp [hroot,Complex.I_sq]
  rw [← hroot]
  field_simp
  <;> ring

lemma pairVector_eigen {n : ℕ} (σ : ℕ → ℝ) (a : Fin (n/2)) (ε : ℝ)
    (hε : ε^2=1) :
    (hermitianize (pairBlock n σ)).mulVec (pairVector a ε) =
      ((-ε*σ a.val : ℝ) : ℂ) • pairVector a ε := by
  have he (i : Fin n) : pairBlock n σ i (pairEven a) =
      if i=pairOdd a then -σ a.val else 0 := by
    have h := Layer6.pair_mul_even (1 : Matrix (Fin n) (Fin n) ℝ) σ i (pairEven a)
      (by dsimp [pairEven]; omega) (by have := a.isLt; dsimp [pairEven]; omega)
    have hdiv : (pairEven a).val/2=a.val := by dsimp [pairEven]; omega
    have hind : (⟨(pairEven a).val+1,by have := a.isLt; dsimp [pairEven]; omega⟩ : Fin n) = pairOdd a := rfl
    simp only [Matrix.one_mul,hdiv,hind,Matrix.one_apply] at h
    rw [h]
    split_ifs <;> ring
  have ho (i : Fin n) : pairBlock n σ i (pairOdd a) =
      if i=pairEven a then σ a.val else 0 := by
    have h := Layer6.pair_mul_odd (1 : Matrix (Fin n) (Fin n) ℝ) σ i (pairOdd a)
      (by dsimp [pairOdd]; omega)
    have hdiv : (pairOdd a).val/2=a.val := by dsimp [pairOdd]; omega
    have hind : (⟨(pairOdd a).val-1,by have := a.isLt; dsimp [pairOdd]; omega⟩ : Fin n) = pairEven a := by apply Fin.ext; simp [pairOdd,pairEven]
    simpa only [Matrix.one_mul,hdiv,hind,Matrix.one_apply,mul_ite,mul_one,mul_zero] using h
  have hεc : (ε:ℂ)^2=1 := by exact_mod_cast hε
  unfold pairVector
  rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul]
  funext i
  simp [hermitianize,complexify,Matrix.mulVec_single_one,Matrix.col_apply,
    Matrix.smul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,he,ho,Pi.single_apply,
    eq_comm]
  split_ifs <;> push_cast <;> ring_nf <;> simp [hεc,Complex.I_sq] <;> ring

end CyclicPoint.Layer8
