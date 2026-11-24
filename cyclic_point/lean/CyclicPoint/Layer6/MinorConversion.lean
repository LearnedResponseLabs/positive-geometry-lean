/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.MinorVandermonde
noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace CyclicPoint.Layer6

def minorAngles {n k : ℕ} (I : Bases n k) : Fin k → ℝ :=
  fun j => 2*Real.pi*(TP.index I j).val/n

lemma even_minor_conversion {n m : ℕ} (I : Bases n (2*m)) :
    pairConvert m * ((karp (2*m) n).submatrix id (TP.index I)).map Complex.ofReal =
      (centeredWaves (minorAngles I)).submatrix (evenFreqEquiv m) id := by
  ext a j
  obtain ⟨⟨i,r⟩,rfl⟩ := (pairIndex m).surjective a
  rw [pairConvert_mul]
  simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, centeredWaves,
    karp, show (2*m)%2=0 by omega, if_true, pairIndex_val,
    Fin.val_zero, Fin.val_one, zero_add,
    show (2*r.val)%2=0 by omega, show (2*r.val)/2=r.val by omega,
    show (1+2*r.val)%2=1 by omega, show (1+2*r.val)/2=r.val by omega,
    show ¬(1:ℕ)=0 by omega, if_false, evenFreqEquiv_val]
  fin_cases i
  · simp only [Fin.val_zero, zero_add, show (2*r.val)%2=0 by omega,
      if_true, show (2*r.val)/2=r.val by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, wave_expand]
    congr 2 <;> dsimp [minorAngles] <;> congr 1 <;> ring
  · simp only [Fin.val_one, show (1+2*r.val)%2=1 by omega,
      show ¬(1:ℕ)=0 by omega, if_false, show (1+2*r.val)/2=r.val by omega]
    have hr : r.val ≤ m-1 := by omega
    have hm : 1 ≤ m := by omega
    rw [Nat.cast_sub hr, Nat.cast_sub hm]
    norm_num only [Nat.cast_one, Fin.mk_one, Fin.ext_iff, Fin.val_one, Fin.val_zero, if_false]
    have he : (((m : ℝ)-1-r.val)-((2*m : ℕ):ℝ)/2+1/2)*minorAngles I j =
        -(((r.val : ℝ)+1/2)*minorAngles I j) := by push_cast; ring
    rw [show (((m : ℝ)-1-r.val)-(((2*m : ℕ):ℝ)-1)/2)*minorAngles I j =
        -(((r.val : ℝ)+1/2)*minorAngles I j) by push_cast; ring,
      wave_neg, wave_expand]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rfl

lemma odd_minor_conversion {n m : ℕ} (I : Bases n (2*m+1)) :
    oddConvert m * ((karp (2*m+1) n).submatrix id (TP.index I)).map Complex.ofReal =
      (centeredWaves (minorAngles I)).submatrix (oddFreqEquiv m) id := by
  ext a j
  refine Fin.cases ?_ (fun a => ?_) a
  · rw [oddConvert_mul_zero]
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, karp,
      show (2*m+1)%2=1 by omega, show ¬(1:ℕ)=0 by omega, if_false,
      Fin.val_zero, if_true, Complex.ofReal_one, centeredWaves, oddFreqEquiv_val]
    rw [show ((m : ℝ)-(((2*m+1 : ℕ):ℝ)-1)/2)=0 by push_cast; ring]
    simp
  · obtain ⟨⟨i,r⟩,rfl⟩ := (pairIndex m).surjective a
    rw [oddConvert_mul_succ, pairConvert_mul]
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, karp,
      show (2*m+1)%2=1 by omega, show ¬(1:ℕ)=0 by omega, if_false,
      Fin.val_succ, pairIndex_val, Fin.val_zero, Fin.val_one, zero_add,
      show 2*r.val+1≠0 by omega, show 1+2*r.val+1≠0 by omega,
      show (2*r.val+1)%2=1 by omega, show (1+2*r.val+1)%2=0 by omega,
      show (2*r.val+1-1)/2=r.val by omega, show (1+2*r.val+1-1)/2=r.val by omega,
      if_true, if_false, centeredWaves, oddFreqEquiv_val]
    fin_cases i
    · simp only [Fin.val_zero, zero_add, show 2*r.val+1≠0 by omega,
        show (2*r.val+1)%2=1 by omega, if_false, if_true,
        show (2*r.val+1+1)/2=r.val+1 by omega, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat, wave_expand]
      congr 2 <;> dsimp [minorAngles] <;> congr 1 <;> ring
    · simp only [Fin.val_one, show 1+2*r.val+1≠0 by omega,
        show (1+2*r.val+1)%2=0 by omega, show ¬(0:ℕ)=1 by omega, if_false,
        show (1+2*r.val+1)/2=r.val+1 by omega]
      rw [Nat.cast_sub (show r.val+1≤m by omega)]
      rw [show ((m : ℝ)-((r.val+1:ℕ):ℝ)-(((2*m+1:ℕ):ℝ)-1)/2)*minorAngles I j =
          -(((r.val : ℝ)+1)*minorAngles I j) by push_cast; ring,
        wave_neg, wave_expand]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rfl
end CyclicPoint.Layer6
