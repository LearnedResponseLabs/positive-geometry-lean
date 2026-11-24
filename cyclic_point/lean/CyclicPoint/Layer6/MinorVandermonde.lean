/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.MinorTransform
noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace CyclicPoint.Layer6

def centeredWaves {k : ℕ} (θ : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun a j => wave (((a.val : ℝ)-((k : ℝ)-1)/2)*θ j)

lemma centered_factor {k : ℕ} (θ : Fin k → ℝ) :
    centeredWaves θ = (Matrix.vandermonde (fun j => wave (θ j))).transpose *
      Matrix.diagonal (fun j => wave (-((k : ℝ)-1)/2*θ j)) := by
  ext a j
  rw [Matrix.mul_diagonal]
  change wave _ = wave (θ j)^a.val * wave _
  rw [← wave_nat, ← wave_add]
  congr 1
  ring

lemma centered_normSq {k : ℕ} (θ : Fin k → ℝ) :
    Complex.normSq (centeredWaves θ).det =
      ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, Complex.normSq (wave (θ b)-wave (θ a)) := by
  rw [centered_factor, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
    Matrix.det_diagonal, map_mul]
  simp only [map_prod, normSq_wave, Finset.prod_const_one, mul_one]

lemma wave_difference (s t : ℝ) :
    Complex.normSq (wave s-wave t) = 4 * Real.sin ((s-t)/2)^2 := by
  have h := Real.cos_two_mul ((s-t)/2)
  rw [show 2*((s-t)/2)=s-t by ring, Real.cos_sub] at h
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, wave_re, wave_im]
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t,
    Real.sin_sq_add_cos_sq ((s-t)/2)]

def evenFreqIndex (m : ℕ) (a : Fin (2*m)) : Fin (2*m) :=
  ⟨if a.val%2=0 then m+a.val/2 else m-1-a.val/2, by split_ifs <;> omega⟩
lemma evenFreqIndex_injective (m : ℕ) : Function.Injective (evenFreqIndex m) := by
  intro a b h
  have hh := congrArg Fin.val h
  dsimp [evenFreqIndex] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

def evenFreqEquiv (m : ℕ) : Equiv.Perm (Fin (2*m)) :=
  Equiv.ofBijective (evenFreqIndex m) ((Finite.injective_iff_bijective).mp (evenFreqIndex_injective m))

@[simp] lemma evenFreqEquiv_val (m : ℕ) (a : Fin (2*m)) :
    (evenFreqEquiv m a).val = if a.val%2=0 then m+a.val/2 else m-1-a.val/2 := rfl

def oddFreqIndex (m : ℕ) (a : Fin (2*m+1)) : Fin (2*m+1) :=
  ⟨if a.val=0 then m else if a.val%2=1 then m+(a.val+1)/2 else m-a.val/2,
    by split_ifs <;> omega⟩
lemma oddFreqIndex_injective (m : ℕ) : Function.Injective (oddFreqIndex m) := by
  intro a b h
  have hh := congrArg Fin.val h
  dsimp [oddFreqIndex] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

def oddFreqEquiv (m : ℕ) : Equiv.Perm (Fin (2*m+1)) :=
  Equiv.ofBijective (oddFreqIndex m) ((Finite.injective_iff_bijective).mp (oddFreqIndex_injective m))
@[simp] lemma oddFreqEquiv_val (m : ℕ) (a : Fin (2*m+1)) :
    (oddFreqEquiv m a).val = if a.val=0 then m else if a.val%2=1 then m+(a.val+1)/2 else m-a.val/2 := rfl
end CyclicPoint.Layer6
