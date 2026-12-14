/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set MeasureTheory
namespace Laminar

/-- Coordinate signs identify the centered cube's one-sided polar with the closed l1 ball. -/
lemma dual_cube_polar (k : ℕ) :
    polarAt (Icc (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1)) 0 =
      {z : Fin k → ℝ | ∑ i, |z i| ≤ 1} := by
  ext z
  constructor
  · intro hz
    let p : Fin k → ℝ := fun i => if 0 ≤ z i then 1 else -1
    have hp : p ∈ Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
      constructor <;> intro i <;> dsimp [p] <;> split_ifs <;> norm_num
    have h := hz p hp
    simp only [Pi.zero_apply, sub_zero] at h
    have he : ∀ i,z i * p i=|z i| := by
      intro i
      dsimp [p]
      split_ifs with hi
      · simp [abs_of_nonneg hi]
      · simp [abs_of_neg (lt_of_not_ge hi)]
    change ∑ i, |z i| ≤ 1
    simpa only [he] using h
  · intro hz p hp
    simp only [Pi.zero_apply, sub_zero]
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hz
    calc
      z i * p i ≤ |z i * p i| := le_abs_self _
      _ = |z i| * |p i| := abs_mul _ _
      _ ≤ |z i| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hp.1 i,hp.2 i⟩) (abs_nonneg _)
      _ = |z i| := mul_one _

/-- An independent normalization check through Mathlib's l1-ball Gamma formula. -/
lemma dual_cube_polar_volume (k : ℕ) :
    volume (polarAt (Icc (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1)) 0) =
      ENNReal.ofReal ((2 : ℝ)^k / k.factorial) := by
  rw [dual_cube_polar]
  cases k with
  | zero =>
    have he : {z : Fin 0 → ℝ | ∑ i, |z i| ≤ 1}=univ := by ext z;simp
    rw [he,volume_pi,Measure.pi_univ]
    simp
  | succ k =>
    have h := MeasureTheory.volume_sum_rpow_le (ι := Fin (k+1)) (p := (1:ℝ)) (by norm_num) 1
    have hg : Real.Gamma (2 : ℝ)=1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa only [one_div_one, Real.rpow_one, Fintype.card_fin, ENNReal.ofReal_one,one_pow,
      one_mul,div_one,one_add_one_eq_two,hg,mul_one,Real.Gamma_nat_eq_factorial] using h

/-- The centered unit cube has normalized dual volume 2^k, including dimension zero. -/
lemma dual_cube_dualVolume (k : ℕ) :
    dualVolume (Icc (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1)) 0 = (2 : ℝ)^k := by
  rw [dualVolume,dual_cube_polar_volume,ENNReal.toReal_ofReal (by positivity)]
  have hn : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Laminar
