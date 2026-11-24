/- SPDX-License-Identifier: Apache-2.0 -/
module
public import PG.LinearAlgebra.Layer2.KernelDefs
import all PG.LinearAlgebra.Layer2.KernelDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public section
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {ι : Type*} [Fintype ι]

lemma normSq_nonneg (x : ι → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma normSq_eq_zero (x : ι → ℝ) : normSq x = 0 ↔ x = 0 := by
  classical
  simp only [normSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i)),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

lemma normSq_pos (x : ι → ℝ) (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne (normSq_nonneg x) (Ne.symm ((normSq_eq_zero x).not.mpr hx))

lemma normSq_abs (x : ι → ℝ) : normSq (absVec x) = normSq x := by
  simp [normSq, absVec, sq_abs]

lemma quadratic_eigen (H : Matrix ι ι ℝ) (L : ℝ) (x : ι → ℝ)
    (he : Eigen H L x) : quadratic H x = L * normSq x := by
  unfold quadratic normSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    ∑ j, H i j * x i * x j = x i * ∑ j, H i j * x j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = L * x i ^ 2 := by rw [he i]; ring

lemma eigen_smul (H : Matrix ι ι ℝ) (L : ℝ) (v : ι → ℝ)
    (he : Eigen H L v) (c : ℝ) : Eigen H L (c • v) := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j, H i j * (c * v j) = c * ∑ j, H i j * v j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = L * (c * v i) := by rw [he i]; ring

theorem largestEigenvalue [Nonempty ι] (H : Matrix ι ι ℝ) (L : ℝ)
    (hL : RayleighMaximum H L) (μ : ℝ) (x : ι → ℝ) (hx : x ≠ 0)
    (he : Eigen H μ x) : μ ≤ L := by
  have h := hL.2 x
  rw [quadratic_eigen H μ x he] at h
  exact (mul_le_mul_iff_left₀ (normSq_pos x hx)).mp h

theorem absoluteQuadratic [Nonempty ι] (H : Matrix ι ι ℝ) (hn : Nonnegative H)
    (x : ι → ℝ) : quadratic H x ≤ quadratic H (absVec x) := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [absVec, mul_assoc, ← abs_mul] using
    mul_le_mul_of_nonneg_left (le_abs_self (x i * x j)) (hn i j)

lemma zero_neighbor (H : Matrix ι ι ℝ) (hn : Nonnegative H)
    (L : ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (he : Eigen H L v)
    (i j : ι) (hi : v i = 0) (hij : adjacency H i j) : v j = 0 := by
  have hz : ∑ k, H i k * v k = 0 := by rw [he i, hi, mul_zero]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hn i k) (hv k))).mp hz j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt hij.2)

theorem strictPositivity [Nonempty ι] (H : Matrix ι ι ℝ) (hn : Nonnegative H)
    (hc : Connected H) (L : ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hv0 : v ≠ 0) (he : Eigen H L v) : Positive v := by
  intro i
  by_contra hi
  have hi0 : v i = 0 := le_antisymm (le_of_not_gt hi) (hv i)
  apply hv0
  funext j
  have path := hc i j
  induction path with
  | refl => exact hi0
  | @tail b c hab hbc ih => exact zero_neighbor H hn L v hv he b c ih hbc

lemma energy_expansion (H : Matrix ι ι ℝ) (v x : ι → ℝ)
    (hv : Positive v) :
    energy H v x = (1 / 2 : ℝ) *
      ((∑ i, ∑ j, (x i ^ 2 / v i) * (H i j * v j)) +
       (∑ i, ∑ j, (x j ^ 2 / v j) * (H i j * v i)) - 2 * quadratic H x) := by
  unfold energy quadratic
  have point (i j : ι) : H i j * v i * v j * (x i / v i - x j / v j)^2 =
      (x i ^ 2 / v i) * (H i j * v j) +
      (x j ^ 2 / v j) * (H i j * v i) - 2 * (H i j * x i * x j) := by
    field_simp [ne_of_gt (hv i), ne_of_gt (hv j)]
    <;> ring
  simp_rw [point, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem sumSquaresIdentity [Nonempty ι] (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (L : ℝ) (v : ι → ℝ) (hv : Positive v) (he : Eigen H L v) (x : ι → ℝ) :
    L * normSq x - quadratic H x = energy H v x := by
  have first : (∑ i, ∑ j, (x i ^ 2 / v i) * (H i j * v j)) = L * normSq x := by
    simp_rw [← Finset.mul_sum]
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [he i]
    field_simp [ne_of_gt (hv i)]
  have second : (∑ i, ∑ j, (x j ^ 2 / v j) * (H i j * v i)) = L * normSq x := by
    rw [Finset.sum_comm]
    simp_rw [hs.apply]
    exact first
  rw [energy_expansion H v x hv, first, second]
  ring

lemma energy_nonneg (H : Matrix ι ι ℝ) (hn : Nonnegative H)
    (v x : ι → ℝ) (hv : Positive v) : 0 ≤ energy H v x := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  exact mul_nonneg (mul_nonneg (mul_nonneg (hn i j) (hv i).le) (hv j).le) (sq_nonneg _)

lemma energy_zero_edge (H : Matrix ι ι ℝ) (hn : Nonnegative H)
    (v x : ι → ℝ) (hv : Positive v) (hz : energy H v x = 0)
    (i j : ι) (hij : adjacency H i j) : x i / v i = x j / v j := by
  have nn (i j : ι) : 0 ≤ H i j * v i * v j * (x i / v i - x j / v j)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hn i j) (hv i).le) (hv j).le) (sq_nonneg _)
  have hz' : (∑ i, ∑ j, H i j * v i * v j * (x i / v i - x j / v j)^2) = 0 := by
    unfold energy at hz; linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => nn i j))).mp hz' i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp hi j (Finset.mem_univ j)
  have hp : 0 < H i j * v i * v j := mul_pos (mul_pos hij.2 (hv i)) (hv j)
  have := (mul_eq_zero.mp hj).resolve_left (ne_of_gt hp)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)

theorem sumSquaresEquality [Nonempty ι] (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) (L : ℝ) (v : ι → ℝ)
    (hv : Positive v) (he : Eigen H L v) (x : ι → ℝ) :
    quadratic H x = L * normSq x ↔ ∃ c : ℝ, ∀ i, x i / v i = c := by
  constructor
  · intro hx
    have hz : energy H v x = 0 := by rw [← sumSquaresIdentity H hs L v hv he x, hx]; ring
    let i : ι := Classical.choice inferInstance
    refine ⟨x i / v i, fun j => ?_⟩
    have path := hc i j
    have hh : x i / v i = x j / v j := by
      induction path with
      | refl => rfl
      | @tail b c hab hbc ih => exact ih.trans (energy_zero_edge H hn v x hv hz b c hbc)
    exact hh.symm
  · rintro ⟨c, hc⟩
    have hz : energy H v x = 0 := by simp [energy, hc]
    have := sumSquaresIdentity H hs L v hv he x
    linarith
end PG.LinearAlgebra
