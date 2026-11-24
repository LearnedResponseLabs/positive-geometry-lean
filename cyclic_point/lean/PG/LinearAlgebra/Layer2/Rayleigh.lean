/- SPDX-License-Identifier: Apache-2.0
Rayleigh existence by compactness; equality by an elementary quadratic variation. -/
module
public import PG.LinearAlgebra.Layer2.Algebra
import all PG.LinearAlgebra.Layer2.Algebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public section
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {ι : Type*} [Fintype ι]

lemma normSq_smul (c : ℝ) (x : ι → ℝ) : normSq (c • x) = c^2 * normSq x := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma quadratic_smul (H : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadratic H (c • x) = c^2 * quadratic H x := by
  simp only [quadratic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem rayleighMaximum [Nonempty ι] (H : Matrix ι ι ℝ) (hs : H.IsSymm) :
    ∃ L, RayleighMaximum H L := by
  classical
  have hq : Continuous (quadratic H) := by
    unfold quadratic
    exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _
      (fun j _ => (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)))
  have hsphere : IsCompact {x : ι → ℝ | normSq x = 1} := by
    have hbox : IsCompact {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    apply hbox.of_isClosed_subset
    · exact isClosed_eq (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)) continuous_const
    · intro x hx i
      have hxi : x i ^ 2 ≤ normSq x := Finset.single_le_sum
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      change normSq x = 1 at hx
      rw [hx] at hxi
      constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
  have hne : Set.Nonempty {x : ι → ℝ | normSq x = 1} := by
    let i : ι := Classical.choice inferInstance
    refine ⟨Pi.single i 1, ?_⟩
    simp [normSq, Pi.single_apply]
  obtain ⟨u, hu, hmax⟩ := hsphere.exists_isMaxOn hne hq.continuousOn
  refine ⟨quadratic H u, ⟨u, hu, rfl⟩, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quadratic, normSq]
  let r := Real.sqrt (normSq x)
  have hr : 0 < r := Real.sqrt_pos.mpr (normSq_pos x hx)
  have hr2 : r^2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
  have hy : normSq (r⁻¹ • x) = 1 := by
    rw [normSq_smul, ← hr2]
    simp [ne_of_gt hr]
  have hbound := hmax hy
  change quadratic H (r⁻¹ • x) ≤ quadratic H u at hbound
  rw [quadratic_smul] at hbound
  have := mul_le_mul_of_nonneg_left hbound (le_of_lt (sq_pos_of_pos hr))
  rw [← mul_assoc, ← mul_pow] at this
  simpa [ne_of_gt hr, hr2, mul_comm] using this

lemma quadratic_variation (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (x y : ι → ℝ) (t : ℝ) :
    quadratic H (x + t • y) = quadratic H x +
      2*t*(∑ i, ∑ j, H i j * x i * y j) + t^2 * quadratic H y := by
  have cross : (∑ i, ∑ j, H i j * y i * x j) =
      ∑ i, ∑ j, H i j * x i * y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hs.apply]; ring
  have point (i j : ι) : H i j * (x i + t*y i) * (x j + t*y j) =
      H i j * x i * x j + t*(H i j * x i * y j) +
      t*(H i j * y i * x j) + t^2*(H i j * y i * y j) := by ring
  simp only [quadratic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cross]; ring

lemma normSq_variation (x y : ι → ℝ) (t : ℝ) :
    normSq (x + t • y) = normSq x + 2*t*(∑ i, x i*y i) + t^2*normSq y := by
  have point (i : ι) : (x i + t*y i)^2 = x i^2 + 2*t*(x i*y i) + t^2*y i^2 := by ring
  simp only [normSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point,
    Finset.sum_add_distrib, ← Finset.mul_sum]

theorem rayleighEquality [Nonempty ι] (H : Matrix ι ι ℝ) (hs : H.IsSymm) (L : ℝ)
    (hL : RayleighMaximum H L) (x : ι → ℝ) :
    quadratic H x = L * normSq x ↔ Eigen H L x := by
  classical
  refine ⟨fun hx => ?_, quadratic_eigen H L x⟩
  have cross (y : ι → ℝ) : (∑ i, ∑ j, H i j*x i*y j) = L*(∑ i, x i*y i) := by
    let a := L*normSq y - quadratic H y
    let b := L*(∑ i, x i*y i) - ∑ i, ∑ j, H i j*x i*y j
    have ha : 0 ≤ a := sub_nonneg.mpr (hL.2 y)
    have hp : ∀ t : ℝ, 0 ≤ a*t^2 + 2*b*t := by
      intro t
      have hh := hL.2 (x + t • y)
      rw [quadratic_variation H hs, normSq_variation, hx] at hh
      dsimp [a, b]
      nlinarith
    have hab : a + 1 ≠ 0 := ne_of_gt (by linarith)
    have hh := mul_nonneg (hp (-b/(a+1))) (sq_nonneg (a+1))
    have heq : (a*(-b/(a+1))^2 + 2*b*(-b/(a+1)))*(a+1)^2 = -(a+2)*b^2 := by
      field_simp [hab]
      <;> ring
    rw [heq] at hh
    have hb : b = 0 := by nlinarith [sq_nonneg b, mul_nonneg ha (sq_nonneg b)]
    exact (sub_eq_zero.mp hb).symm
  intro i
  have hi := cross (Pi.single i 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hi
  simpa only [hs.apply] using hi

theorem absoluteEigen [Nonempty ι] (H : Matrix ι ι ℝ) (hs : H.IsSymm) (hn : Nonnegative H)
    (L : ℝ) (hL : RayleighMaximum H L) (x : ι → ℝ) (he : Eigen H L x) :
    Eigen H L (absVec x) := by
  apply (rayleighEquality H hs L hL (absVec x)).mp
  apply le_antisymm (hL.2 _)
  rw [normSq_abs, ← quadratic_eigen H L x he]
  exact absoluteQuadratic H hn x
end PG.LinearAlgebra
