/- SPDX-License-Identifier: Apache-2.0
Finite determinant multilinearity; no continuity argument. -/
import CyclicPoint.Layer1.Even
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {r : ℕ}
lemma pairSign (x y : Fin r → ℤ) (a b : Fin r) :
    signEntry (3*x a) (perturbed x y (fun _ => false) b) +
      signEntry (3*x a) (perturbed x y (fun _ => true) b) =
        2 * signEntry (x a) (y b) := by
  by_cases h : x a = y b
  · have hc : ∃ c, x c = y b := ⟨a,h⟩
    simp only [perturbed, hc, if_true, Bool.false_eq_true, if_false]
    unfold signEntry
    split_ifs <;> first | omega | ring
  · rw [perturbSign x y (fun _ => false) a b h, perturbSign x y (fun _ => true) a b h]
    ring

theorem tieIdentity (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y) :
    (orderedSign x y).det = tieAverage x y := by
  let f : Fin r → Bool → (Fin r → ℝ) :=
    fun b t a => signEntry (3*x a) (perturbed x y (fun _ => t) b)
  have hs : (fun b => ∑ t : Bool, f b t) = (2 : ℝ) • (orderedSign x y).transpose := by
    funext b a
    simp only [Finset.sum_apply, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, orderedSign]
    exact (add_comm _ _).trans (pairSign x y a b)
  have hm := (Matrix.detRowAlternating (R:=ℝ) (n:=Fin r)).toMultilinearMap.map_sum f
  change (Matrix.of (fun b => ∑ t : Bool, f b t)).det =
    ∑ e : Fin r → Bool, (Matrix.of (fun b => f b (e b))).det at hm
  have he (e : Fin r → Bool) : Matrix.of (fun b => f b (e b)) =
      (orderedSign (fun a => 3*x a) (perturbed x y e)).transpose := by
    ext a b
    rfl
  simp_rw [he, Matrix.det_transpose] at hm
  rw [hs] at hm
  change ((2 : ℝ) • (orderedSign x y).transpose).det = _ at hm
  rw [Matrix.det_smul, Matrix.det_transpose] at hm
  simp only [Fintype.card_fin] at hm
  unfold tieAverage
  apply (eq_div_iff (by positivity : (2:ℝ)^r ≠ 0)).2
  simpa [mul_comm] using hm
end CyclicPoint.Layer1
