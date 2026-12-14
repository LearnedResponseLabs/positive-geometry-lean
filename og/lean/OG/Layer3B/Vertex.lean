/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.Score
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

/-- A strictly maximizing linear functional exposes an extreme point of the algebraic convex hull. -/
theorem strict_max_convexHull {E : Type*} [AddCommGroup E] [Module ℚ E]
    (s : Set E) (v : E) (L : E →ₗ[ℚ] ℚ) (hv : v∈s)
    (hstrict : ∀ x∈s,x≠v → L x<L v) : v∈Set.extremePoints ℚ (convexHull ℚ s) := by
  let Cc : Set E := {x | L x≤L v ∧ (L x=L v → x=v)}
  have hbase : s⊆Cc := by
    intro x hx
    by_cases he : x=v
    · subst x;exact ⟨le_rfl,fun _ => rfl⟩
    · have hh := hstrict x hx he
      exact ⟨le_of_lt hh,fun heq => False.elim (ne_of_lt hh heq)⟩
  have hconv : Convex ℚ Cc := by
    intro x hx y hy a b ha hb hab
    change L (a • x+b • y)≤L v ∧ (L (a • x+b • y)=L v → a • x+b • y=v)
    simp only [map_add,map_smul,smul_eq_mul]
    have hg1 := mul_nonneg ha (sub_nonneg.mpr hx.1)
    have hg2 := mul_nonneg hb (sub_nonneg.mpr hy.1)
    have hhab : a*L v+b*L v=L v := by rw [← add_mul,hab,one_mul]
    refine ⟨by nlinarith,?_⟩
    intro heq
    have hax : a • x=a • v := by
      by_cases hz : a=0
      · simp [hz]
      · have hp : 0<a := lt_of_le_of_ne ha (Ne.symm hz)
        have hl : L x=L v := by
          have hzmul : a*(L v-L x)=0 := by nlinarith
          have hzsub := (mul_eq_zero.mp hzmul).resolve_left hz
          linarith
        rw [hx.2 hl]
    have hby : b • y=b • v := by
      by_cases hz : b=0
      · simp [hz]
      · have hp : 0<b := lt_of_le_of_ne hb (Ne.symm hz)
        have hl : L y=L v := by
          have hzmul : b*(L v-L y)=0 := by nlinarith
          have hzsub := (mul_eq_zero.mp hzmul).resolve_left hz
          linarith
        rw [hy.2 hl]
    rw [hax,hby,← add_smul,hab,one_smul]
  have hhull : convexHull ℚ s⊆Cc := convexHull_min hbase hconv
  refine ⟨subset_convexHull ℚ s hv,?_⟩
  intro x hx y hy hopen
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hopen
  have hxc := hhull hx
  have hyc := hhull hy
  have heqL := congrArg L heq
  simp only [map_add,map_smul,smul_eq_mul] at heqL
  have hg1 := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hxc.1)
  have hg2 := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hyc.1)
  have hhab : a*L v+b*L v=L v := by rw [← add_mul,hab,one_mul]
  apply hxc.2
  have hzmul : a*(L v-L x)=0 := by nlinarith
  have hzsub := (mul_eq_zero.mp hzmul).resolve_left (ne_of_gt ha)
  linarith

noncomputable def scoreLinear (N : ℕ) : (SkewVar N → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ e : SkewVar N,((edgeWeight e-scoreBound N : ℤ):ℚ)*x e
  map_add' x y := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ e : SkewVar N,((edgeWeight e-scoreBound N : ℤ):ℚ)*(a*x e))=a*∑ e : SkewVar N,((edgeWeight e-scoreBound N : ℤ):ℚ)*x e
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _;ring

theorem scoreLinear_exponent (N : ℕ) (b : SkewVar N →₀ ℕ) :
    scoreLinear N (fun e => (b e : ℚ))=(newtonScore b : ℚ) := by
  change (∑ e : SkewVar N,((edgeWeight e-scoreBound N : ℤ):ℚ)*(b e : ℚ))=(newtonScore b : ℚ)
  simp only [newtonScore,weight,totalDeg,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_sum]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _;ring

theorem core_newton_vertex_b (N : ℕ) (hN : 2 ≤ N) :
    (fun e => ((ones N e : ℕ) : ℚ)) ∈ Set.extremePoints ℚ
      (convexHull ℚ ((fun b : SkewVar N →₀ ℕ => fun e => ((b e : ℕ) : ℚ)) ''
        ((S N).support : Set (SkewVar N →₀ ℕ)))) := by
  apply strict_max_convexHull _ _ (scoreLinear N)
  · exact ⟨ones N,ones_in_support N hN,rfl⟩
  · intro x hx hne
    obtain ⟨b,hb,rfl⟩ := hx
    have hbne : b≠ones N := by intro he;subst b;exact hne rfl
    rw [scoreLinear_exponent,scoreLinear_exponent]
    exact_mod_cast support_score_strict N hN b hb hbne

end OG.Layer3
