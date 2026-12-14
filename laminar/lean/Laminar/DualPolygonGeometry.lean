/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCircuit

noncomputable section
open scoped Matrix Topology
open Finset
namespace Laminar
variable {k : ℕ}

lemma dual_bary_nonneg_hull (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (S : Set (Fin k → ℝ)) (i : Fin (k+1)) (hS : ∀ p ∈ S, 0 ≤ bary y p i) :
    ∀ p ∈ convexHull ℝ S, 0 ≤ bary y p i := by
  intro p hp
  refine convexHull_min (t := {p | 0 ≤ bary y p i}) (fun p hp => hS p hp) ?_ hp
  intro p hp r hr a b ha hb hab
  change 0 ≤ bary y (a • p + b • r) i
  rw [dual_bary_mix y hD p r a b hab]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hr)

lemma dual_bary_nonpos_hull (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (S : Set (Fin k → ℝ)) (i : Fin (k+1)) (hS : ∀ p ∈ S, bary y p i ≤ 0) :
    ∀ p ∈ convexHull ℝ S, bary y p i ≤ 0 := by
  intro p hp
  refine convexHull_min (t := {p | bary y p i ≤ 0}) (fun p hp => hS p hp) ?_ hp
  intro p hp r hr a b ha hb hab
  change bary y (a • p + b • r) i ≤ 0
  rw [dual_bary_mix y hD p r a b hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hr)

lemma dual_face_mem_hull (S : Set (Fin k → ℝ)) (y : Fin (k+1) → Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (q : Fin (k+1)) (hy : ∀ i, i ≠ q → y i ∈ S)
    (p : Fin k → ℝ) (hp : bary y p q=0) (hpos : ∀ i, i ≠ q → 0 ≤ bary y p i) :
    p ∈ convexHull ℝ S := by
  have hsum : ∑ i ∈ Finset.univ.erase q, bary y p i=1 := by
    rw [Finset.sum_erase _ hp,fisher_bary_sum y hD p]
  have hpoint : ∑ i ∈ Finset.univ.erase q, bary y p i • y i=p := by
    rw [Finset.sum_erase _ (by rw [hp,zero_smul]),fisher_bary_reconstruct y hD p]
  rw [← hpoint]
  apply (convex_convexHull ℝ S).sum_mem (fun i hi => hpos i (Finset.mem_erase.mp hi).1) hsum
  intro i hi
  exact subset_convexHull ℝ S (hy i (Finset.mem_erase.mp hi).1)

/-- A simplex attached along a supporting facet fills exactly the enlarged hull.
The support cone is stated in barycentric coordinates and imposes no finiteness on S. -/
lemma dual_hull_attach (S : Set (Fin k → ℝ)) (hSn : S.Nonempty)
    (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0) (q : Fin (k+1))
    (hy : ∀ i, i ≠ q → y i ∈ S)
    (hS : ∀ p ∈ S, bary y p q ≤ 0 ∧ ∀ i, i ≠ q → 0 ≤ bary y p i) :
    convexHull ℝ (insert (y q) S) = convexHull ℝ S ∪ convexHull ℝ (Set.range y) := by
  have hβ (i) (hi : i ≠ q) : ∀ p ∈ convexHull ℝ (insert (y q) S), 0 ≤ bary y p i := by
    apply dual_bary_nonneg_hull y hD _ i
    rintro p (rfl|hp)
    · rw [dual_bary_vertex y hD i q,if_neg hi]
    · exact (hS p hp).2 i hi
  have hqS : ∀ p ∈ convexHull ℝ S, bary y p q ≤ 0 :=
    dual_bary_nonpos_hull y hD S q (fun p hp => (hS p hp).1)
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hqp : 0 ≤ bary y p q
    · right
      apply (dual_bary_hull y hD p).mpr
      intro i
      by_cases hi : i=q
      · simpa [hi] using hqp
      · exact hβ i hi p hp
    · left
      have hqp' : bary y p q < 0 := lt_of_not_ge hqp
      rw [convexHull_insert hSn,mem_convexJoin] at hp
      obtain ⟨v,hv,w,hw,hsegment⟩ := hp
      have hvq : v=y q := Set.mem_singleton_iff.mp hv
      subst v
      obtain ⟨t,u,ht,hu,htu,hp⟩ := hsegment
      have hpq : bary y p q = t + u*bary y w q := by
        rw [← hp,dual_bary_mix y hD _ _ t u htu,dual_bary_vertex y hD q q]
        simp
      have hb : bary y w q < 0 := by
        have hb0 := hqS w hw
        by_contra h
        have hb1 : bary y w q=0 := le_antisymm hb0 (le_of_not_gt h)
        rw [hb1,mul_zero,add_zero] at hpq
        linarith
      let e := -bary y w q / (1-bary y w q)
      let d := 1/(1-bary y w q)
      have hden : 0 < 1-bary y w q := by linarith
      have he : 0 < e := div_pos (neg_pos.mpr hb) hden
      have hd : 0 ≤ d := (one_div_pos.mpr hden).le
      have hed : e+d=1 := by dsimp [e,d]; field_simp; ring
      let r := e • y q + d • w
      have hrq : bary y r q=0 := by
        rw [show r=e • y q+d • w from rfl,dual_bary_mix y hD _ _ e d hed,
          dual_bary_vertex y hD q q]
        rw [if_pos rfl,mul_one]
        dsimp [e,d]
        field_simp [hden.ne']
        ring
      have hr : r ∈ convexHull ℝ S := by
        apply dual_face_mem_hull S y hD q hy r hrq
        intro i hi
        rw [show r=e • y q+d • w from rfl,dual_bary_mix y hD _ _ e d hed,
          dual_bary_vertex y hD i q,if_neg hi,mul_zero,zero_add]
        exact mul_nonneg hd (dual_bary_nonneg_hull y hD S i (fun p hp => (hS p hp).2 i hi) w hw)
      have hte : t ≤ e := by
        dsimp [e]
        apply (le_div_iff₀ hden).mpr
        have hmul := congrArg (fun z : ℝ => z * bary y w q) htu
        nlinarith
      have ha : 0 ≤ t/e := div_nonneg ht he.le
      have ha1 : 0 ≤ 1-t/e := sub_nonneg.mpr ((div_le_one he).mpr hte)
      have hpoint : (t/e) • r + (1-t/e) • w=p := by
        rw [← hp]
        ext i
        change (t/e)*(e*y q i+d*w i)+(1-t/e)*w i=t*y q i+u*w i
        have hei : e ≠ 0 := he.ne'
        have hd' : d=1-e := by linarith
        have hu' : u=1-t := by linarith
        rw [hd',hu']
        apply (mul_right_cancel₀ hei)
        field_simp [hei]
        ring
      rw [← hpoint]
      exact (convex_convexHull ℝ S) hr hw ha ha1 (by ring)
  · apply Set.union_subset
    · exact convexHull_mono (Set.subset_insert _ _)
    · apply convexHull_mono
      rintro p ⟨i,rfl⟩
      by_cases hi : i=q
      · exact Or.inl (congrArg y hi)
      · exact Or.inr (hy i hi)

lemma dual_interior_union_side {E : Type*} [TopologicalSpace E] {A B C : Set E}
    (hC : C=A ∪ B) (f : E → ℝ) (hf : Continuous f) (hB : ∀ p ∈ B, 0 ≤ f p)
    (x : E) (hx : x ∈ interior C) (hfx : f x < 0) : x ∈ interior A := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : {p | f p < 0} ∈ 𝓝 x := (isOpen_lt hf continuous_const).mem_nhds hfx
  have hc : C ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [ho,hc] with p hp hpc
  rw [hC] at hpc
  rcases hpc with hpA | hpB
  · exact hpA
  · exact False.elim (not_lt_of_ge (hB p hpB) hp)

lemma dual_hull_attach_interior (S : Set (Fin k → ℝ)) (hSn : S.Nonempty)
    (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0) (q : Fin (k+1))
    (hy : ∀ i, i ≠ q → y i ∈ S)
    (hS : ∀ p ∈ S, bary y p q ≤ 0 ∧ ∀ i, i ≠ q → 0 ≤ bary y p i)
    (x : Fin k → ℝ) (hx : x ∈ interior (convexHull ℝ (insert (y q) S)))
    (hgen : bary y x q ≠ 0) :
    x ∈ interior (convexHull ℝ S) ∨ x ∈ interior (convexHull ℝ (Set.range y)) := by
  have hc := dual_hull_attach S hSn y hD q hy hS
  rcases lt_or_gt_of_ne hgen with h | h
  · left
    exact dual_interior_union_side hc (fun p => bary y p q) (dual_bary_continuous y q)
      (fun p hp => (dual_bary_hull y hD p).mp hp q) x hx h
  · right
    have hc' : convexHull ℝ (insert (y q) S)=convexHull ℝ (Set.range y) ∪ convexHull ℝ S := by
      rw [hc,Set.union_comm]
    apply dual_interior_union_side hc' (fun p => -bary y p q) (dual_bary_continuous y q).neg ?_ x hx
      (neg_neg_of_pos h)
    intro p hp
    exact neg_nonneg.mpr (dual_bary_nonpos_hull y hD S q (fun p hp => (hS p hp).1) p hp)

end Laminar
