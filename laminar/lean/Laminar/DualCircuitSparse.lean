/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCircuit

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma dual_range_omit (X : Config (k+2) k) (a : Fin (k+2)) :
    Set.range (X ∘ a.succAbove) = X '' {i | i ≠ a} := by
  rw [Set.range_comp, Fin.range_succAbove]
  rfl

lemma dual_insert_omit (X : Config (k+2) k) (a : Fin (k+2)) :
    insert (X a) (X '' {i | i ≠ a}) = Set.range X := by
  ext p
  constructor
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact Set.mem_range_self a
    · exact Set.mem_range_self i
  · rintro ⟨i,rfl⟩
    by_cases hi : i=a
    · exact Or.inl (congrArg X hi)
    · exact Or.inr ⟨i,hi,rfl⟩

lemma dual_omit_det (X : Config (k+2) k) (hgp : GeneralPosition X) (a : Fin (k+2)) :
    (homog (X ∘ a.succAbove)).det ≠ 0 :=
  (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _ Fin.succAbove_right_injective

lemma dual_omit_simplex (X : Config (k+2) k) (hgp : GeneralPosition X)
    (x : Fin k → ℝ) (hgen : Generic X x) (a : Fin (k+2))
    (hx : x ∈ convexHull ℝ (X '' {i | i ≠ a})) :
    dualVolume (convexHull ℝ (X '' {i | i ≠ a})) x = simplexForm (X ∘ a.succAbove) x := by
  rw [← dual_range_omit] at hx ⊢
  apply dualVolume_simplex _ _ (dual_omit_det X hgp a)
  have hb := (dual_bary_hull _ (dual_omit_det X hgp a) x).mp hx
  intro i
  exact lt_of_le_of_ne (hb i) (Ne.symm (div_ne_zero
    (forms_generic_update X x hgen _ Fin.succAbove_right_injective i) (dual_omit_det X hgp a)))

/-- The two-positive-coefficient case is one cap removal, with the generic point in the first simplex. -/
lemma dual_circuit_pair (X : Config (k+2) k) (hgp : GeneralPosition X)
    (c : Fin (k+2) → ℝ) (hc0 : ∑ i, c i=0) (hcX : ∑ i, c i • X i=0)
    (a b : Fin (k+2)) (hab : a ≠ b) (ha : 0 < c a) (hb : 0 < c b)
    (hrest : ∀ i, i ≠ a → i ≠ b → c i < 0)
    (x : Fin k → ℝ) (hgen : Generic X x)
    (hx : x ∈ convexHull ℝ (X '' {i | i ≠ a})) :
    dualVolume (hull X) x = simplexForm (X ∘ a.succAbove) x + simplexForm (X ∘ b.succAbove) x := by
  let y := X ∘ b.succAbove
  let S := X '' {i | i ≠ a}
  have hD : (homog y).det ≠ 0 := dual_omit_det X hgp b
  obtain ⟨q,hql⟩ : ∃ q, b.succAbove q=a := by
    have hm : a ∈ Set.range b.succAbove := by simpa [Fin.range_succAbove] using hab
    exact hm
  have hSl : ∀ p ∈ S, bary y p q ≤ 0 ∧ ∀ i, i ≠ q → 0 ≤ bary y p i := by
    rintro p ⟨r,hra,rfl⟩
    by_cases hrb : r=b
    · subst r
      have he (i) : bary y (X b) i = -c (b.succAbove i) / c b :=
        dual_omitted_bary X c hc0 hcX b hb.ne' hD i
      constructor
      · rw [he,hql]
        exact (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hb).le
      · intro i hi
        rw [he]
        have hia : b.succAbove i ≠ a := by
          intro h
          exact hi (Fin.succAbove_right_injective (h.trans hql.symm))
        exact div_nonneg (neg_nonneg.mpr (hrest _ hia (Fin.succAbove_ne _ _)).le) hb.le
    · obtain ⟨l,hl⟩ : ∃ l, b.succAbove l=r := by
        have hm : r ∈ Set.range b.succAbove := by simpa [Fin.range_succAbove] using hrb
        exact hm
      have hlq : l ≠ q := by intro he; exact hra (hl.symm.trans (he ▸ hql))
      have hxyl : X r=y l := by simp [y,hl]
      rw [hxyl]
      constructor
      · rw [dual_bary_vertex y hD q l, if_neg hlq.symm]
      · intro i _
        rw [dual_bary_vertex y hD i l]
        split_ifs <;> norm_num
  have hnonpos : bary y x q ≤ 0 := by
    refine convexHull_min (t := {p | bary y p q ≤ 0}) (fun p hp => (hSl p hp).1) ?_ hx
    intro p hp r hr t s ht hs hts
    change bary y (t • p + s • r) q ≤ 0
    rw [dual_bary_mix y hD p r t s hts]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hp) (mul_nonpos_of_nonneg_of_nonpos hs hr)
  have hn (i) : bary y x i ≠ 0 := div_ne_zero
    (forms_generic_update X x hgen _ Fin.succAbove_right_injective i) hD
  have hq : bary y x q < 0 := lt_of_le_of_ne hnonpos (hn q)
  have hpos : ∀ i, i ≠ q → 0 < bary y x i := by
    intro i hi
    have hnn : 0 ≤ bary y x i := by
      refine convexHull_min (t := {p | 0 ≤ bary y p i}) (fun p hp => (hSl p hp).2 i hi) ?_ hx
      intro p hp r hr t s ht hs hts
      change 0 ≤ bary y (t • p + s • r) i
      rw [dual_bary_mix y hD p r t s hts]
      exact add_nonneg (mul_nonneg ht hp) (mul_nonneg hs hr)
    exact lt_of_le_of_ne hnn (Ne.symm (hn i))
  have hy : ∀ i, i ≠ q → y i ∈ S := by
    intro i hi
    refine ⟨b.succAbove i, ?_, rfl⟩
    intro he
    exact hi (Fin.succAbove_right_injective (he.trans hql.symm))
  have hxI : x ∈ interior (convexHull ℝ S) := by
    change x ∈ interior (convexHull ℝ (X '' {i | i ≠ a}))
    rw [← dual_range_omit]
    exact dual_omit_interior X hgp x hgen a (by rwa [dual_range_omit])
  have hv := dual_volume_cap S y x hD q hq hpos hy hSl hxI
  have hya : y q=X a := by simp [y,hql]
  rw [hya,dual_insert_omit,dual_omit_simplex X hgp x hgen a hx] at hv
  exact hv

lemma dual_circuit_single (X : Config (k+2) k) (hgp : GeneralPosition X)
    (c : Fin (k+2) → ℝ) (hc0 : ∑ i, c i=0) (hcX : ∑ i, c i • X i=0)
    (a : Fin (k+2)) (ha : 0 < c a) (hrest : ∀ i, i ≠ a → c i < 0)
    (x : Fin k → ℝ) (hgen : Generic X x) (hx : x ∈ hull X) :
    dualVolume (hull X) x = simplexForm (X ∘ a.succAbove) x := by
  have hD := dual_omit_det X hgp a
  have hm : X a ∈ convexHull ℝ (X '' {i | i ≠ a}) := by
    rw [← dual_range_omit, dual_bary_hull _ hD]
    intro i
    rw [dual_omitted_bary X c hc0 hcX a ha.ne' hD i]
    exact div_nonneg (neg_nonneg.mpr (hrest _ (Fin.succAbove_ne _ _)).le) ha.le
  have he : hull X = convexHull ℝ (X '' {i | i ≠ a}) := by
    apply Set.Subset.antisymm
    · apply convexHull_min ?_ (convex_convexHull ℝ _)
      rintro p ⟨i,rfl⟩
      by_cases hi : i=a
      · simpa [hi] using hm
      · exact subset_convexHull ℝ _ ⟨i,hi,rfl⟩
    · apply convexHull_mono
      rintro p ⟨i,hi,rfl⟩
      exact Set.mem_range_self i
  rw [he] at hx ⊢
  exact dual_omit_simplex X hgp x hgen a hx

/-- Circuits with at most two positive coefficients reduce to one simplex or one cap. -/
lemma dual_circuit_sparse (X : Config (k+2) k) (hgp : GeneralPosition X)
    (c : Fin (k+2) → ℝ) (hc0 : ∑ i, c i=0) (hcX : ∑ i, c i • X i=0)
    (hcn : ∀ i, c i ≠ 0) (hp : ∃ i, 0 < c i)
    (hcard : (Finset.univ.filter fun i => 0 < c i).card ≤ 2)
    (x : Fin k → ℝ) (hgen : Generic X x) (hx : x ∈ hull X) :
    dualVolume (hull X) x = ∑ j ∈ Finset.univ.filter (fun i => 0 < c i),
      simplexForm (X ∘ j.succAbove) x := by
  classical
  let P := Finset.univ.filter fun i => 0 < c i
  have hPn : P.Nonempty := by obtain ⟨i,hi⟩ := hp; exact ⟨i,by simp [P,hi]⟩
  have hpc : P.card ≤ 2 := hcard
  have hc : P.card=1 ∨ P.card=2 := by have := Finset.card_pos.mpr hPn; omega
  rcases hc with hc | hc
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hap : 0 < c a := by have : a ∈ P := ha ▸ Finset.mem_singleton_self a; simpa [P] using this
    have hr (i) (hi : i ≠ a) : c i < 0 := by
      have hn : i ∉ P := by simp [ha,hi]
      have hle : c i ≤ 0 := by simpa [P] using hn
      exact lt_of_le_of_ne hle (hcn i)
    have he := dual_circuit_single X hgp c hc0 hcX a hap hr x hgen hx
    change dualVolume (hull X) x = ∑ j ∈ P, _
    rw [ha]
    simpa using he
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
    have ha : 0 < c a := by have : a ∈ P := he ▸ Finset.mem_insert_self a {b}; simpa [P] using this
    have hb : 0 < c b := by
      have hm : b ∈ P := by rw [he]; simp
      simpa [P] using hm
    have hr (i) (hia : i ≠ a) (hib : i ≠ b) : c i < 0 := by
      have hn : i ∉ P := by simp [he,hia,hib]
      have hle : c i ≤ 0 := by simpa [P] using hn
      exact lt_of_le_of_ne hle (hcn i)
    obtain ⟨j,hj,hjx⟩ := forms_omit_exists X c hc0 hcX hp x hx
    have hjP : j ∈ P := by simp [P,hj]
    have hja : j=a ∨ j=b := by simpa [he] using hjP
    change dualVolume (hull X) x = ∑ j ∈ P, _
    rw [he, Finset.sum_pair hab]
    rcases hja with hja | hjb
    · subst j
      exact dual_circuit_pair X hgp c hc0 hcX a b hab ha hb hr x hgen hjx
    · subst j
      simpa only [add_comm (simplexForm (X ∘ b.succAbove) x) (simplexForm (X ∘ a.succAbove) x)] using
        dual_circuit_pair X hgp c hc0 hcX b a hab.symm hb ha (fun i hib hia => hr i hia hib) x hgen hjx

end Laminar
