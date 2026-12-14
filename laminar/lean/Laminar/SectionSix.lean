/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionBook

noncomputable section
open scoped Matrix BigOperators
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma section_book_facet (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    (e : Fin 6 ↪ Fin n) (hK : Stacking X S (sectionBookTiles e)) (j : Fin 3) :
    HullFaceIn X S (![{e 0,e 2,e 3},{e 0,e 3,e 4},{e 0,e 4,e 5}] j) := by
  classical
  have hcard : (![{e 0,e 2,e 3},{e 0,e 3,e 4},{e 0,e 4,e 5}] j : Finset (Fin n)).card = 3 := by
    fin_cases j <;> simp [e.injective.eq_iff]
  apply (hullFace_supporting X hcard).mpr
  apply (stacking_facets X hgp hK _).mpr
  refine ⟨hcard,![{e 0,e 1,e 2,e 3},{e 0,e 1,e 3,e 4},{e 0,e 1,e 4,e 5}] j,⟨?_,?_⟩,?_⟩
  · fin_cases j <;> simp [sectionBookTiles]
  · fin_cases j <;> simp [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  · intro T ⟨hT,hFT⟩
    simp only [sectionBookTiles,Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> fin_cases j <;>
      simp_all [Finset.insert_subset_iff,Finset.singleton_subset_iff,e.injective.eq_iff]

lemma section_circuit_affine (X : Config n k) (s : Fin (k+2) → Fin n)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : ∑ i, circuitCoeff X s i * g (X (s i)) = 0 := by
  calc
    _ = ∑ i, circuitCoeff X s i * ((fun j => g.linear (Pi.single j 1)) ⬝ᵥ X (s i) + g 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [section_affine_dot g (X (s i))]
    _ = 0 := circuit_affine_relation X s (fun j => g.linear (Pi.single j 1)) (g 0)

lemma section_not_separableOn (X : Config n k) (S : Finset (Fin n)) (col : Fin n → Bool)
    (s : Fin 5 → Fin n) (w : Fin 5 → ℝ) (hs : ∀ i, s i ∈ S)
    (hr : ∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∑ i, w i * g (X (s i)) = 0)
    (hw : ∀ i, (col (s i) = true → 0 < w i) ∧ (col (s i) = false → w i < 0)) :
    ¬ SeparableOn X S col := by
  rintro ⟨g,hg⟩
  have hp : 0 < ∑ i, w i * g (X (s i)) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    cases hi : col (s i) with
    | false => exact mul_pos_of_neg_of_neg ((hw i).2 hi) ((hg (s i) (hs i)).2 hi)
    | true => exact mul_pos ((hw i).1 hi) ((hg (s i) (hs i)).1 hi)
  linarith [hr g]

lemma section_book_blocked (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    (e : Fin 6 ↪ Fin n) (hS : S = Finset.univ.image e)
    (hK : Stacking X S (sectionBookTiles e)) :
    ∃ col : Fin n → Bool, Balanced (sectionBookTiles e) col ∧ ¬ SeparableOn X S col := by
  classical
  let s : Fin 5 → Fin n := e ∘ ![0,2,3,4,5]
  have hsi : Function.Injective s := e.injective.comp (by decide)
  have hn : 6 ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hc : ∀ i, circuitCoeff X s i ≠ 0 := by
    intro i
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    exact (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _
      (hsi.comp Fin.succAbove_right_injective)
  let w : Fin 5 → ℝ := fun i => circuitCoeff X s i / circuitCoeff X s 1
  have hw1 : w 1 = 1 := by simp [w,hc 1]
  have hw0 : w 0 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have hrel (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : ∑ i, w i * g (X (s i)) = 0 := by
    simp only [w,div_mul_eq_mul_div,← Finset.sum_div,section_circuit_affine,zero_div]
  have hmem (i : Fin 6) : e i ∈ S := by rw [hS]; exact Finset.mem_image.mpr ⟨i,by simp,rfl⟩
  obtain ⟨_,g0,hg0,hp0⟩ := section_book_facet X hgp e hK 0
  obtain ⟨_,g1,hg1,hp1⟩ := section_book_facet X hgp e hK 1
  obtain ⟨_,g2,hg2,hp2⟩ := section_book_facet X hgp e hK 2
  have hz00 := hg0 (e 0) (by simp)
  have hz02 := hg0 (e 2) (by simp)
  have hz03 := hg0 (e 3) (by simp)
  have hz10 := hg1 (e 0) (by simp)
  have hz13 := hg1 (e 3) (by simp)
  have hz14 := hg1 (e 4) (by simp)
  have hz20 := hg2 (e 0) (by simp)
  have hz24 := hg2 (e 4) (by simp)
  have hz25 := hg2 (e 5) (by simp)
  have h04 := hp0 (e 4) (hmem 4) (by simp [e.injective.eq_iff])
  have h05 := hp0 (e 5) (hmem 5) (by simp [e.injective.eq_iff])
  have h12 := hp1 (e 2) (hmem 2) (by simp [e.injective.eq_iff])
  have h15 := hp1 (e 5) (hmem 5) (by simp [e.injective.eq_iff])
  have h22 := hp2 (e 2) (hmem 2) (by simp [e.injective.eq_iff])
  have h23 := hp2 (e 3) (hmem 3) (by simp [e.injective.eq_iff])
  have hr0 := hrel g0
  have hr1 := hrel g1
  have hr2 := hrel g2
  norm_num [Fin.sum_univ_succ,s,hz00,hz02,hz03] at hr0
  norm_num [Fin.sum_univ_succ,s,hz10,hz13,hz14,hw1] at hr1
  norm_num [Fin.sum_univ_succ,s,hz20,hz24,hz25,hw1] at hr2
  change w 3 * g0 (X (e 4)) + w 4 * g0 (X (e 5)) = 0 at hr0
  change g1 (X (e 2)) + w 4 * g1 (X (e 5)) = 0 at hr1
  have hw4 : w 4 < 0 := by nlinarith
  have hw2 : w 2 < 0 := by nlinarith
  have hw3 : 0 < w 3 := by nlinarith
  let col : Fin n → Bool := fun a => decide
    (a = e 2 ∨ a = e 4 ∨ (a = e 0 ∧ 0 < w 0) ∨ (a = e 1 ∧ w 0 < 0))
  have hsign : ∀ i, (col (s i) = true → 0 < w i) ∧ (col (s i) = false → w i < 0) := by
    intro i
    rcases lt_or_gt_of_ne hw0 with h0 | h0
    · fin_cases i <;> simp [col,s,e.injective.eq_iff,h0,not_lt_of_ge h0.le,hw1,hw2,hw3,hw4]
    · fin_cases i <;> simp [col,s,e.injective.eq_iff,h0,not_lt_of_ge h0.le,hw1,hw2,hw3,hw4]
  refine ⟨col,?_,section_not_separableOn X S col s w (fun i => hmem _) hrel hsign⟩
  intro T hT
  simp only [sectionBookTiles,Finset.mem_insert,Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl <;> rcases lt_or_gt_of_ne hw0 with h0 | h0 <;>
    simp [col,Finset.filter_insert,Finset.filter_singleton,e.injective.eq_iff,h0,not_lt_of_ge h0.le]

/-- **The six-point lemma** (`prop:realizations`(c)). A stacking of six labels has a balanced colouring that is not
separable on them. -/
theorem six_point_blocked (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (hK : Stacking X S K) (hS : S.card = 6) :
    ∃ c : Fin n → Bool, Balanced K c ∧ ¬ SeparableOn X S c := by
  obtain ⟨e,heS,heK⟩ := section_tetStack_six (tetStack_of_stacking X hgp hK) hS
  subst K
  exact section_book_blocked X hgp e heS hK

lemma section_large_blocked (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (hK : Stacking X S K) (hS : 6 ≤ S.card) :
    ∃ c : Fin n → Bool, Balanced K c ∧ ¬ SeparableOn X S c := by
  classical
  revert hS
  induction hK with
  | simplex hc => intro hs; omega
  | @stack S F K p h hp hb ih =>
    intro hS
    by_cases he : (insert p S).card = 6
    · exact six_point_blocked X hgp (Stacking.stack h hp hb) he
    have hS6 : 6 ≤ S.card := by rw [Finset.card_insert_of_notMem hp] at hS he; omega
    obtain ⟨c,hc,hnc⟩ := ih hS6
    obtain ⟨hFc,T,⟨hT,hFT⟩,_⟩ := (stacking_facets X hgp h F).mp hb.1
    refine ⟨colourExtend p F c,hc.extend (tetStack_of_stacking X hgp h) hp hFc ⟨T,hT,hFT⟩,?_⟩
    rintro ⟨g,hg⟩
    apply hnc
    refine ⟨g,?_⟩
    intro a ha
    have hh := hg a (Finset.mem_insert_of_mem ha)
    simpa only [colourExtend_apply_ne (show a ≠ p from fun he => hp (he ▸ ha))] using hh

/-- **`prop:realizations`(c), last sentence (LTC-23).** For `n ≥ 6` no realization of a stacked fill has all its
balanced colourings separable. -/
theorem no_three_sections (X : Config n 3) (hn : 6 ≤ n) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) :
    ∃ c : Fin n → Bool, Balanced K c ∧ ¬ Separable X c := by
  obtain ⟨c,hc,hnc⟩ := section_large_blocked X hgp hK (by simpa using hn)
  refine ⟨c,hc,?_⟩
  intro hs
  obtain ⟨h,hh⟩ := (separable_iff_strictlySeparates X c).mp hs
  exact hnc ⟨h,fun i _ => hh i⟩

end Laminar
