/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionCount

noncomputable section
open scoped Matrix BigOperators
namespace Laminar
variable {n k : ℕ}

lemma section_separable_no_segment_triangle (X : Config n k) (col : Fin n → Bool)
    (hs : Separable X col) :
    ¬ ∃ a b c d e : Fin n, a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ col a = col b ∧ col c = col d ∧ col d = col e ∧
      col a ≠ col c ∧ (segment ℝ (X a) (X b) ∩ convexHull ℝ {X c, X d, X e}).Nonempty := by
  obtain ⟨h,hh⟩ := (separable_iff_strictlySeparates X col).mp hs
  rintro ⟨a,b,c,d,e,_,_,_,_,hab,hcd,hde,hac,q,hqab,hqcde⟩
  have hp : ∀ i, col i = true → 0 < h (X i) := fun i => (hh i).1
  have hn : ∀ i, col i = false → h (X i) < 0 := fun i => (hh i).2
  have hseg_pos (ha : col a = true) : 0 < h q :=
    ((convex_Ioi (0 : ℝ)).affine_preimage h).segment_subset
      (hp a ha) (hp b (hab.symm.trans ha)) hqab
  have hseg_neg (ha : col a = false) : h q < 0 :=
    ((convex_Iio (0 : ℝ)).affine_preimage h).segment_subset
      (hn a ha) (hn b (hab.symm.trans ha)) hqab
  have htri_pos (hc : col c = true) : 0 < h q := by
    apply convexHull_min (t := h ⁻¹' Set.Ioi 0) ?_ ((convex_Ioi (0 : ℝ)).affine_preimage h) hqcde
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp c hc
    · exact hp d (hcd.symm.trans hc)
    · exact hp e (hde.symm.trans (hcd.symm.trans hc))
  have htri_neg (hc : col c = false) : h q < 0 := by
    apply convexHull_min (t := h ⁻¹' Set.Iio 0) ?_ ((convex_Iio (0 : ℝ)).affine_preimage h) hqcde
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hn c hc
    · exact hn d (hcd.symm.trans hc)
    · exact hn e (hde.symm.trans (hcd.symm.trans hc))
  cases ha : col a <;> cases hc : col c
  · exact hac (ha.trans hc.symm)
  · linarith [hseg_neg ha,htri_pos hc]
  · linarith [hseg_pos ha,htri_neg hc]
  · exact hac (ha.trans hc.symm)

def sectionSignedLift (X : Config n k) (col : Fin n → Bool) (i : Fin n) : Fin (k+1) → ℝ :=
  if col i then Fin.cons 1 (X i) else -Fin.cons 1 (X i)

lemma section_zero_mem_signedHull (X : Config n k) (col : Fin n → Bool) (hs : ¬ Separable X col) :
    (0 : Fin (k+1) → ℝ) ∈ convexHull ℝ (Set.range (sectionSignedLift X col)) := by
  by_contra hz
  obtain ⟨f,u,hfu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((hull_isCompact (sectionSignedLift X col)).isClosed) hz
  have hpos (i : Fin n) : 0 < f (sectionSignedLift X col i) := by
    have hh := hf _ (subset_convexHull ℝ _ (Set.mem_range_self i))
    simpa only [map_zero] using lt_trans hfu hh
  apply hs
  refine ⟨fun j => f (Pi.single j.succ 1), f (Pi.single 0 1), ?_⟩
  intro i
  have he : f (Fin.cons 1 (X i)) = (fun j => f (Pi.single j.succ 1)) ⬝ᵥ X i + f (Pi.single 0 1) := by
    change f.toLinearMap (Fin.cons 1 (X i)) = _
    rw [section_linear_dot f.toLinearMap]
    simp [dotProduct, Fin.sum_univ_succ, add_comm]
  constructor
  · intro hi
    simpa only [sectionSignedLift,hi, Bool.true_eq_false, ↓reduceIte, he] using hpos i
  · intro hi
    have hh := hpos i
    simp only [sectionSignedLift,hi, Bool.false_eq_true, ↓reduceIte, map_neg, he] at hh
    linarith

lemma section_small_signed_dependence (X : Config n 3) (col : Fin n → Bool) (hs : ¬ Separable X col) :
    ∃ (ι : Type) (_ : Fintype ι) (lab : ι → Fin n) (w : ι → ℝ),
      Function.Injective lab ∧ Fintype.card ι ≤ 5 ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧ (∑ i, (if col (lab i) then w i else -w i) = 0) ∧
      (∑ i, (if col (lab i) then w i else -w i) • X (lab i) = 0) := by
  obtain ⟨ι,hi,z,w,hz,hiZ,hw,hw1,hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (section_zero_mem_signedHull X col hs)
  letI := hi
  choose lab hlab using fun i => hz (Set.mem_range_self i)
  have hl : Function.Injective lab := by
    intro i j hij
    apply hiZ.injective
    rw [← hlab i, ← hlab j, hij]
  have hcard : Fintype.card ι ≤ 5 := by
    have hh := hiZ.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    norm_num at hd
    omega
  refine ⟨ι,hi,lab,w,hl,hcard,hw,hw1,?_,?_⟩
  · have he := congrFun hwz 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hlab i]
    cases hc : col (lab i) <;> simp [sectionSignedLift,hc]
  · ext j
    have he := congrFun hwz j.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hlab i]
    cases hc : col (lab i) <;> simp [sectionSignedLift,hc]

lemma section_inter_hulls_card_two (X : Config n k) (hcp : ConvexPosition X)
    (A B : Finset (Fin n)) (hd : Disjoint A B)
    (hi : (convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n)))).Nonempty) :
    2 ≤ A.card := by
  classical
  obtain ⟨q,hqa,hqb⟩ := hi
  have hA : A.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [he] using hqa
  by_contra hlt
  have hcard : A.card = 1 := by have := Finset.card_pos.mpr hA; omega
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hcard
  have hq : q = X a := by simpa using hqa
  apply hcp a
  rw [← hq]
  apply convexHull_mono (Set.image_mono ?_) hqb
  intro b hb
  intro he
  exact Finset.disjoint_left.mp hd (by simp [he]) hb

lemma section_five_dependence {ι : Type} [Fintype ι] (X : Config n 3)
    (hgp : GeneralPosition X) (col : Fin n → Bool) (lab : ι → Fin n) (w : ι → ℝ)
    (hl : Function.Injective lab) (hcard : Fintype.card ι ≤ 5) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hs : ∑ i, (if col (lab i) then w i else -w i) = 0)
    (hx : ∑ i, (if col (lab i) then w i else -w i) • X (lab i) = 0) :
    Fintype.card ι = 5 := by
  classical
  have hne : Nonempty ι := by
    by_contra hn
    haveI : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hw1
  by_contra hc
  have hc4 : Fintype.card ι ≤ 4 := by omega
  let S := Finset.univ.image lab
  have hSc : S.card ≤ 4 := by simpa [S,Finset.card_image_of_injective _ hl] using hc4
  let e : ι ↪ S := ⟨fun i => ⟨lab i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,
    fun i j hij => hl (congrArg Subtype.val hij)⟩
  have hai : AffineIndependent ℝ (fun i => X (lab i)) := (hgp S hSc).comp_embedding e
  obtain ⟨i⟩ := hne
  have hz := hai.eq_zero_of_sum_eq_zero hs hx i (Finset.mem_univ i)
  cases he : col (lab i) <;> simp [he] at hz <;> linarith [hw i]

lemma section_small_hull_intersection (X : Config n 3) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (col : Fin n → Bool) (hs : ¬ Separable X col) :
    ∃ A B : Finset (Fin n), ((A.card = 2 ∧ B.card = 3) ∨ (A.card = 3 ∧ B.card = 2)) ∧
      (∀ i ∈ A, col i = true) ∧ (∀ i ∈ B, col i = false) ∧
      (convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n)))).Nonempty := by
  classical
  obtain ⟨ι,hi,lab,w,hl,hcard,hw,hw1,hsign,hx⟩ := section_small_signed_dependence X col hs
  letI := hi
  have hfive := section_five_dependence X hgp col lab w hl hcard hw hw1 hsign hx
  let P := Finset.univ.filter (fun i => col (lab i) = true)
  let N := Finset.univ.filter (fun i => col (lab i) = false)
  let A := P.image lab
  let B := N.image lab
  have hbal : (∑ i ∈ P, w i) = ∑ i ∈ N, w i := by
    simp only [Finset.sum_ite, Finset.sum_neg_distrib, Bool.not_eq_true] at hsign
    change (∑ i ∈ P, w i) + -(∑ i ∈ N, w i) = 0 at hsign
    linarith
  have hsum : (∑ i ∈ P, w i) + (∑ i ∈ N, w i) = 1 := by
    have hh := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => col (lab i) = true) w
    simpa only [Bool.not_eq_true, hw1] using hh
  have hmassP : ∑ i ∈ P, 2 * w i = 1 := by rw [← Finset.mul_sum]; linarith
  have hmassN : ∑ i ∈ N, 2 * w i = 1 := by rw [← Finset.mul_sum]; linarith
  have hxbal : (∑ i ∈ P, w i • X (lab i)) = ∑ i ∈ N, w i • X (lab i) := by
    simp only [ite_smul, neg_smul, Finset.sum_ite, Finset.sum_neg_distrib, Bool.not_eq_true] at hx
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hx)
  have hxbal2 : (∑ i ∈ P, (2 * w i) • X (lab i)) = ∑ i ∈ N, (2 * w i) • X (lab i) := by
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [hxbal]
  have hA : ∀ i ∈ A, col i = true := by
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hB : ∀ i ∈ B, col i = false := by
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he := (hA i hi).symm.trans (hB i hj)
    contradiction
  have hinter : (convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n)))).Nonempty := by
    refine ⟨∑ i ∈ P, (2 * w i) • X (lab i), ?_, ?_⟩
    · apply (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (by norm_num) (hw i).le) hmassP
      intro i hi
      exact subset_convexHull ℝ _ ⟨lab i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩
    · rw [hxbal2]
      apply (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (by norm_num) (hw i).le) hmassN
      intro i hi
      exact subset_convexHull ℝ _ ⟨lab i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩
  have hcardAB : A.card + B.card = 5 := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => col (lab i) = true)
    simpa only [A,B,Finset.card_image_of_injective _ hl,Bool.not_eq_true,Finset.card_univ,hfive] using hh
  have hcardA := section_inter_hulls_card_two X hcp A B hAB hinter
  have hcardB := section_inter_hulls_card_two X hcp B A hAB.symm (by simpa [Set.inter_comm] using hinter)
  exact ⟨A,B,by omega,hA,hB,hinter⟩

lemma section_pair_triangle_of_hulls (X : Config n k) (col : Fin n → Bool)
    {A B : Finset (Fin n)} (hA : A.card = 2) (hB : B.card = 3) {u v : Bool} (huv : u ≠ v)
    (hcolA : ∀ i ∈ A, col i = u) (hcolB : ∀ i ∈ B, col i = v)
    (hi : (convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n)))).Nonempty) :
    ∃ a b c d e : Fin n, a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ col a = col b ∧ col c = col d ∧ col d = col e ∧
      col a ≠ col c ∧ (segment ℝ (X a) (X b) ∩ convexHull ℝ {X c, X d, X e}).Nonempty := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨c,d,e,hcd,hce,hde,rfl⟩ := Finset.card_eq_three.mp hB
  refine ⟨a,b,c,d,e,hab,hcd,hce,hde,
    (hcolA a (by simp)).trans (hcolA b (by simp)).symm,
    (hcolB c (by simp)).trans (hcolB d (by simp)).symm,
    (hcolB d (by simp)).trans (hcolB e (by simp)).symm,?_,?_⟩
  · simpa only [hcolA a (by simp),hcolB c (by simp)] using huv
  · simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
      convexHull_pair] using hi

/-- **`prop:sections`, last sentence (LTC-19).** For points in general and convex position in `ℝ³`, a colouring is
strictly separable iff no segment joining two points of one colour meets a triangle spanned by three points of the
other (Kirchberger's theorem with general position). -/
theorem separable_iff_no_segment_triangle (X : Config n 3) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (col : Fin n → Bool) :
    Separable X col ↔
      ¬ ∃ a b c d e : Fin n, a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ col a = col b ∧ col c = col d ∧ col d = col e ∧
        col a ≠ col c ∧ (segment ℝ (X a) (X b) ∩ convexHull ℝ {X c, X d, X e}).Nonempty := by
  constructor
  · exact section_separable_no_segment_triangle X col
  · intro hn
    by_contra hs
    obtain ⟨A,B,hcard,hA,hB,hi⟩ := section_small_hull_intersection X hgp hcp col hs
    apply hn
    rcases hcard with hcard | hcard
    · exact section_pair_triangle_of_hulls X col hcard.1 hcard.2 (by decide) hA hB hi
    · exact section_pair_triangle_of_hulls X col hcard.2 hcard.1 (by decide) hB hA
        (by simpa only [Set.inter_comm] using hi)

end Laminar
