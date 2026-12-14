/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskLevel

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma disk_weights_unique (X : Config n 3) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hT : T.card ≤ 4) {w v : Fin n → ℝ}
    (hw : ∑ a ∈ T, w a = ∑ a ∈ T, v a)
    (hx : ∑ a ∈ T, w a • X a = ∑ a ∈ T, v a • X a) :
    ∀ a ∈ T, w a = v a := by
  have hw' : ∑ a : T, w a = ∑ a : T, v a := by simpa only [← Finset.sum_attach T w, ← Finset.sum_attach T v, Finset.univ_eq_attach] using hw
  have hx' : ∑ a : T, w a • X a = ∑ a : T, v a • X a := by simpa only [← Finset.sum_attach T (fun a => w a • X a), ← Finset.sum_attach T (fun a => v a • X a), Finset.univ_eq_attach] using hx
  intro a ha
  exact (hgp T hT).eq_of_sum_eq_sum hw' hx' ⟨a,ha⟩ (Finset.mem_univ _)

def diskMidWeight (a b : Fin n) (i : Fin n) : ℝ :=
  (if i = a then 1 / 2 else 0) + (if i = b then 1 / 2 else 0)

lemma diskMidWeight_sum {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) :
    ∑ i ∈ T, diskMidWeight a b i = 1 := by
  classical
  simp [diskMidWeight, Finset.sum_add_distrib, ha, hb]
  <;> norm_num

lemma diskMidWeight_point (X : Config n 3) {T : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) :
    ∑ i ∈ T, diskMidWeight a b i • X i = midpoint ℝ (X a) (X b) := by
  classical
  simp [diskMidWeight, add_smul, Finset.sum_add_distrib, ha, hb, midpoint_eq_smul_add]

lemma disk_midpoint_injective (X : Config n 3) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hT : T.card ≤ 4) {c : Fin n → Bool} :
    Set.InjOn (fun ab : Fin n × Fin n => midpoint ℝ (X ab.1) (X ab.2))
      ((↑(T.filter fun a => c a = true) : Set (Fin n)) ×ˢ ↑(T.filter fun b => c b = false)) := by
  classical
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨d,e⟩ ⟨hd,he⟩ hq
  obtain ⟨ha,hca⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hcb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hd,hcd⟩ := Finset.mem_filter.mp hd
  obtain ⟨he,hce⟩ := Finset.mem_filter.mp he
  have hweights := disk_weights_unique X hgp hT
    ((diskMidWeight_sum ha hb).trans (diskMidWeight_sum hd he).symm)
    ((diskMidWeight_point X ha hb).trans (hq.trans (diskMidWeight_point X hd he).symm))
  have hab : a ≠ b := by intro heq; rw [heq,hcb] at hca; contradiction
  have hae : a ≠ e := by intro heq; rw [heq,hce] at hca; contradiction
  have hbd : b ≠ d := by intro heq; rw [heq,hcd] at hcb; contradiction
  apply Prod.ext
  · by_contra hne
    have hh := hweights a ha
    norm_num [diskMidWeight, hab, hae, hne] at hh
  · by_contra hne
    have hh := hweights b hb
    norm_num [diskMidWeight, Ne.symm hab, hbd, hne] at hh

lemma disk_midpoint_extreme (X : Config n 3) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hT : T.card ≤ 4) {c : Fin n → Bool} {a b : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hca : c a = true) (hcb : c b = false) :
    midpoint ℝ (X a) (X b) ∈ (tileLevel X T c).extremePoints ℝ := by
  classical
  have hab : a ≠ b := by intro heq; rw [heq,hcb] at hca; contradiction
  refine ⟨disk_midpoint_level X ha hb hca hcb, ?_⟩
  rintro x ⟨w, hw, hw1, hwc, hx⟩ y ⟨v, hv, hv1, hvc, hy⟩ hxy
  obtain ⟨r,s,hr,hs,hrs,heq⟩ := hxy
  have hsum : ∑ i ∈ T, (r * w i + s * v i) = ∑ i ∈ T, diskMidWeight a b i := by
    rw [diskMidWeight_sum ha hb]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv1, hrs]
  have hpoint : ∑ i ∈ T, (r * w i + s * v i) • X i = ∑ i ∈ T, diskMidWeight a b i • X i := by
    rw [diskMidWeight_point X ha hb]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hx, ← hy]
    exact heq
  have hu := disk_weights_unique X hgp hT hsum hpoint
  have hz : ∀ i ∈ T, i ≠ a → i ≠ b → w i = 0 := by
    intro i hi hia hib
    have hh := hu i hi
    simp only [diskMidWeight, if_neg hia, if_neg hib, add_zero] at hh
    have hwi := hw i hi
    have hvi := hv i hi
    nlinarith [mul_nonneg hs.le hvi]
  have hwa : w a = 1 / 2 := by
    rw [← hwc]
    symm
    apply Finset.sum_eq_single a
    · intro i hi hia
      apply hz i (Finset.mem_filter.mp hi).1 hia
      intro he
      have hc := (Finset.mem_filter.mp hi).2
      rw [he,hcb] at hc
      contradiction
    · simp [ha, hca]
  have hfalse : ∑ i ∈ T.filter (fun i => c i = false), w i = 1 / 2 := by
    have hh := Finset.sum_filter_add_sum_filter_not T (fun i => c i = true) w
    simp only [Bool.not_eq_true] at hh
    linarith
  have hwb : w b = 1 / 2 := by
    rw [← hfalse]
    symm
    apply Finset.sum_eq_single b
    · intro i hi hib
      apply hz i (Finset.mem_filter.mp hi).1 ?_ hib
      intro he
      have hc := (Finset.mem_filter.mp hi).2
      rw [he,hca] at hc
      contradiction
    · simp [hb, hcb]
  rw [hx, ← diskMidWeight_point X ha hb]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  by_cases hia : i = a
  · subst i; simp [diskMidWeight, hab, hwa]
  by_cases hib : i = b
  · subst i; simp [diskMidWeight, Ne.symm hab, hwb]
  simp [diskMidWeight, hia, hib, hz i hi hia hib]

theorem tileLevel_eq_convexHull (X : Config n 3) (hgp : GeneralPosition X) {c : Fin n → Bool}
    {T : Finset (Fin n)} (hT : T.card = 4) (hb : (T.filter fun a => c a = true).card = 2) :
    tileLevel X T c = convexHull ℝ (mixedMidpoints X T c) ∧ (mixedMidpoints X T c).ncard = 4 ∧
      mixedMidpoints X T c ⊆ (tileLevel X T c).extremePoints ℝ := by
  classical
  refine ⟨diskLevel_hull X T c, ?_, ?_⟩
  · have he : mixedMidpoints X T c =
        (fun ab : Fin n × Fin n => midpoint ℝ (X ab.1) (X ab.2)) ''
          ((↑(T.filter fun a => c a = true) : Set (Fin n)) ×ˢ ↑(T.filter fun b => c b = false)) := by
      ext q
      simp only [mixedMidpoints, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Finset.mem_coe,
        Finset.mem_filter, Prod.exists]
      aesop
    rw [he, (disk_midpoint_injective X hgp hT.le).ncard_image,
      Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_coe_finset, hb]
    have hh := Finset.card_filter_add_card_filter_not (s := T) (fun a => c a = true)
    simp only [Bool.not_eq_true, hb, hT] at hh
    omega
  · rintro q ⟨a,ha,b,hb,hca,hcb,rfl⟩
    exact disk_midpoint_extreme X hgp hT.le ha hb hca hcb

end Laminar
