/- SPDX-License-Identifier: Apache-2.0
Explicit alternating tie break on a one-label exchange. -/
import CyclicPoint.Layer1.Nonnegative
import CyclicPoint.Layer1.Graph
noncomputable section
open scoped BigOperators
open Classical
namespace CyclicPoint.Layer1
variable {n r : ℕ}
lemma exchangeFilterCard (K : Finset (Fin n)) (a b x : Fin n)
    (ha : a ∉ K) (hb : b ∉ K) (hab : a < b) (hx : x ∈ insert a K) :
    ((insert b K).filter (fun j => j < x ∨ (j = x ∧ a < x ∧ x < b))).card =
      ((insert a K).filter (fun j => j < x)).card := by
  have hbx : x ≠ b := by
    intro h; subst x
    simp only [Finset.mem_insert] at hx
    rcases hx with h | h
    · exact (ne_of_lt hab) h.symm
    · exact hb h
  by_cases hi : a < x ∧ x < b
  · have hxK : x ∈ K := (Finset.mem_insert.mp hx).resolve_left (ne_of_gt hi.1)
    have hleft : (insert b K).filter (fun j => j < x ∨ (j = x ∧ a < x ∧ x < b)) =
        insert x (K.filter (fun j => j < x)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hj : j = x
      · subst j; simp [hxK,hi]
      · by_cases hjb : j = b
        · subst j; simp [hb,not_lt_of_gt hi.2, hj]
        · tauto
    rw [hleft]
    have hright : (insert a K).filter (fun j => j < x) = insert a (K.filter (fun j => j < x)) := by
      simp [Finset.filter_insert,hi.1]
    rw [hright, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · exact fun h => ha (Finset.mem_filter.mp h).1
    · simp
  · have he : (a < x) = (b < x) := by
      apply propext
      constructor <;> intro h <;> omega
    have hp : (fun j => j < x ∨ (j = x ∧ a < x ∧ x < b)) = (fun j => j < x) := by
      funext j
      apply propext
      constructor
      · rintro (h | ⟨rfl,h₁,h₂⟩)
        · exact h
        · exact False.elim (hi ⟨h₁,h₂⟩)
      · exact Or.inl
    simp_rw [hp]
    simp only [Finset.filter_insert, he]
    split_ifs
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · exact fun h => ha (Finset.mem_filter.mp h).1
      · exact fun h => hb (Finset.mem_filter.mp h).1
    · rfl

lemma indexImage (I : Bases n r) : Finset.univ.image (TP.index I) = I.1 := by
  ext j
  constructor
  · rintro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact (I.1.orderIsoOfFin I.2 a).property
  · intro hj
    obtain ⟨a,ha⟩ := (I.1.orderIsoOfFin I.2).surjective ⟨j,hj⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,congrArg Subtype.val ha⟩

lemma indexFilterCard (I : Bases n r) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun a => p (TP.index I a))).card = (I.1.filter p).card := by
  have hi : Function.Injective (TP.index I) := (I.1.orderEmbOfFin I.2).injective
  rw [← Finset.card_image_of_injective _ hi, ← Finset.filter_image]
  rw [indexImage]

lemma indexPrefixCard (I : Bases n r) (a : Fin r) :
    (I.1.filter (fun j => j < TP.index I a)).card = a.val := by
  rw [← indexFilterCard I (fun j => j < TP.index I a)]
  have hs : Finset.univ.filter (fun b => TP.index I b < TP.index I a) = Finset.Iio a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact (I.1.orderEmbOfFin I.2).lt_iff_lt
  rw [hs, Fin.card_Iio]

lemma strictExchangeForward (he : Even r) (hr : 0 < r) (I J : Bases n r)
    (K : Finset (Fin n)) (a b : Fin n) (ha : a ∉ K) (hb : b ∉ K)
    (hab : a < b) (hI : I.1 = insert a K) (hJ : J.1 = insert b K) :
    0 < compound (signMatrix n) I J := by
  let x : Fin r → ℤ := fun p => (TP.index I p).val
  let y : Fin r → ℤ := fun q => (TP.index J q).val
  let e : Fin r → Bool := fun q =>
    if a < TP.index J q ∧ TP.index J q < b then false else true
  have hpred (p q : Fin r) : perturbed x y e q < 3*x p ↔
      TP.index J q < TP.index I p ∨
        (TP.index J q = TP.index I p ∧ a < TP.index I p ∧ TP.index I p < b) := by
    by_cases heq : TP.index I p = TP.index J q
    · have hc : ∃ c, x c = y q := ⟨p, by simp [x,y,heq]⟩
      simp only [perturbed, hc, if_true]
      dsimp [x,y,e]
      rw [heq]
      by_cases hi : a < TP.index J q ∧ TP.index J q < b
      · simp [hi]
      · simp [hi]
    · have hh := perturbBounds x y e q
      dsimp [x,y] at hh ⊢
      have hn : (TP.index I p).val ≠ (TP.index J q).val := fun h => heq (Fin.ext h)
      constructor
      · intro h; left; change (TP.index J q).val < (TP.index I p).val; omega
      · rintro (h | ⟨h,_,_⟩)
        · change (TP.index J q).val < (TP.index I p).val at h; omega
        · exact False.elim (heq h.symm)
  have halt : alternating (fun p => 3*x p) (perturbed x y e) := by
    left
    intro p
    unfold belowCount
    simp_rw [hpred]
    rw [indexFilterCard J (fun j => j < TP.index I p ∨
      (j = TP.index I p ∧ a < TP.index I p ∧ TP.index I p < b))]
    calc
      _ = (I.1.filter (fun j => j < TP.index I p)).card := by
        rw [hI,hJ]
        apply exchangeFilterCard K a b _ ha hb hab
        rw [← hI]
        exact (I.1.orderIsoOfFin I.2 p).property
      _ = p.val := indexPrefixCard I p
  have hx := labelStrict I
  have hy := labelStrict J
  have ht := perturbOrder x y hx hy e
  have hp : 0 < (orderedSign (fun p => 3*x p) (perturbed x y e)).det := by
    rw [disjointEven _ _ ht.1 ht.2.1 ht.2.2.1 he hr, if_pos halt]
    positivity
  unfold compound
  rw [signCoordinate, tieIdentity _ _ hx hy]
  unfold tieAverage
  apply div_pos _ (by positivity)
  apply Finset.sum_pos'
  · intro f _
    have hf := perturbOrder x y hx hy f
    exact orderedEvenNonnegative _ _ hf.1 hf.2.1 he
  · exact ⟨e,Finset.mem_univ e,hp⟩


lemma signSkew (n : ℕ) : (signMatrix n).transpose = -signMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, signMatrix]
  split_ifs <;> first | omega | norm_num

theorem strictEdge (he : Even r) (hr : 0 < r) (I J : Bases n r) (h : exchange I J) :
    0 < compound (signMatrix n) I J := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
  have hc : (J.1 \ I.1).card = 1 := (Finset.card_sdiff_comm (J.2.trans I.2.symm)).trans h
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
  have ha' : a ∈ I.1 ∧ a ∉ J.1 := Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
  have hb' : b ∈ J.1 ∧ b ∉ I.1 := Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)
  let K := I.1 ∩ J.1
  have hI : I.1 = insert a K := by
    ext z
    have hh := Finset.ext_iff.mp ha z
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hh
    simp only [K, Finset.mem_insert, Finset.mem_inter]
    by_cases hz : z = a
    · subst z; simp [ha'.1]
    · tauto
  have hJ : J.1 = insert b K := by
    ext z
    have hh := Finset.ext_iff.mp hb z
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hh
    simp only [K, Finset.mem_insert, Finset.mem_inter]
    by_cases hz : z = b
    · subst z; simp [hb'.1]
    · tauto
  have haK : a ∉ K := fun hh => ha'.2 (Finset.mem_inter.mp hh).2
  have hbK : b ∉ K := fun hh => hb'.2 (Finset.mem_inter.mp hh).1
  have hab : a ≠ b := by intro hh; subst b; exact ha'.2 hb'.1
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact strictExchangeForward he hr I J K a b haK hbK hab hI hJ
  · rw [evenSymmetric _ (signSkew n) he I J]
    exact strictExchangeForward he hr J I K b a hbK haK hba hJ hI
end CyclicPoint.Layer1
