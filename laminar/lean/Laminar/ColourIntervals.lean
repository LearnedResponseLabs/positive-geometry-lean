/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourOrder

noncomputable section
namespace Laminar

lemma ColourConvex.tail {α : Type*} {P : α → Prop} {x : α} {l : List α}
    (h : ColourConvex P (x :: l)) : ColourConvex P l := by
  intro a b c hs ha hc
  exact h a b c (hs.cons x) ha hc

lemma ColourConvex.and {α : Type*} {P Q : α → Prop} {l : List α}
    (hP : ColourConvex P l) (hQ : ColourConvex Q l) : ColourConvex (fun a => P a ∧ Q a) l := by
  intro a b c hs ha hc
  exact ⟨hP a b c hs ha.1 hc.1, hQ a b c hs ha.2 hc.2⟩

lemma ColourConvex.filter_length_le_two {α : Type*} {P : α → Prop} [DecidablePred P]
    {l : List α} (h : ColourConvex P l)
    (hn : ∀ left a b c right, l = left ++ a :: b :: c :: right → ¬(P a ∧ P b ∧ P c)) :
    (l.filter fun a => decide (P a)).length ≤ 2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : P x
    · cases l with
      | nil => simp [hx]
      | cons y l =>
        by_cases hy : P y
        · cases l with
          | nil => simp [hx, hy]
          | cons z l =>
            have hz : ¬P z := fun hz => hn [] x y z l rfl ⟨hx, hy, hz⟩
            have hrest : ∀ a ∈ l, ¬P a := by
              intro a ha hpa
              have hs : [x, z, a].Sublist (x :: y :: z :: l) :=
                (((List.singleton_sublist.mpr ha).cons_cons z).cons y).cons_cons x
              exact hz (h x z a hs hx hpa)
            have hf : l.filter (fun a => decide (P a)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              simpa using hrest
            simp [hx, hy, hz, hf]
        · have hrest : ∀ a ∈ l, ¬P a := by
            intro a ha hpa
            have hs : [x, y, a].Sublist (x :: y :: l) :=
              ((List.singleton_sublist.mpr ha).cons_cons y).cons_cons x
            exact hy (h x y a hs hx hpa)
          have hf : l.filter (fun a => decide (P a)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            simpa using hrest
          simp [hx, hy, hf]
    · have htail := ih h.tail (by
        intro left a b c right he
        apply hn (x :: left) a b c right
        simp [he])
      simpa [hx] using htail

variable {n : ℕ}

lemma ColourOrder.thin_of_triples {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (o : ColourOrder S K A B) {c : Fin n → Bool}
    (ht : ∀ left U V W right, o.tiles = left ++ U :: V :: W :: right →
      ∀ a b, a ≠ b → c a = c b → ¬(a ∈ U ∧ b ∈ U ∧ a ∈ V ∧ b ∈ V ∧ a ∈ W ∧ b ∈ W)) :
    Thin K c := by
  classical
  intro a b hab hc
  have hp := (o.convex a).and (o.convex b)
  have hh := hp.filter_length_le_two (by
    intro left U V W right he hm
    exact ht left U V W right he a b hab hc ⟨hm.1.1, hm.1.2, hm.2.1.1, hm.2.1.2, hm.2.2.1, hm.2.2.2⟩)
  have hn : (o.tiles.filter fun T => decide (a ∈ T ∧ b ∈ T)).Nodup := o.nodup.filter _
  have he : (K.filter fun T => a ∈ T ∧ b ∈ T) =
      (o.tiles.filter fun T => decide (a ∈ T ∧ b ∈ T)).toFinset := by
    ext T
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    have hm : T ∈ K ↔ T ∈ o.tiles := by
      simpa only [List.mem_toFinset] using (iff_of_eq (congrArg (fun L => T ∈ L) o.cover)).symm
    rw [hm]
  rw [he, List.toFinset_card_of_nodup hn]
  exact hh

lemma Thin.no_triple {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    {c : Fin n → Bool} (ht : Thin K c) (o : ColourOrder S K A B)
    {left right : List (Finset (Fin n))} {U V W : Finset (Fin n)}
    (he : o.tiles = left ++ U :: V :: W :: right) {a b : Fin n} (hab : a ≠ b) (hc : c a = c b) :
    ¬(a ∈ U ∧ b ∈ U ∧ a ∈ V ∧ b ∈ V ∧ a ∈ W ∧ b ∈ W) := by
  classical
  intro hm
  have hn : (U :: V :: W :: right).Nodup := (List.nodup_append.mp (he ▸ o.nodup)).2.1
  have hUV : U ≠ V := fun hh => (List.nodup_cons.mp hn).1 (by simp [hh])
  have hUW : U ≠ W := fun hh => (List.nodup_cons.mp hn).1 (by simp [hh])
  have hVW : V ≠ W := fun hh => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [hh])
  have hmem : ∀ T ∈ ({U, V, W} : Finset (Finset (Fin n))), T ∈ K := by
    intro T hT
    have hTl : T ∈ o.tiles := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> simp [he]
    exact o.cover ▸ List.mem_toFinset.mpr hTl
  have hsub : ({U, V, W} : Finset (Finset (Fin n))) ⊆ K.filter (fun T => a ∈ T ∧ b ∈ T) := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨hmem T hT, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨hm.1, hm.2.1⟩
    · exact ⟨hm.2.2.1, hm.2.2.2.1⟩
    · exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  have hcard := Finset.card_le_card hsub
  have hbound := ht a b hab hc
  have hthree : ({U, V, W} : Finset (Finset (Fin n))).card = 3 := by simp [hUV, hUW, hVW]
  rw [hthree] at hcard
  omega

end Laminar
