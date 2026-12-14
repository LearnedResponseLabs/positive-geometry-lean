/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourPath
import Mathlib.Data.List.Chain

noncomputable section
namespace Laminar

/-- Membership has no gap along the list. -/
def ColourConvex {α : Type*} (P : α → Prop) (l : List α) : Prop :=
  ∀ a b c, [a, b, c].Sublist l → P a → P c → P b

lemma ColourConvex.reverse {α : Type*} {P : α → Prop} {l : List α}
    (h : ColourConvex P l) : ColourConvex P l.reverse := by
  intro a b c hs ha hc
  have hh : [c, b, a].Sublist l := by simpa using hs.reverse
  exact h c b a hh hc ha

lemma ColourConvex.cons {α : Type*} {P : α → Prop} {l : List α} {x : α}
    (h : ColourConvex P l)
    (hx : P x → (∀ a ∈ l, ¬P a) ∨ ∀ a ∈ l.head?, P a) : ColourConvex P (x :: l) := by
  intro a b c hs ha hc
  rcases List.cons_sublist_cons'.mp hs with hold | ⟨he, hbc⟩
  · exact h a b c hold ha hc
  · subst a
    rcases hx ha with hn | hh
    · exact False.elim (hn c (hbc.subset (by simp)) hc)
    · cases l with
      | nil => simp at hbc
      | cons y l =>
        have hy : P y := hh y (by simp)
        rcases List.cons_sublist_cons'.mp hbc with hrest | ⟨he, hrest⟩
        · exact h y b c (hrest.cons_cons y) hy hc
        · exact he.symm ▸ hy

variable {n : ℕ}

/-- An order of the dual path with the running-intersection property. -/
structure ColourOrder (S : Finset (Fin n)) (K : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) where
  tiles : List (Finset (Fin n))
  nodup : tiles.Nodup
  cover : tiles.toFinset = K
  first : tiles.head? = some A
  last : tiles.getLast? = some B
  adjacent : tiles.IsChain (fun T U => (T ∩ U).card = 3)
  convex : ∀ a, ColourConvex (fun T => a ∈ T) tiles
  supported : ∀ T ∈ tiles, T ⊆ S

lemma ColourOrder.ne_nil {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourOrder S K A B) : h.tiles ≠ [] := by
  intro he
  have hh := h.first
  simp [he] at hh

def ColourOrder.reverse {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourOrder S K A B) : ColourOrder S K B A where
  tiles := h.tiles.reverse
  nodup := List.nodup_reverse.mpr h.nodup
  cover := by simpa using h.cover
  first := by simpa using h.last
  last := by simpa using h.first
  adjacent := by simpa only [List.isChain_reverse, Finset.inter_comm] using h.adjacent
  convex a := (h.convex a).reverse
  supported T hT := h.supported T (List.mem_reverse.mp hT)

def ColourOrder.prepend {S F A B : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : ColourOrder S K A B) (hp : p ∉ S) (hF : F.card = 3) (hFA : F ⊆ A) :
    ColourOrder (insert p S) (insert (insert p F) K) (insert p F) B := by
  classical
  have hAm : A ∈ h.tiles := List.mem_of_mem_head? (h.first ▸ (by simp))
  have hpA : p ∉ A := fun hm => hp (h.supported A hAm hm)
  have hFS : F ⊆ S := hFA.trans (h.supported A hAm)
  have hnew : insert p F ∉ h.tiles := fun hm => hp (h.supported _ hm (by simp))
  refine ⟨insert p F :: h.tiles, by simpa using And.intro hnew h.nodup, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [h.cover]
  · simp [List.getLast?_cons, h.last]
  · apply h.adjacent.cons
    intro U hU
    have he : A = U := by simpa [h.first] using hU
    subst U
    have he : insert p F ∩ A = F := by ext a; simp only [Finset.mem_inter, Finset.mem_insert]; grind
    rw [he, hF]
  · intro a
    apply (h.convex a).cons
    intro ha
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      exact Or.inl (fun T hT hm => hp (h.supported T hT hm))
    · right
      intro U hU
      have he : A = U := by simpa [h.first] using hU
      exact he ▸ hFA ha
  · intro T hT
    rcases List.mem_cons.mp hT with he | hT
    · subst T
      exact Finset.insert_subset_insert p hFS
    · exact (h.supported T hT).trans (Finset.subset_insert _ _)

lemma ColourPath.ordered {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourPath S K A B) : Nonempty (ColourOrder S K A B) := by
  classical
  induction h with
  | @tile T hc =>
    refine ⟨⟨[T], by simp, by simp, rfl, rfl, List.IsChain.singleton _, ?_, ?_⟩⟩
    · intro a U V W hs
      have hh := hs.length_le
      simp at hh
    · intro U hU
      have he := List.mem_singleton.mp hU
      subst U
      exact Finset.Subset.refl _
  | left h hp hF hu hFA ih =>
    obtain ⟨o⟩ := ih
    exact ⟨o.prepend hp hF hFA⟩
  | right h hp hF hu hFB ih =>
    obtain ⟨o⟩ := ih
    exact ⟨(o.reverse.prepend hp hF hFB).reverse⟩

end Laminar
