/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDual
import Laminar.ColourThin
import Laminar.ColourExtend

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- An endpoint-marked stacking grown only at its two ends. -/
inductive ColourPath : Finset (Fin n) → Finset (Finset (Fin n)) → Finset (Fin n) → Finset (Fin n) → Prop
  | tile {T : Finset (Fin n)} : T.card = 4 → ColourPath T {T} T T
  | left {S F A B : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n} :
      ColourPath S K A B → p ∉ S → F.card = 3 → (∃! T, T ∈ K ∧ F ⊆ T) → F ⊆ A →
      ColourPath (insert p S) (insert (insert p F) K) (insert p F) B
  | right {S F A B : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n} :
      ColourPath S K A B → p ∉ S → F.card = 3 → (∃! T, T ∈ K ∧ F ⊆ T) → F ⊆ B →
      ColourPath (insert p S) (insert (insert p F) K) A (insert p F)

lemma ColourPath.stacked {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourPath S K A B) : TetStack S K := by
  induction h with
  | tile hc => exact TetStack.tile hc
  | left h hp hF hu hFA ih => exact TetStack.stack ih hp hF hu
  | right h hp hF hu hFB ih => exact TetStack.stack ih hp hF hu

lemma ColourPath.ends_mem {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourPath S K A B) : A ∈ K ∧ B ∈ K := by
  induction h with
  | tile hc => simp
  | left h hp hF hu hFA ih => exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ih.2⟩
  | right h hp hF hu hFB ih => exact ⟨Finset.mem_insert_of_mem ih.1, Finset.mem_insert_self _ _⟩

lemma ColourPath.reverse {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourPath S K A B) : ColourPath S K B A := by
  induction h with
  | tile hc => exact ColourPath.tile hc
  | left h hp hF hu hFA ih => exact ColourPath.right ih hp hF hu hFA
  | right h hp hF hu hFB ih => exact ColourPath.left ih hp hF hu hFB

lemma ColourPath.degree {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : ColourPath S K A B) : ∀ T ∈ K,
      tileDegree K T = (if T = A then 0 else 1) + (if T = B then 0 else 1) := by
  classical
  induction h with
  | tile hc => intro T hT; have := Finset.mem_singleton.mp hT; subst T; simp [tileDegree]
  | @left S F A B K p h hp hF hu hFA ih =>
    have hstack := h.stacked
    obtain ⟨U, hU, hu'⟩ := hu
    have hAU := hu' A ⟨h.ends_mem.1, hFA⟩
    subst U
    have hnew : insert p F ∉ K := fun hm => hp (hstack.tile_subset _ hm (by simp))
    have hnB : insert p F ≠ B := fun he => hnew (he.symm ▸ h.ends_mem.2)
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · rw [colour_stack_new_degree hstack hp hF ⟨_, hU, hu'⟩]
      simp [hnB]
    · have hTnew : T ≠ insert p F := fun he => hnew (he ▸ hT)
      rw [colour_stack_old_degree hstack hp hF h.ends_mem.1 hFA hu' hT, ih T hT]
      simp only [if_neg hTnew]
      split_ifs <;> omega
  | @right S F A B K p h hp hF hu hFB ih =>
    have hstack := h.stacked
    obtain ⟨U, hU, hu'⟩ := hu
    have hBU := hu' B ⟨h.ends_mem.2, hFB⟩
    subst U
    have hnew : insert p F ∉ K := fun hm => hp (hstack.tile_subset _ hm (by simp))
    have hnA : insert p F ≠ A := fun he => hnew (he.symm ▸ h.ends_mem.1)
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · rw [colour_stack_new_degree hstack hp hF ⟨_, hU, hu'⟩]
      simp [hnA]
    · have hTnew : T ≠ insert p F := fun he => hnew (he ▸ hT)
      rw [colour_stack_old_degree hstack hp hF h.ends_mem.2 hFB hu' hT, ih T hT]
      simp only [if_neg hTnew]
      split_ifs <;> omega

lemma TetStack.thin_path {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) (ht : Thin K c) :
    ∃ A B, ColourPath S K A B := by
  classical
  induction h with
  | tile hcard => exact ⟨_, _, ColourPath.tile hcard⟩
  | @stack S F K p h hp hF hu ih =>
    have hcK := (balanced_insert_iff.mp hc).1
    have htK := ht.mono (Finset.subset_insert _ _)
    obtain ⟨A, B, hpath⟩ := ih hcK htK
    obtain ⟨U, ⟨hU, hFU⟩, hu'⟩ := hu
    have hstack := TetStack.stack h hp hF ⟨U, ⟨hU, hFU⟩, hu'⟩
    have hdeg := hstack.degree_le_two ⟨c, hc, ht⟩ U (Finset.mem_insert_of_mem hU)
    rw [colour_stack_old_degree h hp hF hU hFU hu' hU, if_pos rfl, hpath.degree U hU] at hdeg
    have hend : U = A ∨ U = B := by
      by_contra! hn
      simp [hn.1, hn.2] at hdeg
    rcases hend with rfl | rfl
    · exact ⟨insert p F, B, ColourPath.left hpath hp hF ⟨U, ⟨hU, hFU⟩, hu'⟩ hFU⟩
    · exact ⟨A, insert p F, ColourPath.right hpath hp hF ⟨U, ⟨hU, hFU⟩, hu'⟩ hFU⟩

end Laminar
