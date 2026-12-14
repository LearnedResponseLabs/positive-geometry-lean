/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourBasic

noncomputable section
namespace Laminar
variable {n : ℕ}

def colourFaces (r : ℕ) (K : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  K.biUnion fun T => T.powersetCard r

def colourNewFaces (r : ℕ) (F : Finset (Fin n)) (p : Fin n) : Finset (Finset (Fin n)) :=
  (F.powersetCard r).image (insert p)

@[simp] lemma mem_colourFaces {r : ℕ} {K : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ colourFaces r K ↔ A.card = r ∧ ∃ T ∈ K, A ⊆ T := by
  classical
  simp only [colourFaces, Finset.mem_biUnion, Finset.mem_powersetCard]
  aesop

lemma colourNewFaces_spec {r : ℕ} {F A : Finset (Fin n)} {p : Fin n} (hp : p ∉ F) :
    A ∈ colourNewFaces r F p ↔ p ∈ A ∧ A ⊆ insert p F ∧ A.card = r + 1 := by
  classical
  constructor
  · intro hm
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hBF, hBc⟩ := Finset.mem_powersetCard.mp hB
    exact ⟨by simp, Finset.insert_subset_insert _ hBF, by
      rw [Finset.card_insert_of_notMem (fun hb => hp (hBF hb)), hBc]⟩
  · rintro ⟨hpA, hAF, hAc⟩
    apply Finset.mem_image.mpr
    refine ⟨A.erase p, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hpA⟩
    · intro x hx
      have hh := hAF (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp hh).resolve_left (Finset.ne_of_mem_erase hx)
    · rw [Finset.card_erase_of_mem hpA, hAc]
      omega

lemma colourNewFaces_card {r : ℕ} {F : Finset (Fin n)} {p : Fin n} (hp : p ∉ F) :
    (colourNewFaces r F p).card = F.card.choose r := by
  classical
  rw [colourNewFaces, Finset.card_image_iff.mpr, Finset.card_powersetCard]
  intro A hA B hB he
  have hpA : p ∉ A := fun hm => hp ((Finset.mem_powersetCard.mp hA).1 hm)
  have hpB : p ∉ B := fun hm => hp ((Finset.mem_powersetCard.mp hB).1 hm)
  simpa [hpA, hpB] using congrArg (fun C : Finset (Fin n) => C.erase p) he

lemma colourFaces_stack {r : ℕ} {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : ∃ T ∈ K, F ⊆ T) :
    colourFaces (r + 1) (insert (insert p F) K) = colourFaces (r + 1) K ∪ colourNewFaces r F p := by
  classical
  obtain ⟨U, hUK, hFU⟩ := hF
  have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
  ext A
  rw [Finset.mem_union, mem_colourFaces, mem_colourFaces, colourNewFaces_spec hpF]
  constructor
  · rintro ⟨hAc, T, hT, hAT⟩
    rcases Finset.mem_insert.mp hT with rfl | hT
    · by_cases hpA : p ∈ A
      · exact Or.inr ⟨hpA, hAT, hAc⟩
      · left
        refine ⟨hAc, U, hUK, ?_⟩
        intro a ha
        exact hFU ((Finset.mem_insert.mp (hAT ha)).resolve_left (fun he => hpA (he ▸ ha)))
    · exact Or.inl ⟨hAc, T, hT, hAT⟩
  · rintro (⟨hc, T, hT, hAT⟩ | ⟨hpA, hAF, hc⟩)
    · exact ⟨hc, T, Finset.mem_insert_of_mem hT, hAT⟩
    · exact ⟨hc, insert p F, Finset.mem_insert_self _ _, hAF⟩

lemma colourFaces_disjoint_new {r : ℕ} {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) : Disjoint (colourFaces (r + 1) K) (colourNewFaces r F p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro A hA hnew
  obtain ⟨_, T, hT, hAT⟩ := mem_colourFaces.mp hA
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hnew
  exact hp (h.tile_subset T hT (hAT (Finset.mem_insert_self _ _)))

lemma TetStack.edge_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : (colourFaces 2 K).card + 6 = 3 * S.card := by
  classical
  induction h with
  | @tile T hc => norm_num [colourFaces, hc, Nat.choose]
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, _⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
    rw [show 2 = 1 + 1 from rfl, colourFaces_stack h hp ⟨U, hUK, hFU⟩,
      Finset.card_union_of_disjoint (colourFaces_disjoint_new h hp), colourNewFaces_card hpF,
      hF, Finset.card_insert_of_notMem hp]
    norm_num at *
    omega

theorem tetStack_edge_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {e : Finset (Fin n) | e.card = 2 ∧ ∃ T ∈ K, e ⊆ T}.ncard = 3 * n - 6 := by
  have he : {e : Finset (Fin n) | e.card = 2 ∧ ∃ T ∈ K, e ⊆ T} = ↑(colourFaces 2 K) := by
    ext e; simp
  rw [he, Set.ncard_coe_finset]
  have hh := h.edge_card
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  omega

end Laminar
