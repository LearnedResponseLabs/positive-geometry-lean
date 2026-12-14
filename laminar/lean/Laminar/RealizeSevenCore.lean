/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeCore

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma realize_pair_in {S : Finset (Fin n)} (h : 2 ≤ S.card) : ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hT
  exact ⟨a, b, hab, hTS (he.symm ▸ (by simp : a ∈ ({a,b} : Finset (Fin n)))),
    hTS (he.symm ▸ (by simp : b ∈ ({a,b} : Finset (Fin n))))⟩

lemma realize_small_spine {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hc : S.card ≤ 6) : ∃ a b, IsSpine K a b := by
  have hl := h.card_lower
  have cases : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 := by omega
  rcases cases with h4 | h5 | h6
  · have hk := section_tetStack_four h h4
    obtain ⟨a,b,hab,ha,hb⟩ := realize_pair_in (by omega : 2 ≤ S.card)
    refine ⟨a,b,hab,?_⟩
    intro T hT
    rw [hk] at hT
    simpa only [Finset.mem_singleton.mp hT] using And.intro ha hb
  · obtain ⟨H,d,v,hH,hd,hv,hS,hK⟩ := section_tetStack_five h h5
    obtain ⟨a,b,hab,ha,hb⟩ := realize_pair_in (by omega : 2 ≤ H.card)
    refine ⟨a,b,hab,?_⟩
    intro T hT
    rw [hK] at hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
    · have he := Finset.mem_singleton.mp hT
      subst T
      exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
  · obtain ⟨e,_,hK⟩ := section_tetStack_six h h6
    refine ⟨e 0,e 1,e.injective.ne (by decide),?_⟩
    rw [hK]
    simp [sectionBookTiles]

lemma realize_no_spine_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hn : ¬ ∃ a b, IsSpine K a b) : 7 ≤ S.card := by
  by_contra! hc
  exact hn (realize_small_spine h (by omega))

lemma realize_six_spine_unique {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hc : S.card = 6) {a b u v : Fin n} (hab : IsSpine K a b) (huv : IsSpine K u v) :
    ({a,b} : Finset (Fin n)) = {u,v} := by
  obtain ⟨e,_,hK⟩ := section_tetStack_six h hc
  have hend {x y : Fin n} (hxy : IsSpine K x y) : x = e 0 ∨ x = e 1 := by
    have h1 := (hxy.2 {e 0,e 1,e 2,e 3} (by rw [hK]; simp [sectionBookTiles])).1
    have h3 := (hxy.2 {e 0,e 1,e 4,e 5} (by rw [hK]; simp [sectionBookTiles])).1
    have h24 := e.injective.ne (by decide : (2 : Fin 6) ≠ 4)
    have h25 := e.injective.ne (by decide : (2 : Fin 6) ≠ 5)
    have h34 := e.injective.ne (by decide : (3 : Fin 6) ≠ 4)
    have h35 := e.injective.ne (by decide : (3 : Fin 6) ≠ 5)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
    grind
  have pair_eq {x y : Fin n} (hxy : IsSpine K x y) : ({x,y} : Finset (Fin n)) = {e 0,e 1} := by
    have hx := hend hxy
    have hy := hend (show IsSpine K y x from ⟨Ne.symm hxy.1, fun T hT => (hxy.2 T hT).symm⟩)
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hx, hy]
    · rw [Finset.card_pair hxy.1, Finset.card_pair (e.injective.ne (by decide))]
  exact (pair_eq hab).trans (pair_eq huv).symm

/-- A fill without a spine contains a seven-label subfill without a spine that
can be realized first, with all remaining tiles added afterwards. -/
lemma realize_seven_core {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hn : ¬ ∃ a b, IsSpine K a b) :
    ∃ A B, TetStack A B ∧ A.card = 7 ∧ (¬ ∃ a b, IsSpine B a b) ∧ RealizeGrowth A B S K := by
  induction h with
  | tile hc => exact (hn (realize_small_spine (TetStack.tile hc) (by omega))).elim
  | @stack S F K p h hp hF hu ih =>
    by_cases hold : ∃ a b, IsSpine K a b
    · obtain ⟨a,b,hab⟩ := hold
      have hfull := TetStack.stack h hp hF hu
      have hcard := realize_no_spine_card hfull hn
      rw [Finset.card_insert_of_notMem hp] at hcard
      obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
      have groot := realize_growth_root h hUK
      obtain ⟨C, D, g₁, g₂, hCc⟩ := groot.cut 6 (by rw [h.tile_card U hUK]; omega) (by omega)
      have hC : TetStack C D := g₁.tetStack (TetStack.tile (h.tile_card U hUK))
      have hUD : U ∈ D := g₁.tiles (Finset.mem_singleton_self U)
      have hfaceD : ∃! T, T ∈ D ∧ F ⊆ T := by
        refine ⟨U, ⟨hUD, hFU⟩, ?_⟩
        intro T hT
        exact huniq T ⟨g₂.tiles hT.1, hT.2⟩
      have hpC : p ∉ C := fun hm => hp (g₂.labels hm)
      have hcap := TetStack.stack hC hpC hF hfaceD
      have gcap := g₂.cap_early hC hp hF ⟨U, hUD, hFU⟩ ⟨U, ⟨hUK, hFU⟩, huniq⟩
      refine ⟨insert p C, insert (insert p F) D, hcap, by rw [Finset.card_insert_of_notMem hpC, hCc], ?_, gcap⟩
      rintro ⟨u,v,huv⟩
      have habD : IsSpine D a b := ⟨hab.1, fun T hT => hab.2 T (g₂.tiles hT)⟩
      have huvD : IsSpine D u v := ⟨huv.1, fun T hT => huv.2 T (Finset.mem_insert_of_mem hT)⟩
      have he := realize_six_spine_unique hC hCc habD huvD
      have hnew := huv.2 (insert p F) (Finset.mem_insert_self _ _)
      have hsub : ({a,b} : Finset (Fin n)) ⊆ insert p F := by rw [he]; simp [Finset.insert_subset_iff, hnew]
      apply hn
      refine ⟨a,b,hab.1,?_⟩
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hsub (by simp), hsub (by simp)⟩
      · exact hab.2 T hT
    · obtain ⟨A,B,hA,hAc,hnA,g⟩ := ih hold
      exact ⟨A,B,hA,hAc,hnA,RealizeGrowth.stack g hp hF hu⟩

end Laminar
