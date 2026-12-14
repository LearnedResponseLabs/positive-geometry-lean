/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeTransport

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

/-- All seven-label fills without a spine have a realization blocking every balanced colouring. -/
lemma realize_seven_block {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hSc : S.card = 7) (hn : ¬ ∃ a b, IsSpine K a b) :
    ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K ∧
      ∀ c : Fin n → Bool, Balanced K c → ¬ SeparableOn X S c := by
  cases h with
  | tile hc => omega
  | @stack S F K p h hp hF hu =>
    have hS6 : S.card = 6 := by rw [Finset.card_insert_of_notMem hp] at hSc; omega
    obtain ⟨e,heS,heK⟩ := section_tetStack_six h hS6
    have heS' : Finset.univ.map e = S := by simpa only [Finset.map_eq_image] using heS.symm
    have heK' : realizeBook6.image (Finset.map e) = K := by
      rw [heK]
      simp [realizeBook6, sectionBookTiles]
    have hpE (i : Fin 6) : p ≠ e i := by
      intro hh
      apply hp
      rw [hh, heS]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    let f : Fin 7 → Fin n := ![e 0,e 1,e 2,e 3,e 4,e 5,p]
    have hfi : Function.Injective f := by
      intro i j hh
      fin_cases i <;> fin_cases j
      all_goals try norm_num [f, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail] at hh ⊢
      all_goals try first
        | exact (e.injective.ne (by decide) hh).elim
        | exact (hpE _ hh).elim
        | exact (hpE _ hh.symm).elim
      all_goals omega
    let e7 : Fin 7 ↪ Fin n := ⟨f,hfi⟩
    have he7 : Fin.castSuccEmb.trans e7 = e := by ext i; fin_cases i <;> rfl
    have he7last : e7 (Fin.last 6) = p := rfl
    have hmapS : Finset.univ.map e7 = insert p S := by
      rw [show (Finset.univ : Finset (Fin 7)) = insert (Fin.last 6) (Finset.univ.map Fin.castSuccEmb) by decide +kernel,
        Finset.map_insert, Finset.map_map, he7, he7last, heS']
    obtain ⟨U,⟨hUK,hFU⟩,huniq⟩ := hu
    have hFS : F ⊆ S := hFU.trans (h.tile_subset U hUK)
    let G := frozenPull e F
    have hmapG : G.map e = F := frozen_map_pull e (by rw [heS']; exact hFS)
    have hGc : G.card = 3 := by
      have hh := congrArg Finset.card hmapG
      simpa only [Finset.card_map, hF] using hh
    have hUK' : U ∈ realizeBook6.image (Finset.map e) := heK'.symm ▸ hUK
    obtain ⟨V,hV,hVU⟩ := Finset.mem_image.mp hUK'
    have hGV : G ⊆ V := by
      apply (Finset.map_subset_map (f := e)).mp
      rw [hmapG, hVU]
      exact hFU
    have huG : ∃! T, T ∈ realizeBook6 ∧ G ⊆ T := by
      refine ⟨V,⟨hV,hGV⟩,?_⟩
      intro W hW
      apply Finset.map_injective e
      apply Eq.trans ?_ hVU.symm
      apply huniq
      constructor
      · rw [← heK']
        exact Finset.mem_image_of_mem _ hW.1
      · rw [← hmapG]
        exact Finset.map_subset_map.mpr hW.2
    have hmapK : (realizeAttach7 G).image (Finset.map e7) = insert (insert p F) K := by
      simp only [realizeAttach7, Finset.image_insert, Finset.map_insert, Finset.map_map,
        he7, he7last, hmapG, Finset.image_image]
      have hcomp : (Finset.map e7 ∘ Finset.map Fin.castSuccEmb) = Finset.map e := by
        funext T
        rw [Function.comp_apply, Finset.map_map, he7]
      rw [hcomp, heK']
    have hnG : ¬ ∃ a b, IsSpine (realizeAttach7 G) a b := by
      rintro ⟨a,b,hab⟩
      have hs := realize_spine_map hab e7
      rw [hmapK] at hs
      exact hn ⟨e7 a,e7 b,hs⟩
    obtain ⟨Z,hZ,hbZ⟩ := realize_attach_block_all G hGc huG hnG
    obtain ⟨X,hX,hsX,hbX⟩ := realize_embed_block_all Z hZ hbZ (by omega) e7
    rw [hmapS,hmapK] at hsX hbX
    exact ⟨X,hX,hsX,hbX⟩

end Laminar
