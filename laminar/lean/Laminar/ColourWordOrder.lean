/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourWordConstruction
import Laminar.ColourOrder

noncomputable section
namespace Laminar

theorem colourWordFill_ordered {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 ≤ n) :
    ∃ o : ColourOrder (colourWordSupport n i) (colourWordFill n hn v i)
      (colourWordTile n hn v 0) (colourWordTile n hn v i),
      o.tiles = (List.range (i + 1)).map (colourWordTile n hn v) := by
  classical
  induction i with
  | zero =>
    have hs := colourWordSupport_zero hn v
    have hk : colourWordFill n hn v 0 = {colourWordTile n hn v 0} := by simp [colourWordFill]
    refine ⟨{
      tiles := [colourWordTile n hn v 0]
      nodup := by simp
      cover := by simpa using hk.symm
      first := rfl
      last := rfl
      adjacent := List.IsChain.singleton _
      convex := by
        intro a U V W hsub
        have hb := hsub.length_le
        simp at hb
      supported := by
        intro T hT
        have he := List.mem_singleton.mp hT
        rw [he, hs] }, by simp⟩
  | succ i ih =>
    obtain ⟨o, ho⟩ := ih (by omega)
    have hi' : i + 4 < n := by omega
    let p : Fin n := ⟨i + 4, hi'⟩
    let F := (colourWordTile n hn v i).erase (colourWordSlot n hn v i (v i))
    have hp : p ∉ colourWordSupport n i := by simp [p, colourWordSupport]
    have hF : F.card = 3 := by
      change ((colourWordTile n hn v i).erase (colourWordSlot n hn v i (v i))).card = 3
      have hm : colourWordSlot n hn v i (v i) ∈ colourWordTile n hn v i :=
        Finset.mem_image.mpr ⟨v i, Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hm,
        colourWordTile_card]
    have hFA : F ⊆ colourWordTile n hn v i := Finset.erase_subset _ _
    let q := (o.reverse.prepend hp hF hFA).reverse
    have hq : q.tiles = (List.range (i + 2)).map (colourWordTile n hn v) := by
      change (insert p F :: o.tiles.reverse).reverse = _
      simp only [List.reverse_cons, List.reverse_reverse, ho]
      have hr : List.range (i + 2) = List.range (i + 1) ++ [i + 1] := List.range_succ
      rw [hr, List.map_append]
      simp only [List.map_singleton]
      congr 1
      exact congrArg List.singleton (colourWordTile_step hn v i hi').symm
    rw [colourWordSupport_step hi', colourWordFill_step, colourWordTile_step hn v i hi']
    exact ⟨q, hq⟩

end Laminar
