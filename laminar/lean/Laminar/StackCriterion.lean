/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackLeaf

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma fill_leaf_child_card (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C σ t : Finset (Fin n)} {inh T Sp U Su : Finset (Finset (Fin n))}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T)
    (hs : SeparatingIn X C σ) (hw : SplitWitness X C inh σ g)
    (hu : Tiling X (childPts X C σ g) (childInh X C inh σ g) U Su)
    (hfu : Fills X (childPts X C σ g) U) (htU : t ∈ U) (htc : t.card = k + 1)
    (huniq : ∀ δ ∈ Sp, δ ⊆ t → δ = σ) : (childPts X C σ g).card = k + 1 := by
  have he : Su = ∅ := by
    by_contra hn
    obtain ⟨δ,hδ,hδt⟩ := tiling_tile_incident X hu (Finset.nonempty_iff_ne_empty.mpr hn) htU
    have hsδ := fill_split_separating_cell X (by omega) hgp hu hfu δ hδ
    have hne : δ ≠ σ := by
      rintro rfl
      exact supporting_not_separating X hgp (child_cut_supporting X hw) hsδ
    have hsδC := ((child_separating_iff X hgp (splitWitness_empty X hw) hs hne).mp hsδ).1
    have hδSp := (fill_splits_eq_cell X hk hgp (sepReached_reached X hr) ht hf δ).mpr hsδC
    exact hne (huniq δ hδSp hδt)
  have hU := tiling_empty_splits X hu he
  rw [hU, Finset.mem_singleton] at htU
  simpa only [htU] using htc

lemma simplex_fill_cell_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : SepReached X C inh) (ht : Tiling X C inh T Sp) (hf : Fills X C T)
    (hcard : ∀ t ∈ T, t.card = k + 1) : ∃ K, Stacking X C K := by
  classical
  induction C using Finset.strongInductionOn generalizing inh T Sp with
  | _ C ih =>
    by_cases hSp : Sp = ∅
    · have hT := tiling_empty_splits X ht hSp
      have hc := hcard C (by rw [hT]; exact Finset.mem_singleton_self _)
      exact ⟨{C}, Stacking.simplex hc⟩
    obtain ⟨t,htm,σ,hσ,hσt,huniq⟩ := fill_leaf_exists X hk hgp hr ht hf
      (fun t htm => (hcard t htm).ge) (Finset.nonempty_iff_ne_empty.mpr hSp)
    have hs := fill_split_separating_cell X (by omega) hgp ht hf σ hσ
    obtain ⟨g,U,V,Su,Sv,hw,hu,hv,hfill⟩ := fill_any_first_split X hk hgp hr ⟨T,Sp,ht,hf⟩ hs
    obtain ⟨hfu,hfv⟩ := fills_children X hw hu hv hfill
    have hrU := SepReached.split hr hs hw
    have hrV := SepReached.split hr hs (splitWitness_neg X hw)
    have hold := fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf
    have hnew := fill_separatorTiling X hk hgp (sepReached_reached X hr) (Tiling.split hw hu hv) hfill
    have hU := fill_separatorTiling X hk hgp (sepReached_reached X hrU) hu hfu
    have hV := fill_separatorTiling X hk hgp (sepReached_reached X hrV) hv hfv
    have hcU : ∀ u ∈ U, u.card = k + 1 := by
      intro u hum
      obtain ⟨inhU,hpU⟩ := separatorTiling_tile_piece X hrU hU u hum
      exact hcard u (separatorTiling_piece_mem X hk hgp hr hold hpU
        ((tiling_tile_subset X hu u hum).trans (childPts_subset X hw)))
    have hcV : ∀ v ∈ V, v.card = k + 1 := by
      intro v hvm
      obtain ⟨inhV,hpV⟩ := separatorTiling_tile_piece X hrV hV v hvm
      exact hcard v (separatorTiling_piece_mem X hk hgp hr hold hpV
        ((tiling_tile_subset X hv v hvm).trans (childPts_subset X (splitWitness_neg X hw))))
    obtain ⟨inht,hpt⟩ := separatorTiling_tile_piece X hr hold t htm
    have hmem := separatorTiling_piece_mem X hk hgp hr hnew hpt (tiling_tile_subset X ht t htm)
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · have hchild := fill_leaf_child_card X hk hgp hr ht hf hs hw hu hfu hmem (hcard t htm) huniq
      obtain ⟨K,hK⟩ := ih _ (childPts_ssubset X (splitWitness_neg X hw)) hrV hv hfv hcV
      exact stacking_of_simplex_child X hgp hw hs hchild hK
    · have hchild := fill_leaf_child_card X hk hgp hr ht hf hs (splitWitness_neg X hw) hv hfv hmem (hcard t htm) huniq
      obtain ⟨K,hK⟩ := ih _ (childPts_ssubset X hw) hrU hu hfu hcU
      apply stacking_of_simplex_child X hgp (splitWitness_neg X hw) hs hchild
      simpa only [neg_neg] using hK

theorem simplex_fill_iff_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T ∧
        ∀ t ∈ T, t.card = k + 1) ↔
      ∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K := by
  constructor
  · rintro ⟨T,Sp,ht,hf,hcard⟩
    exact simplex_fill_cell_stacking X hk hgp SepReached.root ht hf hcard
  · rintro ⟨K,hK⟩
    obtain ⟨Sp,ht,hf⟩ := stacking_fill X hgp hK
    exact ⟨K,Sp,ht,hf,stacking_tile_card X hK⟩

end Laminar
