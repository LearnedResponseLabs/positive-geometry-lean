/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs
import Laminar.FillCriterion

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma separatorTiling_tiling_below (X : Config n k) {C D : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : SeparatorTiling X C inh T Sp) (hCD : C ⊆ D)
    (hall : ∀ E inhE, Piece X E inhE → E ⊆ D → Terminal X E inhE) :
    Tiling X C inh T Sp := by
  induction ht with
  | leaf hs => exact Tiling.leaf (hall _ _ ⟨hr, hs⟩ hCD)
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    exact Tiling.split hw
      (ih₁ (SepReached.split hr hs hw) ((childPts_subset X hw).trans hCD))
      (ih₂ (SepReached.split hr hs (splitWitness_neg X hw))
        ((childPts_subset X (splitWitness_neg X hw)).trans hCD))

lemma fill_pieces_terminal_below (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T)
    {D : Finset (Fin n)} {inhD : Finset (Finset (Fin n))}
    (hp : Piece X D inhD) (hDC : D ⊆ C) : Terminal X D inhD := by
  have hm := separatorTiling_piece_mem X hk hgp hr
    (fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf) hp hDC
  obtain ⟨inh', hp', ht'⟩ := fill_tile_piece_terminal X hk hgp hr ht hf D hm
  simpa only [piece_inh_unique X hk hgp hp' hp] using ht'

theorem fill_any_first_split (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (hfill : ∃ T Sp : Finset (Finset (Fin n)), Tiling X C inh T Sp ∧ Fills X C T)
    {σ : Finset (Fin n)} (hσ : SeparatingIn X C σ) :
    ∃ (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))),
      SplitWitness X C inh σ g ∧
      Tiling X (childPts X C σ g) (childInh X C inh σ g) T₁ Sp₁ ∧
      Tiling X (childPts X C σ (-g)) (childInh X C inh σ (-g)) T₂ Sp₂ ∧
      Fills X C (T₁ ∪ T₂) := by
  obtain ⟨T, Sp, ht, hf⟩ := hfill
  obtain ⟨g, hw⟩ := reached_separating_admissible X hgp (sepReached_reached X hr) hσ
  obtain ⟨T₁, Sp₁, h₁⟩ := separatorTiling_exists X hgp _ _
    (Reached.split (sepReached_reached X hr) hw)
  obtain ⟨T₂, Sp₂, h₂⟩ := separatorTiling_exists X hgp _ _
    (Reached.split (sepReached_reached X hr) (splitWitness_neg X hw))
  have hall : ∀ D inhD, Piece X D inhD → D ⊆ C → Terminal X D inhD :=
    fun _ _ hp hDC => fill_pieces_terminal_below X hk hgp hr ht hf hp hDC
  exact ⟨g, T₁, T₂, Sp₁, Sp₂, hw,
    separatorTiling_tiling_below X (SepReached.split hr hσ hw) h₁ (childPts_subset X hw) hall,
    separatorTiling_tiling_below X (SepReached.split hr hσ (splitWitness_neg X hw)) h₂
      (childPts_subset X (splitWitness_neg X hw)) hall,
    separatorTiling_fills X hgp (SeparatorTiling.split hσ hw h₁ h₂)⟩

end Laminar
