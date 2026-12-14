/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillPieces

noncomputable section
namespace Laminar
variable {n k : ℕ}

/-- An auxiliary finite cutting certificate, stopping precisely at cells with no separator. -/
inductive SeparatorTiling (X : Config n k) :
    Finset (Fin n) → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop
  | leaf {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} :
      (∀ τ, ¬ SeparatingIn X C τ) → SeparatorTiling X C inh {C} ∅
  | split {C τ : Finset (Fin n)} {inh T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))}
      {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} :
      SeparatingIn X C τ → SplitWitness X C inh τ g →
      SeparatorTiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁ →
      SeparatorTiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂ →
      SeparatorTiling X C inh (T₁ ∪ T₂) (insert τ (Sp₁ ∪ Sp₂))

lemma separatorTiling_exists (X : Config n k) (hgp : GeneralPosition X) (C : Finset (Fin n))
    (inh : Finset (Finset (Fin n))) (hr : Reached X C inh) :
    ∃ T Sp, SeparatorTiling X C inh T Sp := by
  classical
  induction C using Finset.strongInductionOn generalizing inh with
  | _ C ih =>
    by_cases hs : ∀ τ, ¬ SeparatingIn X C τ
    · exact ⟨{C}, ∅, SeparatorTiling.leaf hs⟩
    · push_neg at hs
      obtain ⟨τ, hτ⟩ := hs
      obtain ⟨g, hw⟩ := reached_separating_admissible X hgp hr hτ
      obtain ⟨T₁, Sp₁, h₁⟩ := ih _ (childPts_ssubset X hw) _ (Reached.split hr hw)
      obtain ⟨T₂, Sp₂, h₂⟩ := ih _ (childPts_ssubset X (splitWitness_neg X hw)) _
        (Reached.split hr (splitWitness_neg X hw))
      exact ⟨_, _, SeparatorTiling.split hτ hw h₁ h₂⟩

lemma separatorTiling_tile_piece (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : SeparatorTiling X C inh T Sp) : ∀ t ∈ T, ∃ inh', Piece X t inh' := by
  revert hr
  induction ht with
  | leaf hs =>
    intro hr t ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨_, hr, hs⟩
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    intro hr t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ih₁ (SepReached.split hr hs hw) t ht
    · exact ih₂ (SepReached.split hr hs (splitWitness_neg X hw)) t ht

lemma separatorTiling_piece_mem (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : SeparatorTiling X C inh T Sp) {D : Finset (Fin n)} {inhD : Finset (Finset (Fin n))}
    (hp : Piece X D inhD) (hDC : D ⊆ C) : D ∈ T := by
  revert hr hDC
  induction ht with
  | leaf hs =>
    intro hr hDC
    exact Finset.mem_singleton.mpr (piece_eq_of_subset X hk hgp hp ⟨hr, hs⟩ hDC)
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    intro hr hDC
    rcases piece_one_side X hk hgp hp (sepReached_separator_up X hgp hr hs)
      (splitWitness_univ X hw) with hp | hn
    · apply Finset.mem_union_left
      apply ih₁ (SepReached.split hr hs hw)
      exact fun a ha => (childPts_mem_iff X hgp hw a).mpr ⟨hDC ha, hp a ha⟩
    · apply Finset.mem_union_right
      apply ih₂ (SepReached.split hr hs (splitWitness_neg X hw))
      intro a ha
      exact (childPts_mem_iff X hgp (splitWitness_neg X hw) a).mpr
        ⟨hDC ha, by rw [AffineMap.coe_neg, Pi.neg_apply]; linarith [hn a ha]⟩

lemma fill_separatorTiling (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : Reached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) : SeparatorTiling X C inh T Sp := by
  induction ht with
  | leaf h =>
    exact SeparatorTiling.leaf (fun τ hs => h τ (reached_separating_admissible X hgp hr hs))
  | split hw h₁ h₂ ih₁ ih₂ =>
    have hs := fill_split_separating_cell X (by omega) hgp (Tiling.split hw h₁ h₂) hf _
      (Finset.mem_insert_self _ _)
    obtain ⟨hf₁, hf₂⟩ := fills_children X hw h₁ h₂ hf
    exact SeparatorTiling.split hs hw (ih₁ (Reached.split hr hw) hf₁)
      (ih₂ (Reached.split hr (splitWitness_neg X hw)) hf₂)

lemma separatorTiling_fills (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : SeparatorTiling X C inh T Sp) : Fills X C T := by
  induction ht with
  | leaf hs => exact fills_leaf X _
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    exact fills_union X ih₁ ih₂ ((section_iff_cover X (splitWitness_empty X hw)).mp
      (separating_section X hgp (splitWitness_empty X hw) hs))

lemma separatorTiling_tiling (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : SeparatorTiling X C inh T Sp)
    (hall : ∀ C inh, Piece X C inh → Terminal X C inh) : Tiling X C inh T Sp := by
  induction ht with
  | leaf hs => exact Tiling.leaf (hall _ _ ⟨hr, hs⟩)
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    exact Tiling.split hw (ih₁ (SepReached.split hr hs hw))
      (ih₂ (SepReached.split hr hs (splitWitness_neg X hw)))

theorem fill_tiles_eq_pieces (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ C : Finset (Fin n), C ∈ T ↔ ∃ inh : Finset (Finset (Fin n)), Piece X C inh := by
  have hs := fill_separatorTiling X hk hgp Reached.root ht hf
  intro C
  constructor
  · exact separatorTiling_tile_piece X SepReached.root hs C
  · rintro ⟨inh, hp⟩
    exact separatorTiling_piece_mem X hk hgp SepReached.root hs hp (Finset.subset_univ _)

theorem fill_unique (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T T' Sp Sp' : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T)
    (ht' : Tiling X Finset.univ ∅ T' Sp') (hf' : Fills X Finset.univ T') : T = T' := by
  ext C
  rw [fill_tiles_eq_pieces X hk hgp ht hf, fill_tiles_eq_pieces X hk hgp ht' hf']

lemma fill_tile_piece_terminal (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) :
    ∀ D ∈ T, ∃ inhD, Piece X D inhD ∧ Terminal X D inhD := by
  induction ht with
  | leaf h =>
    intro D hD
    obtain rfl := Finset.mem_singleton.mp hD
    exact ⟨_, ⟨hr, fun τ hs => h τ (reached_separating_admissible X hgp (sepReached_reached X hr) hs)⟩, h⟩
  | split hw h₁ h₂ ih₁ ih₂ =>
    have hs := fill_split_separating_cell X (by omega) hgp (Tiling.split hw h₁ h₂) hf _
      (Finset.mem_insert_self _ _)
    obtain ⟨hf₁, hf₂⟩ := fills_children X hw h₁ h₂ hf
    intro D hD
    rcases Finset.mem_union.mp hD with hD | hD
    · exact ih₁ (SepReached.split hr hs hw) hf₁ D hD
    · exact ih₂ (SepReached.split hr hs (splitWitness_neg X hw)) hf₂ D hD

theorem fill_iff_pieces_terminal (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T) ↔
      ∀ (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))), Piece X C inh → Terminal X C inh := by
  constructor
  · rintro ⟨T, Sp, ht, hf⟩ C inh hp
    obtain ⟨inh', hp', hterm⟩ := fill_tile_piece_terminal X hk hgp SepReached.root ht hf C
      ((fill_tiles_eq_pieces X hk hgp ht hf C).mpr ⟨inh, hp⟩)
    simpa only [piece_inh_unique X hk hgp hp' hp] using hterm
  · intro hall
    obtain ⟨T, Sp, ht⟩ := separatorTiling_exists X hgp Finset.univ ∅ Reached.root
    exact ⟨T, Sp, separatorTiling_tiling X SepReached.root ht hall, separatorTiling_fills X hgp ht⟩

end Laminar
