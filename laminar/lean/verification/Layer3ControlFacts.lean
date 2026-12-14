/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackConvex
import Laminar.PieceTree
import verification.Layer2cControlFacts

noncomputable section
namespace Laminar.Layer3Controls
open Laminar Laminar.Layer2bControls Laminar.Layer2cControls Laminar.FillFixtures Laminar.CellFixtures
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma square_affine (g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :
    g (square 0) + g (square 2) = g (square 1) + g (square 3) := by
  have h0 := affine_combo g (square 0) (square 2) (1/2) (1/2) (by norm_num)
  have h1 := affine_combo g (square 1) (square 3) (1/2) (1/2) (by norm_num)
  have he : (1/2 : ℝ) • square 0 + (1/2 : ℝ) • square 2 =
      (1/2 : ℝ) • square 1 + (1/2 : ℝ) • square 3 := by
    ext j; fin_cases j <;> norm_num [square]
  rw [he] at h0
  linarith

lemma square_beyond02 : BeyondOnly square {0,1,2} {0,2} 3 := by
  refine ⟨⟨by decide, by decide, coord 0 - coord 1, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [coord, squareOther, square, Fin.ext_iff] at *
  · intro i hi hn; fin_cases i <;> norm_num [coord, squareOther, square, Fin.ext_iff] at *
  · intro g hz hp
    have z0 := hz 0 (by simp)
    have z2 := hz 2 (by simp)
    have p1 := hp 1 (by simp) (by decide)
    linarith [square_affine g]
  · intro G hG hne g hz hp
    have hc : G = {0,1} ∨ G = {0,2} ∨ G = {1,2} := by
      exact (by decide +kernel : ∀ G : Finset (Fin 4), G ⊆ {0,1,2} → G.card = 2 →
        G = {0,1} ∨ G = {0,2} ∨ G = {1,2}) G hG.1 hG.2.1
    rcases hc with rfl | rfl | rfl
    · have hh := square_affine g
      have z0 := hz 0 (by simp)
      have z1 := hz 1 (by simp)
      have p2 := hp 2 (by simp) (by decide)
      linarith
    · exact False.elim (hne rfl)
    · have hh := square_affine g
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have p0 := hp 0 (by simp) (by decide)
      linarith

lemma square_beyond13 : BeyondOnly square {1,2,3} {1,3} 0 := by
  refine ⟨⟨by decide, by decide, squareOther, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [coord, squareOther, square, Fin.ext_iff] at *
  · intro i hi hn; fin_cases i <;> norm_num [coord, squareOther, square, Fin.ext_iff] at *
  · intro g hz hp
    have z1 := hz 1 (by simp)
    have z3 := hz 3 (by simp)
    have p2 := hp 2 (by simp) (by decide)
    linarith [square_affine g]
  · intro G hG hne g hz hp
    have hc : G = {1,2} ∨ G = {1,3} ∨ G = {2,3} := by
      exact (by decide +kernel : ∀ G : Finset (Fin 4), G ⊆ {1,2,3} → G.card = 2 →
        G = {1,2} ∨ G = {1,3} ∨ G = {2,3}) G hG.1 hG.2.1
    rcases hc with rfl | rfl | rfl
    · have hh := square_affine g
      have z1 := hz 1 (by simp)
      have z2 := hz 2 (by simp)
      have p3 := hp 3 (by simp) (by decide)
      linarith
    · exact False.elim (hne rfl)
    · have hh := square_affine g
      have z2 := hz 2 (by simp)
      have z3 := hz 3 (by simp)
      have p1 := hp 1 (by simp) (by decide)
      linarith

lemma square_stacking02 : Stacking square Finset.univ {{0,1,2},{0,2,3}} := by
  have h := Stacking.stack (Stacking.simplex (X := square) (S := {0,1,2}) (by decide))
    (p := 3) (by decide) square_beyond02
  convert h using 1 <;> decide

lemma square_stacking13 : Stacking square Finset.univ {{0,1,3},{1,2,3}} := by
  have h := Stacking.stack (Stacking.simplex (X := square) (S := {1,2,3}) (by decide))
    (p := 0) (by decide) square_beyond13
  convert h using 1 <;> decide

/-- Two actual stackings and fills refute uniqueness when dimension three is omitted. -/
theorem dimension_three_needed : GeneralPosition square ∧
    Stacking square Finset.univ {{0,1,2},{0,2,3}} ∧
    Stacking square Finset.univ {{0,1,3},{1,2,3}} ∧
    Tiling square Finset.univ ∅ {{0,1,2},{0,2,3}} {{0,2}} ∧
    Fills square Finset.univ {{0,1,2},{0,2,3}} ∧
    Tiling square Finset.univ ∅ {{0,1,3},{1,2,3}} {{1,3}} ∧
    Fills square Finset.univ {{0,1,3},{1,2,3}} ∧
    ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 4))) ≠ {{0,1,3},{1,2,3}} :=
  ⟨square_gp, square_stacking02, square_stacking13,
    square_fill02.1, square_fill02.2, square_fill13.1, square_fill13.2, by decide⟩

/-- The other diagonal is separating but is not shared in this stacking. -/
theorem separators_dimension_three_needed :
    SeparatingIn square Finset.univ {1,3} ∧
      ¬ ∃ s₁ ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 4))),
        ∃ s₂ ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 4))),
          s₁ ≠ s₂ ∧ ({1,3} : Finset (Fin 4)) ⊆ s₁ ∧ ({1,3} : Finset (Fin 4)) ⊆ s₂ :=
  ⟨square_separators.2, by decide⟩

lemma line3_affine (g : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) :
    g (line3 0) + g (line3 2) = 2 * g (line3 1) := by
  have h := affine_combo g (line3 0) (line3 2) (1/2) (1/2) (by norm_num)
  have he : (1/2 : ℝ) • line3 0 + (1/2 : ℝ) • line3 2 = line3 1 := by
    ext j; fin_cases j; norm_num [line3]
  rw [he] at h
  linarith

lemma line3_beyond : BeyondOnly line3 {0,1} {1} 2 := by
  refine ⟨⟨by decide, by decide, -lineForm, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [lineForm, line3, Fin.ext_iff] at *
  · intro i hi hn; fin_cases i <;> norm_num [lineForm, line3, Fin.ext_iff] at *
  · intro g hz hp
    have h0 := hp 0 (by simp) (by decide)
    have h1 := hz 1 (by simp)
    linarith [line3_affine g]
  · intro G hG hne g hz hp
    have he : G = {0} := (by decide +kernel : ∀ G : Finset (Fin 3),
      G ⊆ {0,1} → G.card = 1 → G ≠ {1} → G = {0}) G hG.1 hG.2.1 hne
    subst G
    have h0 := hz 0 (by simp)
    have h1 := hp 1 (by simp) (by decide)
    linarith [line3_affine g]

lemma line3_stacking : Stacking line3 Finset.univ {{0,1},{1,2}} := by
  have h := Stacking.stack (Stacking.simplex (X := line3) (S := {0,1}) (by decide))
    (p := 2) (by decide) line3_beyond
  convert h using 1 <;> decide

/-- The middle point remains in the hull of the other two labels. -/
theorem dimension_two_needed : GeneralPosition line3 ∧
    Stacking line3 Finset.univ {{0,1},{1,2}} ∧ ¬ ConvexPosition line3 := by
  refine ⟨line3_gp, line3_stacking, ?_⟩
  intro hc
  apply hc 1
  have hh := Layer2aControls.midpoint_mem line3 (Finset.univ.erase 1)
    (a := 0) (b := 2) (by decide) (by decide)
  have he : (↑((Finset.univ : Finset (Fin 3)).erase 1) : Set (Fin 3)) = {j | j ≠ 1} := by
    ext j; simp
  rw [he] at hh
  convert hh using 1
  ext j; fin_cases j; norm_num [line3]

lemma tetraPlus_not_positive : ¬ AllPositive tetraPlus := by
  intro h
  have hp := h ![0,1,3,4] (by decide +kernel)
  norm_num [Fixtures.orient_three, tetraPlus] at hp

/-- Removing positivity reaches both a nonpositive minor and nonexistence of a fill. -/
theorem positivity_needed : GeneralPosition tetraPlus ∧ ¬ AllPositive tetraPlus ∧
    ¬ ∃ T Sp : Finset (Finset (Fin 5)), Tiling tetraPlus Finset.univ ∅ T Sp ∧ Fills tetraPlus Finset.univ T :=
  ⟨tetraPlus_gp, tetraPlus_not_positive, tetraPlus_no_fill⟩

lemma square_separator_cases {σ : Finset (Fin 4)} (hs : SeparatingIn square Finset.univ σ) :
    σ = {0,2} ∨ σ = {1,3} := by
  have hc : σ = {0,1} ∨ σ = {0,2} ∨ σ = {0,3} ∨ σ = {1,2} ∨ σ = {1,3} ∨ σ = {2,3} :=
    (by decide +kernel : ∀ σ : Finset (Fin 4), σ.card = 2 →
      σ = {0,1} ∨ σ = {0,2} ∨ σ = {0,3} ∨ σ = {1,2} ∨ σ = {1,3} ∨ σ = {2,3}) σ hs.2.1
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    apply supporting_not_separating square square_gp ?_ hs
    refine ⟨Finset.subset_univ _, by decide, coord 1, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [coord,square,Fin.ext_iff] at *
  · exact Or.inl rfl
  · exfalso
    apply supporting_not_separating square square_gp ?_ hs
    refine ⟨Finset.subset_univ _, by decide, coord 0, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [coord,square,Fin.ext_iff] at *
  · exfalso
    apply supporting_not_separating square square_gp ?_ hs
    refine ⟨Finset.subset_univ _, by decide, AffineMap.const ℝ _ 1 - coord 0, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [coord,square,Fin.ext_iff] at *
  · exact Or.inr rfl
  · exfalso
    apply supporting_not_separating square square_gp ?_ hs
    refine ⟨Finset.subset_univ _, by decide, AffineMap.const ℝ _ 1 - coord 1, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [coord,square,Fin.ext_iff] at *

lemma square_piece_not_both (A : PieceNode square) :
    ¬ (({0,2} : Finset (Fin 4)) ⊆ A.1 ∧ ({1,3} : Finset (Fin 4)) ⊆ A.1) := by
  rintro ⟨h0,h1⟩
  have he : A.1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact h0 (by simp)
    · exact h1 (by simp)
    · exact h0 (by simp)
    · exact h1 (by simp)
  obtain ⟨inh,hA⟩ := A.property
  exact hA.2 {0,2} (he.symm ▸ square_separators.1)

lemma square_adj_invariant {A B : PieceNode square} (h : (pieceGraph square).Adj A B) :
    ({0,2} : Finset (Fin 4)) ⊆ A.1 ↔ ({0,2} : Finset (Fin 4)) ⊆ B.1 := by
  obtain ⟨_,σ,hσ,hA,hB⟩ := (pieceGraph_adj_iff square A B).mp h
  rcases square_separator_cases hσ with rfl | rfl
  · exact iff_of_true hA hB
  · constructor
    · intro h0; exact False.elim (square_piece_not_both A ⟨h0,hA⟩)
    · intro h0; exact False.elim (square_piece_not_both B ⟨h0,hB⟩)

/-- The two diagonals give distinct connected components of the square's piece graph. -/
theorem tree_dimension_three_needed : ¬ (pieceGraph square).IsTree := by
  have hP : ∃ inh, Piece square {0,1,2} inh := by
    have hr := SepReached.split (X := square) SepReached.root square_separators.1 square_split02
    rw [square_children02.1] at hr
    refine ⟨_, hr, ?_⟩
    intro σ hσ
    exact terminal_of_card_le square _ (by decide : ({0,1,2} : Finset (Fin 4)).card ≤ 2 + 1) σ
      (reached_separating_admissible square square_gp (sepReached_reached square hr) hσ)
  have hQ : ∃ inh, Piece square {0,1,3} inh := by
    have hr := SepReached.split (X := square) SepReached.root square_separators.2 (splitWitness_neg square square_split13)
    rw [square_children13.2] at hr
    refine ⟨_, hr, ?_⟩
    intro σ hσ
    exact terminal_of_card_le square _ (by decide : ({0,1,3} : Finset (Fin 4)).card ≤ 2 + 1) σ
      (reached_separating_admissible square square_gp (sepReached_reached square hr) hσ)
  let A : PieceNode square := ⟨{0,1,2}, hP⟩
  let B : PieceNode square := ⟨{0,1,3}, hQ⟩
  have invariant : ∀ {U V : PieceNode square}, (pieceGraph square).Reachable U V →
      (({0,2} : Finset (Fin 4)) ⊆ U.1 ↔ ({0,2} : Finset (Fin 4)) ⊆ V.1) := by
    intro U V h
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | cons h w ih => exact (square_adj_invariant h).trans ih
  intro ht
  have hh := (invariant (ht.connected A B)).mp (by change ({0,2} : Finset (Fin 4)) ⊆ {0,1,2}; decide)
  have hn : ¬ ({0,2} : Finset (Fin 4)) ⊆ B.1 := by
    change ¬ ({0,2} : Finset (Fin 4)) ⊆ {0,1,3}
    decide
  exact hn hh

end Laminar.Layer3Controls
