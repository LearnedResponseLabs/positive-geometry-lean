/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackCap

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma separator_piece_triple (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {σ : Finset (Fin n)} (hs : SeparatingIn X Finset.univ σ)
    (A B D : PieceNode X) (hne : A ≠ B) (hA : σ ⊆ A.1) (hB : σ ⊆ B.1) (hD : σ ⊆ D.1) :
    D = A ∨ D = B := by
  obtain ⟨U,V,_,_,_,hall⟩ := separator_two_pieces X hk hgp hs
  rcases hall A hA with ha | ha <;> rcases hall B hB with hb | hb <;> rcases hall D hD with hd | hd <;> simp_all

lemma fill_split_incidence_card (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) (hcard : ∀ t ∈ T, k + 1 ≤ t.card)
    {σ : Finset (Fin n)} (hσ : σ ∈ Sp) : (T.filter fun t => σ ⊆ t).card = 2 := by
  classical
  obtain ⟨_,a,ha,b,hb,hab,hσa,hσb⟩ := tiling_split_carriers X hgp (sepReached_reached X hr) ht hcard σ hσ
  have hst := fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf
  have hs := sepReached_separator_up X hgp hr (fill_split_separating_cell X (by omega) hgp ht hf σ hσ)
  let A : PieceNode X := ⟨a,separatorTiling_tile_piece X hr hst a ha⟩
  let B : PieceNode X := ⟨b,separatorTiling_tile_piece X hr hst b hb⟩
  have he : (T.filter fun t => σ ⊆ t) = {a,b} := by
    ext t
    constructor
    · intro htm
      obtain ⟨htm,hσt⟩ := Finset.mem_filter.mp htm
      let D : PieceNode X := ⟨t,separatorTiling_tile_piece X hr hst t htm⟩
      have hh := separator_piece_triple X hk hgp hs A B D
        (fun he => hab (congrArg Subtype.val he)) hσa hσb hσt
      rcases hh with he | he
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val he))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val he)))
    · intro htm
      rcases Finset.mem_insert.mp htm with rfl | htm
      · exact Finset.mem_filter.mpr ⟨ha,hσa⟩
      · obtain rfl := Finset.mem_singleton.mp htm
        exact Finset.mem_filter.mpr ⟨hb,hσb⟩
  rw [he]
  simp [hab]

lemma tiling_empty_splits (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) (hSp : Sp = ∅) : T = {C} := by
  cases ht with
  | leaf h => rfl
  | split hw h₁ h₂ => simp at hSp

lemma tiling_tile_incident (X : Config n k) {C t : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) (hSp : Sp.Nonempty) (htm : t ∈ T) :
    ∃ σ ∈ Sp, σ ⊆ t := by
  classical
  induction ht with
  | leaf h => simp at hSp
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp htm with htm | htm
    · by_cases hn : Sp₁.Nonempty
      · obtain ⟨σ,hσ,hσt⟩ := ih₁ hn htm
        exact ⟨σ,Finset.mem_insert_of_mem (Finset.mem_union_left _ hσ),hσt⟩
      · have he := tiling_empty_splits X h₁ (Finset.not_nonempty_iff_eq_empty.mp hn)
        rw [he,Finset.mem_singleton] at htm
        subst t
        exact ⟨τ,Finset.mem_insert_self _ _,Finset.subset_union_right⟩
    · by_cases hn : Sp₂.Nonempty
      · obtain ⟨σ,hσ,hσt⟩ := ih₂ hn htm
        exact ⟨σ,Finset.mem_insert_of_mem (Finset.mem_union_right _ hσ),hσt⟩
      · have he := tiling_empty_splits X h₂ (Finset.not_nonempty_iff_eq_empty.mp hn)
        rw [he,Finset.mem_singleton] at htm
        subst t
        exact ⟨τ,Finset.mem_insert_self _ _,Finset.subset_union_right⟩

/-- Double-counting split incidences supplies a leaf tile inside any filled cut cell. -/
lemma fill_leaf_exists (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) (hcard : ∀ t ∈ T, k + 1 ≤ t.card)
    (hSp : Sp.Nonempty) : ∃ t ∈ T, ∃ σ ∈ Sp, σ ⊆ t ∧ ∀ δ ∈ Sp, δ ⊆ t → δ = σ := by
  classical
  have hsum : ∑ t ∈ T, (Sp.filter fun σ => σ ⊆ t).card = 2 * Sp.card := by
    calc
      _ = ∑ σ ∈ Sp, (T.filter fun t => σ ⊆ t).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = ∑ σ ∈ Sp, 2 := Finset.sum_congr rfl (fun σ hσ => fill_split_incidence_card X hk hgp hr ht hf hcard hσ)
      _ = _ := by simp [Nat.mul_comm]
  have hcount := separatorTiling_card X hk hgp (fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf)
  obtain ⟨t,htm,hle⟩ : ∃ t ∈ T, (Sp.filter fun σ => σ ⊆ t).card ≤ 1 := by
    by_contra! hn
    have hle : ∑ t ∈ T, 2 ≤ ∑ t ∈ T, (Sp.filter fun σ => σ ⊆ t).card :=
      Finset.sum_le_sum (fun t ht => by have := hn t ht; omega)
    rw [hsum] at hle
    simp only [Finset.sum_const, smul_eq_mul] at hle
    omega
  obtain ⟨σ,hσ,hσt⟩ := tiling_tile_incident X ht hSp htm
  refine ⟨t,htm,σ,hσ,hσt,?_⟩
  intro δ hδ hδt
  exact Finset.card_le_one.mp hle δ (Finset.mem_filter.mpr ⟨hδ,hδt⟩) σ (Finset.mem_filter.mpr ⟨hσ,hσt⟩)

end Laminar
