/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeOpen
import Laminar.SectionAffine

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma realize_simplex_separable (X : Config n 3) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} (hT : T.card = 4) (c : Fin n → Bool) : SeparableOn X T c := by
  let φ : Fin n → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := fun a =>
    if ha : a ∈ T then Classical.choose (frozen_simplex_coord X hgp hT ha) else 0
  have hφ : ∀ a ∈ T, φ a (X a) = 1 ∧ ∀ b ∈ T, b ≠ a → φ a (X b) = 0 := by
    intro a ha
    dsimp [φ]
    rw [dif_pos ha]
    exact Classical.choose_spec (frozen_simplex_coord X hgp hT ha)
  let g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := ∑ a ∈ T, (if c a then (1 : ℝ) else -1) • φ a
  have heval (I : Finset (Fin n)) (f : Fin n → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x : Fin 3 → ℝ) :
      (∑ b ∈ I, f b) x = ∑ b ∈ I, f b x := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert b I hb ih => simp [Finset.sum_insert, hb, AffineMap.coe_add, ih]
  have hg : ∀ a ∈ T, g (X a) = if c a then (1 : ℝ) else -1 := by
    intro a ha
    dsimp only [g]
    rw [heval]
    simp only [AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [(hφ a ha).1, mul_one]
    · intro b hb hba
      rw [(hφ b hb).2 a ha (Ne.symm hba), mul_zero]
    · exact fun hna => (hna ha).elim
  refine ⟨g, ?_⟩
  intro a ha
  constructor
  · intro hc; rw [hg a ha, hc]; norm_num
  · intro hc; rw [hg a ha, hc]; norm_num

lemma realize_face_colour {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    {c : Fin n → Bool} (hc : Balanced (insert (insert p F) K) c) : ∃ a ∈ F, c a = c p := by
  have hnew := TetStack.stack h hp hF hu
  have htwo := hc.filter_card hnew (c p) (Finset.mem_insert_self (insert p F) K)
  by_contra! hn
  have he : (F.filter fun a => c a = c p) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact hn
  simp [Finset.filter_insert, he] at htwo

lemma realize_balanced_subset {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hK : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) :
    ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K ∧ SeparableOn X S c := by
  induction hK with
  | tile hT =>
    obtain ⟨X, hgp⟩ := realize_exists_gp n
    exact ⟨X, hgp, Stacking.simplex hT, realize_simplex_separable X hgp hT c⟩
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨X, hgp, hstack, g, hg⟩ := ih (fun T hT => hc T (Finset.mem_insert_of_mem hT))
    have hFS : F ⊆ S := by
      obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
      exact hFT.trans (h.tile_subset T hT)
    obtain ⟨a, ha, hac⟩ := realize_face_colour h hp hF hu hc
    let O : Set (Fin 3 → ℝ) := if c p then {y | 0 < g y} else {y | g y < 0}
    have hO : IsOpen O := by
      cases hcp : c p
      · simpa [O, hcp] using (isOpen_lt g.continuous_of_finiteDimensional (continuous_const (y := (0 : ℝ))))
      · simpa [O, hcp] using (isOpen_lt (continuous_const (y := (0 : ℝ))) g.continuous_of_finiteDimensional)
    have haO : X a ∈ O := by
      cases hcp : c p
      · simpa [O, hcp] using (hg a (hFS ha)).2 (hac.trans hcp)
      · simpa [O, hcp] using (hg a (hFS ha)).1 (hac.trans hcp)
    have hfacet := (stacking_facets X hgp hstack F).mpr ⟨hF, hu⟩
    obtain ⟨U, hU, hne, hb⟩ := realize_beyond_open_meets X (by omega : 1 ≤ 3) hgp
      h.card_lower hfacet hO ha haO
    have hn : 3 + 1 ≤ n := by
      have hcard := Finset.card_le_univ S
      have hl := h.card_lower
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨y, hy, hnew⟩ := realize_generic_update X hgp hn p hU hne
    let Y := Function.update X p y
    have he : ∀ i ∈ S, X i = Y i := by
      intro i hi
      exact (Function.update_of_ne (show i ≠ p from fun e => hp (e ▸ hi)) y X).symm
    refine ⟨Y, hnew, Stacking.stack (realize_stacking_congr hstack he) hp ?_, g, ?_⟩
    · refine ⟨realize_supporting_congr he hfacet, ?_, ?_⟩
      · intro f hz hpos
        change f (Function.update X p y p) < 0
        rw [Function.update_self]
        exact (hb y hy).2.1 f (fun a ha => by rw [he a (hFS ha)]; exact hz a ha)
          (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
      · intro G hG hn f hz hpos
        change 0 < f (Function.update X p y p)
        rw [Function.update_self]
        exact (hb y hy).2.2 G (realize_supporting_congr (fun a ha => (he a ha).symm) hG) hn f
          (fun a ha => by rw [he a (hG.1 ha)]; exact hz a ha)
          (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        have hyo := (hb y hy).1
        simp only [Y, Function.update_self]
        cases hcp : c p <;> simpa [O, hcp] using hyo
      · rw [← he i hi]
        exact hg i hi

theorem exists_realization_separable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) :
    ∃ X : Config n 3, Realizes X K ∧ Separable X c := by
  obtain ⟨X, hgp, hstack, g, hg⟩ := realize_balanced_subset hK hc
  exact ⟨X, ⟨hgp, hstack⟩, (separable_iff_strictlySeparates X c).mpr
    ⟨g, fun i => hg i (Finset.mem_univ _)⟩⟩

end Laminar
