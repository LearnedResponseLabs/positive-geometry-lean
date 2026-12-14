/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs
import Laminar.FrozenGenericPoint
import Laminar.ColourBridge
import Laminar.ColourBasic
import Laminar.GeneralPositionFixtures

noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma realize_supporting_congr {X Y : Config n k} {S F : Finset (Fin n)}
    (he : ∀ i ∈ S, X i = Y i) (h : SupportingIn X S F) : SupportingIn Y S F := by
  obtain ⟨hFS, hc, g, hz, hp⟩ := h
  exact ⟨hFS, hc, g, fun a ha => by rw [← he a (hFS ha)]; exact hz a ha,
    fun a ha hn => by rw [← he a ha]; exact hp a ha hn⟩

lemma realize_beyond_congr {X Y : Config n k} {S F : Finset (Fin n)} {p : Fin n}
    (he : ∀ i ∈ insert p S, X i = Y i) (h : BeyondOnly X S F p) : BeyondOnly Y S F p := by
  have hs : ∀ i ∈ S, X i = Y i := fun i hi => he i (Finset.mem_insert_of_mem hi)
  refine ⟨realize_supporting_congr hs h.1, ?_, ?_⟩
  · intro g hz hp
    rw [← he p (Finset.mem_insert_self _ _)]
    exact h.2.1 g (fun a ha => by rw [hs a (h.1.1 ha)]; exact hz a ha)
      (fun a ha hn => by rw [hs a ha]; exact hp a ha hn)
  · intro G hG hn g hz hp
    have hG' := realize_supporting_congr (fun i hi => (hs i hi).symm) hG
    rw [← he p (Finset.mem_insert_self _ _)]
    exact h.2.2 G hG' hn g (fun a ha => by rw [hs a (hG.1 ha)]; exact hz a ha)
      (fun a ha hn => by rw [hs a ha]; exact hp a ha hn)

lemma realize_stacking_congr {X Y : Config n k} {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) (he : ∀ i ∈ S, X i = Y i) :
    Stacking Y S K := by
  induction h with
  | simplex hc => exact Stacking.simplex hc
  | @stack S F K p h hp hb ih =>
    exact Stacking.stack (ih (fun i hi => he i (Finset.mem_insert_of_mem hi))) hp
      (realize_beyond_congr he hb)

/-- Replace one label by a fresh generic point, keeping all other labels fixed. -/
lemma realize_generic_update (X : Config n k) (hgp : GeneralPosition X) (hn : k + 1 ≤ n)
    (p : Fin n) {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, GeneralPosition (Function.update X p y) := by
  obtain ⟨y, hy, hnew⟩ := frozen_generic_point X hgp hn hU hne
  let e : Fin n ↪ Fin (n + 1) :=
    ⟨fun i => if i = p then Fin.last n else i.castSucc, by
      intro i j hij
      by_cases hi : i = p <;> by_cases hj : j = p
      · exact hi.trans hj.symm
      · have hv := congrArg Fin.val hij
        simp [hi, hj] at hv
        omega
      · have hv := congrArg Fin.val hij
        simp [hi, hj] at hv
        omega
      · simpa [hi, hj] using hij⟩
  refine ⟨y, hy, ?_⟩
  have hg := frozen_map_gp (frozenAppend X y) hnew e
  convert hg using 1
  funext i
  change Function.update X p y i = frozenAppend X y (if i = p then Fin.last n else i.castSucc)
  by_cases hi : i = p
  · subst i; simp
  · simp [hi]

/-- A generic configuration exists for any finite number of labels. -/
lemma realize_exists_gp (n : ℕ) : ∃ X : Config n 3, GeneralPosition X := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 6
    · exact ⟨fun i => Fixtures.moment6 (Fin.castLE hn i),
        frozen_map_gp Fixtures.moment6 Fixtures.moment6_gp (Fin.castLEEmb hn)⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨X, hX⟩ := ih m (by omega)
      obtain ⟨y, _, hy⟩ := frozen_generic_point X hX (by omega) isOpen_univ Set.univ_nonempty
      exact ⟨frozenAppend X y, hy⟩

/-- Realization existence generalized to a subset of the fixed label type. -/
lemma realize_tetStack_subset {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hK : TetStack S K) : ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K := by
  induction hK with
  | tile hc =>
    obtain ⟨X, hX⟩ := realize_exists_gp n
    exact ⟨X, hX, Stacking.simplex hc⟩
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨X, hgp, hstack⟩ := ih
    have hFS : F ⊆ S := by
      obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
      exact hFT.trans (h.tile_subset T hT)
    have hfacet := (stacking_facets X hgp hstack F).mpr ⟨hF, hu⟩
    obtain ⟨U, hU, hne, hb⟩ := frozen_beyond_open X (by omega : 1 ≤ 3) hgp h.card_lower hfacet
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
    refine ⟨Y, hnew, Stacking.stack (realize_stacking_congr hstack he) hp ?_⟩
    refine ⟨realize_supporting_congr he hfacet, ?_, ?_⟩
    · intro g hz hpos
      change g (Function.update X p y p) < 0
      rw [Function.update_self]
      exact (hb y hy).1 g (fun a ha => by rw [he a (hFS ha)]; exact hz a ha)
        (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
    · intro G hG hn g hz hpos
      change 0 < g (Function.update X p y p)
      rw [Function.update_self]
      exact (hb y hy).2 G (realize_supporting_congr (fun a ha => (he a ha).symm) hG) hn g
        (fun a ha => by rw [he a (hG.1 ha)]; exact hz a ha)
        (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)

theorem tetStack_realizable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    ∃ X : Config n 3, Realizes X K := by
  exact realize_tetStack_subset hK

end Laminar
