/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSeven

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma realize_no_spine_block {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hn : ¬ ∃ a b, IsSpine K a b) :
    ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K ∧
      ∀ c : Fin n → Bool, Balanced K c → ¬ SeparableOn X S c := by
  obtain ⟨A,B,hA,hAc,hnA,g⟩ := realize_seven_core h hn
  obtain ⟨Z,hZ,hsZ,hbZ⟩ := realize_seven_block hA hAc hnA
  obtain ⟨X,hX,hsX,he⟩ := g.realize hA Z hZ hsZ
  refine ⟨X,hX,hsX,?_⟩
  intro c hc hsep
  exact hbZ c (fun T hT => hc T (g.tiles hT)) (realize_separable_restrict g.labels he hsep)

theorem exists_realization_blocking_iff {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    (∃ X : Config n 3, Realizes X K ∧ ∀ c : Fin n → Bool, Balanced K c → ¬ Separable X c) ↔
      ¬ ∃ a b : Fin n, IsSpine K a b := by
  constructor
  · exact realize_blocking_implies_no_spine hK
  · intro hn
    obtain ⟨X,hgp,hstack,hb⟩ := realize_no_spine_block hK hn
    exact ⟨X,⟨hgp,hstack⟩,fun c hc hsep => hb c hc ((realize_separableOn_univ X c).mpr hsep)⟩

end Laminar
