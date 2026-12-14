/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeEmbed
import Laminar.RealizeSpine
import Laminar.SectionBook
import Laminar.PositiveFill
import Laminar.StackFixtureProofs

noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma realize_separable_perm (X : Config n k) (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Separable (fun i => X (σ i)) (fun i => c (σ i)) ↔ Separable X c := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, fun i => by simpa using h (σ.symm i)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, fun i => h (σ i)⟩

lemma realize_separableOn_univ (X : Config n k) (c : Fin n → Bool) :
    SeparableOn X Finset.univ c ↔ Separable X c := by
  rw [separable_iff_strictlySeparates]
  simp [SeparableOn, StrictlySeparates]

def realizeBook6 : Finset (Finset (Fin 6)) := {{0,1,2,3},{0,1,3,4},{0,1,4,5}}
def realizeOrder6 : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![0,5,1,2,3,4] (by decide +kernel)
def realizeColour6 : Fin 6 → Bool := fun i => Fixtures.alternating6 (realizeOrder6 i)
def realizeSwap6 : Equiv.Perm (Fin 6) := Equiv.swap 0 1

def realizeMoment6 : Config 6 3 := fun i => Fixtures.moment6 (realizeOrder6 i)

lemma realize_moment6 : Realizes realizeMoment6 realizeBook6 := by
  refine ⟨frozen_map_gp Fixtures.moment6 Fixtures.moment6_gp realizeOrder6.toEmbedding, ?_⟩
  have h := frozen_stacking_pull Fixtures.moment6 realizeOrder6.toEmbedding
    (positive_stacking Fixtures.moment6 StackFixtures.moment6_positive)
    (by decide +kernel : (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ.map realizeOrder6.toEmbedding)
  have hu : frozenPull realizeOrder6.toEmbedding Finset.univ = Finset.univ := by decide +kernel
  have hk : (positiveTiles 2).image (frozenPull realizeOrder6.toEmbedding) = realizeBook6 := by decide +kernel
  change Stacking (fun i => Fixtures.moment6 (realizeOrder6 i)) Finset.univ realizeBook6
  simpa only [hu, hk, Equiv.coe_toEmbedding] using h

lemma realize_moment6_block : ¬ Separable realizeMoment6 realizeColour6 := by
  intro hs
  exact Fixtures.moment6_blocked ((realize_separable_perm Fixtures.moment6 Fixtures.alternating6 realizeOrder6).mp hs)

lemma realize_moment6_swap : Realizes (fun i => realizeMoment6 (realizeSwap6 i)) realizeBook6 := by
  refine ⟨frozen_map_gp realizeMoment6 realize_moment6.1 realizeSwap6.toEmbedding, ?_⟩
  have h := frozen_stacking_pull realizeMoment6 realizeSwap6.toEmbedding realize_moment6.2
    (by decide +kernel : (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ.map realizeSwap6.toEmbedding)
  have hu : frozenPull realizeSwap6.toEmbedding Finset.univ = Finset.univ := by decide +kernel
  have hk : realizeBook6.image (frozenPull realizeSwap6.toEmbedding) = realizeBook6 := by decide +kernel
  simpa only [hu, hk, Equiv.coe_toEmbedding, realizeMoment6] using h

lemma realize_six_cases (c : Fin 6 → Bool) (hc : Balanced realizeBook6 c)
    (h3 : (Finset.univ.filter fun i => c i = true).card = 3) :
    c = realizeColour6 ∨ c = (fun i => !realizeColour6 i) ∨
    c = (fun i => realizeColour6 (realizeSwap6 i)) ∨ c = (fun i => !realizeColour6 (realizeSwap6 i)) := by
  have hcases := (by
    unfold Balanced realizeBook6 realizeColour6 realizeOrder6 realizeSwap6 Fixtures.alternating6
    decide +kernel : ∀ c : Fin 6 → Bool, Balanced realizeBook6 c →
    (Finset.univ.filter fun i => c i = true).card = 3 →
    (∀ i, c i = realizeColour6 i) ∨ (∀ i, c i = !realizeColour6 i) ∨
    (∀ i, c i = realizeColour6 (realizeSwap6 i)) ∨ (∀ i, c i = !realizeColour6 (realizeSwap6 i))) c hc h3
  rcases hcases with h | h | h | h
  · exact Or.inl (funext h)
  · exact Or.inr (Or.inl (funext h))
  · exact Or.inr (Or.inr (Or.inl (funext h)))
  · exact Or.inr (Or.inr (Or.inr (funext h)))


lemma realize_book6_block (c : Fin 6 → Bool) (hc : Balanced realizeBook6 c)
    (h3 : (Finset.univ.filter fun i => c i = true).card = 3) :
    ∃ X : Config 6 3, Realizes X realizeBook6 ∧ ¬ Separable X c := by
  have hswap : ¬ Separable (fun i => realizeMoment6 (realizeSwap6 i)) (fun i => realizeColour6 (realizeSwap6 i)) :=
    fun hs => realize_moment6_block ((realize_separable_perm realizeMoment6 realizeColour6 realizeSwap6).mp hs)
  rcases realize_six_cases c hc h3 with rfl | rfl | rfl | rfl
  · exact ⟨realizeMoment6, realize_moment6, realize_moment6_block⟩
  · exact ⟨realizeMoment6, realize_moment6, fun hs => realize_moment6_block (by simpa using realize_separable_not hs)⟩
  · exact ⟨_, realize_moment6_swap, hswap⟩
  · exact ⟨_, realize_moment6_swap, fun hs => hswap (by simpa using realize_separable_not hs)⟩

lemma realize_six_block {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hK : TetStack S K) (hS : S.card = 6) {c : Fin n → Bool} (hc : Balanced K c)
    (h3 : (S.filter fun i => c i = true).card = 3) :
    ∃ X : Config n 3, GeneralPosition X ∧ Stacking X S K ∧ ¬ SeparableOn X S c := by
  obtain ⟨e, heS, heK⟩ := section_tetStack_six hK hS
  have heS' : Finset.univ.map e = S := by simpa only [Finset.map_eq_image] using heS.symm
  have heK' : realizeBook6.image (Finset.map e) = K := by
    rw [heK]
    simp [realizeBook6, sectionBookTiles]
  have hb : Balanced realizeBook6 (fun i => c (e i)) := (balanced_map_iff e _ _).mp (heK'.symm ▸ hc)
  have h3' : (Finset.univ.filter fun i => c (e i) = true).card = 3 := by
    rw [← heS', Finset.filter_map, Finset.card_map] at h3
    exact h3
  obtain ⟨Z, hZ, hnZ⟩ := realize_book6_block _ hb h3'
  obtain ⟨X, hX, hsX, heX⟩ := realize_embed_realization Z hZ (by omega) e
  rw [heS', heK'] at hsX
  refine ⟨X, hX, hsX, ?_⟩
  intro hs
  rw [← heS', realize_separableOn_map] at hs
  have hfun : (fun i => X (e i)) = Z := funext heX
  rw [hfun, realize_separableOn_univ] at hs
  exact hnZ hs

end Laminar
