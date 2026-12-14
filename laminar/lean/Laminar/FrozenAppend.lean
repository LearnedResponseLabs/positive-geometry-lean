/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenBeyondOpen
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

def frozenAppend (X : Config n k) (y : Fin k → ℝ) : Config (n+1) k := Fin.lastCases y X

@[simp] lemma frozen_append_old (X : Config n k) (y : Fin k → ℝ) (i : Fin n) :
    frozenAppend X y i.castSucc = X i := by simp [frozenAppend]

@[simp] lemma frozen_append_last (X : Config n k) (y : Fin k → ℝ) :
    frozenAppend X y (Fin.last n) = y := by simp [frozenAppend]

lemma frozen_old_range {s : Finset (Fin (n+1))} (hn : Fin.last n ∉ s) :
    s ⊆ Finset.univ.map Fin.castSuccEmb := by
  intro a ha
  have hne : a ≠ Fin.last n := fun he => hn (he ▸ ha)
  exact Finset.mem_map.mpr ⟨a.castPred hne, Finset.mem_univ _, by simp⟩

lemma frozen_append_old_independent (X : Config n k) (hgp : GeneralPosition X) (y : Fin k → ℝ)
    (s : Finset (Fin (n+1))) (hs : s.card ≤ k+1) (hn : Fin.last n ∉ s) :
    AffineIndependent ℝ (fun i : s => frozenAppend X y i) := by
  let T := frozenPull Fin.castSuccEmb s
  have hmap : T.map Fin.castSuccEmb = s := frozen_map_pull _ (frozen_old_range hn)
  have hTc : T.card = s.card := by rw [← hmap, Finset.card_map]
  let e : s ↪ T := ⟨fun a => ⟨a.val.castPred (fun he => hn (he ▸ a.property)), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa using a.property⟩, by
        intro a b he
        apply Subtype.ext
        apply Fin.ext
        exact congrArg (fun c : T => (c.val : ℕ)) he⟩
  have hi := (hgp T (by omega)).comp_embedding e
  convert hi using 1
  funext a
  have he : (e a).val.castSucc = a.val := by apply Fin.ext; rfl
  rw [← he, frozen_append_old]
  rfl

lemma frozen_append_avoid_span (X : Config n k) (y : Fin k → ℝ) (hn : k ≤ n)
    (hy : ∀ T : Finset (Fin n), T.card = k →
      ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ T, g (X a) = 0) ∧ g y ≠ 0)
    (s : Finset (Fin (n+1))) (hs : s.card ≤ k) (hnlast : Fin.last n ∉ s) :
    y ∉ affineSpan ℝ (frozenAppend X y '' (s : Set (Fin (n+1)))) := by
  let T := frozenPull Fin.castSuccEmb s
  have hmap : T.map Fin.castSuccEmb = s := frozen_map_pull _ (frozen_old_range hnlast)
  have hTc : T.card = s.card := by rw [← hmap, Finset.card_map]
  obtain ⟨U, hTU, _, hUc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T)
    (show T.card ≤ k by omega) (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa)
  obtain ⟨g, hg, hgy⟩ := hy U hUc
  intro hspan
  apply hgy
  have heq : Set.EqOn g (0 : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
      (frozenAppend X y '' (s : Set (Fin (n+1)))) := by
    rintro z ⟨a, ha, rfl⟩
    rw [← hmap] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    simpa using hg b (hTU hb)
  exact AffineMap.eqOn_affineSpan heq hspan

lemma frozen_append_gp (X : Config n k) (hgp : GeneralPosition X) (y : Fin k → ℝ)
    (hn : k ≤ n)
    (hy : ∀ T : Finset (Fin n), T.card = k →
      ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ T, g (X a) = 0) ∧ g y ≠ 0) :
    GeneralPosition (frozenAppend X y) := by
  intro s hs
  by_cases hl : Fin.last n ∈ s
  · let i : s := ⟨Fin.last n, hl⟩
    let r := s.erase (Fin.last n)
    have hrc : r.card ≤ k := by dsimp [r]; rw [Finset.card_erase_of_mem hl]; omega
    have hir := frozen_append_old_independent X hgp y r (by omega) (Finset.notMem_erase _ _)
    let e : {a : s // a ≠ i} ↪ r := ⟨fun a => ⟨a.val.val, Finset.mem_erase.mpr
      ⟨fun he => a.property (Subtype.ext he), a.val.property⟩⟩, by
        intro a b he
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun c : r => c.val) he⟩
    have hi : AffineIndependent ℝ (fun a : {a : s // a ≠ i} => frozenAppend X y a.val) := hir.comp_embedding e
    refine AffineIndependent.affineIndependent_of_notMem_span
      (p := fun a : s => frozenAppend X y a) (i := i) hi ?_
    change frozenAppend X y (Fin.last n) ∉ affineSpan ℝ ((fun a : s => frozenAppend X y a) '' {a | a ≠ i})
    rw [frozen_append_last]
    intro hh
    apply frozen_append_avoid_span X y hn hy r hrc (Finset.notMem_erase _ _)
    apply (affineSpan_mono ℝ ?_) hh
    rintro z ⟨a, ha, rfl⟩
    exact ⟨a.val, Finset.mem_erase.mpr ⟨fun he => ha (Subtype.ext he), a.property⟩, rfl⟩
  · exact frozen_append_old_independent X hgp y s hs hl

end Laminar
