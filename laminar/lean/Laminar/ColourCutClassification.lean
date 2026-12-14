/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourWordCuts

noncomputable section
namespace Laminar

theorem ColourSlots.isomorphic_of_cuts {n m : ℕ} (s u : ColourSlots n (m + 3))
    (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < m + 3 → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hw : ∀ i, i + 1 < m + 3 → ∀ k, u.slot i k = u.slot (i + 1) k ↔ k ≠ w i)
    (hvn : ∀ i, i + 2 < m + 3 → v i ≠ v (i + 1))
    (hwn : ∀ i, i + 2 < m + 3 → w i ≠ w (i + 1))
    (a b : Fin 3)
    (hva : ∀ i, i < m + 1 → colourChangeWord v i ≠ a)
    (hwb : ∀ i, i < m + 1 → colourChangeWord w i ≠ b)
    (hc : colourWordCuts m (colourChangeWord v) = colourWordCuts m (colourChangeWord w)) :
    ∃ τ : Equiv.Perm (Fin n), relabelTiles τ s.tiles = u.tiles := by
  obtain ⟨ρ, hρ⟩ := colourWordCuts_same (colourChangeWord v) (colourChangeWord w) a b hva hwb hc
  exact s.isomorphic_of_word u v w hv hw hvn hwn ρ (fun i hi => hρ i (by omega))

theorem ColourSlots.isomorphic_of_reflected_cuts {n m : ℕ} (s u : ColourSlots n (m + 3))
    (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < m + 3 → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hw : ∀ i, i + 1 < m + 3 → ∀ k, u.slot i k = u.slot (i + 1) k ↔ k ≠ w i)
    (hvn : ∀ i, i + 2 < m + 3 → v i ≠ v (i + 1))
    (hwn : ∀ i, i + 2 < m + 3 → w i ≠ w (i + 1))
    (a b : Fin 3)
    (hva : ∀ i, i < m + 1 → colourChangeWord v i ≠ a)
    (hwb : ∀ i, i < m + 1 → colourChangeWord w i ≠ b)
    (hc : colourWordCuts m (colourChangeWord v) = colourReflectCuts (colourWordCuts m (colourChangeWord w))) :
    ∃ τ : Equiv.Perm (Fin n), relabelTiles τ s.tiles = u.tiles := by
  have hrstep : ∀ i, i + 1 < m + 3 → ∀ k,
      u.reverse.slot i k = u.reverse.slot (i + 1) k ↔ k ≠ w (m + 1 - i) := by
    simpa using u.reverse_step w hw
  have hrn : ∀ i, i + 2 < m + 3 → w (m + 1 - i) ≠ w (m + 1 - (i + 1)) := by
    intro i hi
    have h1 : m + 1 - i = (m - i) + 1 := by omega
    have h2 : m + 1 - (i + 1) = m - i := by omega
    rw [h1, h2]
    exact (hwn (m - i) (by omega)).symm
  have hra : ∀ i, i < m + 1 → colourChangeWord (fun j => w (m + 1 - j)) i ≠ b := by
    intro i hi
    rw [colourChangeWord_reverse m w hi]
    exact hwb (m - i) (by omega)
  have hrc : colourWordCuts m (colourChangeWord v) =
      colourWordCuts m (colourChangeWord (fun j => w (m + 1 - j))) := by
    rw [colourChangeCuts_reverse]
    exact hc
  obtain ⟨τ, hτ⟩ := s.isomorphic_of_cuts u.reverse v (fun j => w (m + 1 - j))
    hv hrstep hvn hrn a b hva hra hrc
  exact ⟨τ, by simpa using hτ⟩

theorem colourDecodedSlots_iso_iff (m : ℕ) (C D : Finset (Fin m)) :
    (∃ τ : Equiv.Perm (Fin (m + 6)), relabelTiles τ (colourDecodedSlots m C).tiles =
      (colourDecodedSlots m D).tiles) ↔ C = D ∨ C = colourReflectCuts D := by
  let v := colourChangesOfWord (colourCutWord C)
  let w := colourChangesOfWord (colourCutWord D)
  have hv : ∀ i, colourChangeWord v i = colourCutWord C i := fun i => colourChangesOfWord_letter _ i
  have hw : ∀ i, colourChangeWord w i = colourCutWord D i := fun i => colourChangesOfWord_letter _ i
  have hc : colourWordCuts m (colourChangeWord v) = C := by rw [colourWordCuts_congr (fun i _ => hv i), colourCutWord_cuts]
  have hd : colourWordCuts m (colourChangeWord w) = D := by rw [colourWordCuts_congr (fun i _ => hw i), colourCutWord_cuts]
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨ρ, hρ | hρ⟩ := (colourDecodedSlots m C).word_invariant (colourDecodedSlots m D)
      (by omega) (colourDecodedSlots_stacked m C) v w (colourDecodedSlots_step m C)
      (colourDecodedSlots_step m D) (fun i _ => colourChangesOfWord_ne _ i) τ hτ
    · left
      have hh := colourWordCuts_permute ρ (m := m) (v := colourChangeWord v)
        (w := colourChangeWord w) (fun i hi => hρ i (by omega))
      simpa only [hc, hd] using hh
    · right
      have hr : ∀ i, i < m + 1 → ρ (colourChangeWord v i) = colourChangeWord w (m - i) := by
        intro i hi
        have hh := hρ i (by omega)
        have he : m + 3 - 2 - i = m - i + 1 := by omega
        simpa only [colourChangeWord, Nat.add_sub_cancel, he] using hh
      have hh := colourWordCuts_permute ρ hr
      rw [colourWordCuts_reverse, hc, hd] at hh
      exact hh
  · intro hcd
    have hva : ∀ i, i < m + 1 → colourChangeWord v i ≠ 2 := by
      intro i _; rw [hv]; exact colourBinaryWord_avoid _ i
    have hwb : ∀ i, i < m + 1 → colourChangeWord w i ≠ 2 := by
      intro i _; rw [hw]; exact colourBinaryWord_avoid _ i
    rcases hcd with hcd | hcd
    · exact (colourDecodedSlots m C).isomorphic_of_cuts (colourDecodedSlots m D) v w
        (colourDecodedSlots_step m C) (colourDecodedSlots_step m D)
        (fun i _ => colourChangesOfWord_ne _ i) (fun i _ => colourChangesOfWord_ne _ i)
        2 2 hva hwb (by rw [hc, hd, hcd])
    · exact (colourDecodedSlots m C).isomorphic_of_reflected_cuts (colourDecodedSlots m D) v w
        (colourDecodedSlots_step m C) (colourDecodedSlots_step m D)
        (fun i _ => colourChangesOfWord_ne _ i) (fun i _ => colourChangesOfWord_ne _ i)
        2 2 hva hwb (by rw [hc, hd, hcd])

theorem colourDecodedSlots_surjective (m : ℕ) {K : Finset (Finset (Fin (m + 6)))}
    (h : TetStack Finset.univ K) (hthin : ∃ c, Balanced K c ∧ Thin K c) :
    ∃ (C : Finset (Fin m)) (τ : Equiv.Perm (Fin (m + 6))),
      relabelTiles τ K = (colourDecodedSlots m C).tiles := by
  obtain ⟨c, hc, ht⟩ := hthin
  obtain ⟨A, B, hp⟩ := h.thin_path hc ht
  obtain ⟨o⟩ := hp.ordered
  have hlen : o.tiles.length = m + 3 := by
    have hk := h.card
    have hl : o.tiles.toFinset.card = o.tiles.length := List.toFinset_card_of_nodup o.nodup
    rw [o.cover] at hl
    simp only [Finset.card_univ, Fintype.card_fin] at hk
    omega
  have hex : ∃ (s : ColourSlots (m + 6) (m + 3)) (v : ℕ → Fin 4), s.tiles = K ∧
      (∀ i, i + 1 < m + 3 → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i) ∧
      (∀ i, i + 2 < m + 3 → v i ≠ v (i + 1)) := by
    rw [← hlen]
    obtain ⟨s, v, hfill, _, hv, hn⟩ := o.exists_encoding h
    exact ⟨s, v, hfill, hv, hn⟩
  obtain ⟨s, v, hfill, hv, hn⟩ := hex
  have hs : TetStack Finset.univ s.tiles := hfill.symm ▸ h
  obtain ⟨a, ha⟩ := s.exists_avoided_letter hs v hv (hfill.symm ▸ ⟨c, hc, ht⟩)
  let C := colourWordCuts m (colourChangeWord v)
  let w := colourChangesOfWord (colourCutWord C)
  have hw : ∀ i, colourChangeWord w i = colourCutWord C i := fun i => colourChangesOfWord_letter _ i
  have hcuts : colourWordCuts m (colourChangeWord v) = colourWordCuts m (colourChangeWord w) := by
    rw [colourWordCuts_congr (fun i _ => hw i), colourCutWord_cuts]
  obtain ⟨τ, hτ⟩ := s.isomorphic_of_cuts (colourDecodedSlots m C) v w hv (colourDecodedSlots_step m C)
    hn (fun i _ => colourChangesOfWord_ne _ i) a 2 (fun i hi => ha i (by omega))
    (by intro i _; rw [hw]; exact colourBinaryWord_avoid _ i) hcuts
  exact ⟨C, τ, by simpa only [hfill] using hτ⟩

end Laminar
