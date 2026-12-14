/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSpineThin
import Laminar.ColourEdges

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colour_ne_not (a : Fin n) (c : Fin n → Bool) : c ≠ (fun x => !c x) := by
  intro he
  have hh := congrFun he a
  cases hv : c a <;> simp [hv] at hh

lemma balanced_apart {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    {c d : Fin n → Bool} (hc : Balanced K c) (hd : Balanced K d)
    (hne : d ≠ c) (hflip : d ≠ (fun x => !c x)) : ColourApart K c d := by
  classical
  intro a b hab hedge hcab hdab
  let M := (colourings Finset.univ K).filter fun e => e a = e b
  have hcM : c ∈ M := Finset.mem_filter.mpr ⟨mem_colourings.mpr ⟨hc, by simp⟩, hcab⟩
  have hnM : (fun x => !c x) ∈ M := Finset.mem_filter.mpr
    ⟨mem_colourings.mpr ⟨balanced_not h hc, by simp⟩, by simp [hcab]⟩
  have hdM : d ∈ M := Finset.mem_filter.mpr ⟨mem_colourings.mpr ⟨hd, by simp⟩, hdab⟩
  have he : ({c, fun x => !c x} : Finset (Fin n → Bool)) = M :=
    Finset.eq_of_subset_of_card_le (by simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hcM hnM)
      (by rw [Finset.card_pair (colour_ne_not a c)]; exact (h.colourings_edge_card hab hedge).le)
  rw [← he] at hdM
  simp [hne, hflip] at hdM

def thinColourings (K : Finset (Finset (Fin n))) : Finset (Fin n → Bool) := by
  classical
  exact (colourings Finset.univ K).filter fun c => Thin K c

@[simp] lemma mem_thinColourings {K : Finset (Finset (Fin n))} {c : Fin n → Bool} :
    c ∈ thinColourings K ↔ Balanced K c ∧ Thin K c := by
  classical
  simp [thinColourings]

theorem thin_ncard (hn : 6 ≤ n) {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) :
    ((∃ a b, IsSpine K a b) → {c : Fin n → Bool | Balanced K c ∧ Thin K c}.ncard = 4) ∧
      ((¬ ∃ a b, IsSpine K a b) → {c : Fin n → Bool | Balanced K c ∧ Thin K c}.ncard = 2) := by
  classical
  have hset : {c : Fin n → Bool | Balanced K c ∧ Thin K c} = ↑(thinColourings K) := by ext c; simp
  rw [hset, Set.ncard_coe_finset]
  have hK : 3 ≤ K.card := by
    have hh := h.card
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    omega
  constructor
  · rintro ⟨a, b, hs⟩
    have he : thinColourings K = (colourings Finset.univ K).filter fun c => ¬ c a = c b := by
      ext c
      simp only [mem_thinColourings, Finset.mem_filter, mem_colourings, Finset.mem_univ,
        not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]
      exact and_congr_right (fun hc => h.spine_thin_iff hK hc hs)
    rw [he]
    have hsum := Finset.card_filter_add_card_filter_not (s := colourings Finset.univ K) (fun c => c a = c b)
    have htotal := h.colourings_card
    obtain ⟨T, hT⟩ := h.nonempty
    have hmono := h.colourings_edge_card hs.1 ⟨T, hT, hs.2 T hT⟩
    omega
  · intro hno
    obtain ⟨c, hc, ht⟩ := hthin
    have hcM : c ∈ thinColourings K := mem_thinColourings.mpr ⟨hc, ht⟩
    have hnM : (fun x => !c x) ∈ thinColourings K := mem_thinColourings.mpr ⟨balanced_not h hc, thin_not ht⟩
    have he : thinColourings K = {c, fun x => !c x} := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hd
        by_cases hdc : d = c
        · exact Or.inl hdc
        by_cases hdn : d = (fun x => !c x)
        · exact Or.inr hdn
        obtain ⟨hd, htd⟩ := mem_thinColourings.mp hd
        exact False.elim (hno (h.two_thin_spine hc hd ht htd (balanced_apart h hc hd hdc hdn)))
      · rintro (rfl | rfl)
        · exact hcM
        · exact hnM
    rw [he, Finset.card_pair (colour_ne_not ⟨0, by omega⟩ c)]

end Laminar
