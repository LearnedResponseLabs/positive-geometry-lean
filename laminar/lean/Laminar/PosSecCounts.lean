/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecCrossings

noncomputable section
namespace Laminar
attribute [local irreducible] bookT bookF

def posSecPos {m : ℕ} (X : Config (m + 4) 3) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple (m + 2) i j k →
    0 < bookF X 0 (Fin.last (m + 3)) (posSecPage m) i j k t

def posSecNeg {m : ℕ} (X : Config (m + 4) 3) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple (m + 2) i j k →
    bookF X 0 (Fin.last (m + 3)) (posSecPage m) i j k t < 0

lemma posSec_five_intervals (X : Config 5 3) (hpos : AllPositive X) : posSecPos X ∧ posSecNeg X := by
  have hD := posSec_data X hpos
  have ht := book_crossing_mem X hD.real hD.hab hD.hm hD.inj hD.ne 0 (by omega)
  let t0 := bookT X 0 (Fin.last 4) (posSecPage 1) 0
  change 0 < t0 ∧ t0 < 1 at ht
  constructor
  · refine ⟨(t0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro i j k h
    obtain ⟨rfl, rfl, rfl⟩ := posSec_triple_three h
    exact (posSecF_zero X hpos (by omega) _).1.mpr (by linarith)
  · refine ⟨t0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro i j k h
    obtain ⟨rfl, rfl, rfl⟩ := posSec_triple_three h
    exact (posSecF_zero X hpos (by omega) _).2.mpr (by linarith)

lemma posSec_six_positive (X : Config 6 3) (hpos : AllPositive X) : posSecPos X := by
  have hD := posSec_data X hpos
  have ht0 := book_crossing_mem X hD.real hD.hab hD.hm hD.inj hD.ne 0 (by omega)
  have ht1 := book_crossing_mem X hD.real hD.hab hD.hm hD.inj hD.ne 1 (by omega)
  have hlt := posSec_crossing_increasing X hpos 0 (by omega)
  let t0 := bookT X 0 (Fin.last 5) (posSecPage 2) 0
  let t1 := bookT X 0 (Fin.last 5) (posSecPage 2) 1
  change 0 < t0 ∧ t0 < 1 at ht0
  change 0 < t1 ∧ t1 < 1 at ht1
  change t0 < t1 at hlt
  refine ⟨(t0 + t1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  intro i j k h
  rcases posSec_triple_four h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (posSecF_zero X hpos (by omega) _).1.mpr (by linarith)
  · exact (posSecF_one X hpos (by omega) _).1.mpr (by linarith)

lemma posSec_not_negative {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (hm : 2 ≤ m) :
    ¬ posSecNeg X := by
  rintro ⟨t, ht, hf⟩
  have h0 := (posSecF_zero X hpos (by omega) t).2.mp (hf 0 1 2 (by
    refine ⟨by omega, by omega, by omega, by decide, by decide⟩))
  have h1 := (posSecF_one X hpos hm t).2.mp (hf 1 2 3 (by
    refine ⟨by omega, by omega, by omega, by decide, by decide⟩))
  have hlt := posSec_crossing_increasing X hpos 0 (by omega)
  linarith

lemma posSec_not_positive {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (hm : 3 ≤ m) :
    ¬ posSecPos X := by
  rintro ⟨t, ht, hf⟩
  have h1 := (posSecF_one X hpos (by omega) t).1.mp (hf 1 2 3 (by
    refine ⟨by omega, by omega, by omega, by decide, by decide⟩))
  have h2 := (posSecF_two X hpos hm t).mp (hf 2 3 4 (by
    refine ⟨by omega, by omega, by omega, by decide, by decide⟩))
  have hlt := posSec_crossing_increasing X hpos 1 (by omega)
  linarith

open Classical in
lemma posSec_count {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    {c | Balanced (positiveTiles m) c ∧ Separable X c}.ncard =
      2 * (1 + (if posSecPos X then 1 else 0) + (if posSecNeg X then 1 else 0)) := by
  have hD := posSec_data X hpos
  rw [posSec_bookTiles]
  exact book_sections_ncard X hD.real hD.hab hD.hm hD.inj hD.ne

theorem positive_sections_five (X : Config 5 3) (hpos : AllPositive X) (c : Fin 5 → Bool)
    (hc : Balanced (positiveTiles 1) c) : Separable X c := by
  have hi := posSec_five_intervals X hpos
  have hcount := posSec_count X hpos
  simp only [if_pos hi.1, if_pos hi.2] at hcount
  have hstack := tetStack_of_stacking X (allPositive_gp X (by omega) hpos) (positive_stacking X hpos)
  have he : {c | Balanced (positiveTiles 1) c ∧ Separable X c} = {c | Balanced (positiveTiles 1) c} := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro c h
      exact h.1
    · rw [balanced_ncard hstack, hcount]
  exact ((Set.ext_iff.mp he c).mpr hc).2

theorem positive_sections_six (X : Config 6 3) (hpos : AllPositive X) :
    {c : Fin 6 → Bool | Balanced (positiveTiles 2) c ∧ Separable X c}.ncard = 4 := by
  rw [posSec_count X hpos, if_pos (posSec_six_positive X hpos),
    if_neg (posSec_not_negative X hpos (by omega))]

lemma posSec_spine_character (m : ℕ) (c : Fin (m + 4) → Bool) :
    (c = spineCol m ∨ c = fun i => !(spineCol m i)) ↔
      ∀ i, (c i = c 0 ↔ i = 0 ∨ i = Fin.last (m + 3)) := by
  constructor
  · rintro (rfl | rfl) <;> intro i <;>
      by_cases hi : i = 0 <;> by_cases hj : i = Fin.last (m + 3) <;>
      simp [spineCol, hi, hj]
  · intro hc
    cases h0 : c 0
    · right
      funext i
      have hi := hc i
      rw [h0] at hi
      clear hc h0
      by_cases he : i = 0 ∨ i = Fin.last (m + 3) <;>
        cases hci : c i <;> simp_all [spineCol]
    · left
      funext i
      have hi := hc i
      rw [h0] at hi
      clear hc h0
      by_cases he : i = 0 ∨ i = Fin.last (m + 3) <;>
        cases hci : c i <;> simp_all [spineCol]

theorem positive_sections_large {m : ℕ} (hm : 3 ≤ m) (X : Config (m + 4) 3) (hpos : AllPositive X)
    (c : Fin (m + 4) → Bool) (hc : Balanced (positiveTiles m) c) :
    Separable X c ↔ ∀ i, (c i = c 0 ↔ i = 0 ∨ i = Fin.last (m + 3)) := by
  have hD := posSec_data X hpos
  have hs : Separable X (spineCol m) := by
    apply spine_separable X hD.gp (positive_stacking X hpos)
    refine ⟨hD.hab, ?_⟩
    intro T hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    simp
  have hb : Balanced (positiveTiles m) (spineCol m) := by
    rw [posSec_bookTiles]
    exact hD.balanced_spine
  have hbn : Balanced (positiveTiles m) (fun i => !(spineCol m i)) := by
    rw [posSec_bookTiles]
    exact hD.balanced_not hD.balanced_spine
  have hne : spineCol m ≠ (fun i => !(spineCol m i)) := by
    intro he
    have he := congrFun he 0
    simp [spineCol] at he
  have hcount := posSec_count X hpos
  rw [if_neg (posSec_not_positive X hpos hm),
    if_neg (posSec_not_negative X hpos (by omega))] at hcount
  have he : ({spineCol m, (fun i => !(spineCol m i))} : Set (Fin (m + 4) → Bool)) =
      {c | Balanced (positiveTiles m) c ∧ Separable X c} := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro c hc
      rcases hc with rfl | hc
      · exact ⟨hb, hs⟩
      · rcases hc with rfl
        exact ⟨hbn, separable_not hs⟩
    · rw [hcount, Set.ncard_pair hne]
  rw [← posSec_spine_character]
  constructor
  · intro hsep
    have hmem : c ∈ {c | Balanced (positiveTiles m) c ∧ Separable X c} := ⟨hc, hsep⟩
    rw [← he] at hmem
    exact hmem
  · intro hcol
    have hmem : c ∈ ({spineCol m, (fun i => !(spineCol m i))} : Set (Fin (m + 4) → Bool)) := hcol
    rw [he] at hmem
    exact hmem.2

end Laminar
