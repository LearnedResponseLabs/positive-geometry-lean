/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourRestriction
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- Four types, each occurring once in each tile. -/
def ColourFrame (K : Finset (Finset (Fin n))) (f : Fin n → Fin 4) : Prop :=
  ∀ T ∈ K, Set.InjOn f (T : Set (Fin n))

lemma colour_face_missing {T F : Finset (Fin n)} (hT : T.card = 4)
    (hF : F.card = 3) (hFT : F ⊆ T) : ∃ q ∈ T, q ∉ F ∧ insert q F = T := by
  classical
  have hc : (T \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFT, hT, hF]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
  have hm : q ∈ T \ F := by rw [hq]; simp
  refine ⟨q, (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2, ?_⟩
  ext a
  constructor
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (Finset.mem_sdiff.mp hm).1
    · exact hFT ha
  · intro ha
    by_cases haf : a ∈ F
    · exact Finset.mem_insert_of_mem haf
    · have ham : a ∈ T \ F := Finset.mem_sdiff.mpr ⟨ha, haf⟩
      rw [hq] at ham
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ham))

lemma TetStack.frame {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : ∃ f, ColourFrame K f := by
  classical
  induction h with
  | @tile T hc =>
    let e : T ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hc)
    refine ⟨fun a => if ha : a ∈ T then e ⟨a, ha⟩ else 0, ?_⟩
    intro U hU
    have he := Finset.mem_singleton.mp hU
    subst U
    intro a ha b hb hab
    change a ∈ T at ha
    change b ∈ T at hb
    simp only [dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (e.injective hab)
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
    obtain ⟨q, hqT, hqF, hq⟩ := colour_face_missing (h.tile_card T hT) hF hFT
    have hpF : p ∉ F := fun hm => hp (h.tile_subset T hT (hFT hm))
    let g : Fin n → Fin 4 := Function.update f p (f q)
    refine ⟨g, ?_⟩
    intro U hU a ha b hb hab
    rcases Finset.mem_insert.mp hU with rfl | hU
    · change a ∈ insert p F at ha
      change b ∈ insert p F at hb
      rcases Finset.mem_insert.mp ha with ha | ha
      · subst a
        rcases Finset.mem_insert.mp hb with hb | hb
        · subst b
          rfl
        · have hbp : b ≠ p := fun he => hpF (he ▸ hb)
          have hh : f q = f b := by simpa [g, Function.update, hbp] using hab
          have hqb := hf T hT hqT (hFT hb) hh
          exact False.elim (hqF (hqb ▸ hb))
      · have hap : a ≠ p := fun he => hpF (he ▸ ha)
        rcases Finset.mem_insert.mp hb with hb | hb
        · subst b
          have hh : f a = f q := by simpa [g, Function.update, hap] using hab
          have haq := hf T hT (hFT ha) hqT hh
          exact False.elim (hqF (haq ▸ ha))
        · have hbp : b ≠ p := fun he => hpF (he ▸ hb)
          apply hf T hT (hFT ha) (hFT hb)
          simpa [g, Function.update, hap, hbp] using hab
    · have hap : a ≠ p := fun he => hp (he ▸ h.tile_subset U hU ha)
      have hbp : b ≠ p := fun he => hp (he ▸ h.tile_subset U hU hb)
      apply hf U hU ha hb
      simpa [g, Function.update, hap, hbp] using hab

lemma ColourFrame.image_tile {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    {T : Finset (Fin n)} (hT : T ∈ K) : T.image f = Finset.univ := by
  classical
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_image_of_injOn (hf T hT), h.tile_card T hT]
  simp

lemma ColourFrame.partition {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    (Q : Finset (Fin 4)) (hQ : Q.card = 2) : Balanced K (fun a => decide (f a ∈ Q)) := by
  classical
  intro T hT
  have he : (T.filter fun a => decide (f a ∈ Q) = true).image f = Q := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simpa using (Finset.mem_filter.mp ha).2
    · intro hx
      have hxm : x ∈ T.image f := by rw [hf.image_tile h hT]; simp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxm
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by simpa using hx⟩, rfl⟩
  have hinj : Set.InjOn f (↑(T.filter fun a => decide (f a ∈ Q) = true) : Set (Fin n)) :=
    (hf T hT).mono (Finset.filter_subset _ _)
  calc
    _ = ((T.filter fun a => decide (f a ∈ Q) = true).image f).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = Q.card := congrArg Finset.card he
    _ = 2 := hQ

lemma TetStack.frame_determined {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f g : Fin n → Fin 4} (hf : ColourFrame K f) (hg : ColourFrame K g)
    {T : Finset (Fin n)} (hT : T ∈ K) (he : ∀ a ∈ T, f a = g a) :
    ∀ a ∈ S, f a = g a := by
  classical
  have h1 := h.colour_determined (hf.partition h {0, 1} (by decide))
    (hg.partition h {0, 1} (by decide)) hT (fun a ha => by rw [he a ha])
  have h2 := h.colour_determined (hf.partition h {0, 2} (by decide))
    (hg.partition h {0, 2} (by decide)) hT (fun a ha => by rw [he a ha])
  intro a ha
  exact (by decide : ∀ i j : Fin 4,
    decide (i ∈ ({0, 1} : Finset (Fin 4))) = decide (j ∈ ({0, 1} : Finset (Fin 4))) →
    decide (i ∈ ({0, 2} : Finset (Fin 4))) = decide (j ∈ ({0, 2} : Finset (Fin 4))) → i = j)
    (f a) (g a) (h1 a ha) (h2 a ha)

lemma ColourFrame.permute {K : Finset (Finset (Fin n))} {f : Fin n → Fin 4}
    (hf : ColourFrame K f) (σ : Equiv.Perm (Fin 4)) : ColourFrame K (σ ∘ f) := by
  intro T hT a ha b hb he
  exact hf T hT ha hb (σ.injective he)

noncomputable def ColourFrame.tileEquiv {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    {T : Finset (Fin n)} (hT : T ∈ K) : T ≃ Fin 4 :=
  Equiv.ofBijective (fun a => f a) ⟨fun a b he => Subtype.ext (hf T hT a.property b.property he), by
    intro i
    have hm : i ∈ T.image f := by rw [hf.image_tile h hT]; simp
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
    exact ⟨⟨a, ha⟩, he⟩⟩

lemma TetStack.frames_permutation {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f g : Fin n → Fin 4} (hf : ColourFrame K f) (hg : ColourFrame K g) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ a ∈ S, σ (f a) = g a := by
  obtain ⟨T, hT⟩ := h.nonempty
  let e := hf.tileEquiv h hT
  let d := hg.tileEquiv h hT
  let σ : Equiv.Perm (Fin 4) := e.symm.trans d
  refine ⟨σ, h.frame_determined (hf.permute σ) hg hT ?_⟩
  intro a ha
  change d (e.symm (e ⟨a, ha⟩)) = g a
  rw [e.symm_apply_apply]
  rfl

lemma Balanced.frame_partition {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    {c : Fin n → Bool} (hc : Balanced K c) :
    ∃ Q : Finset (Fin 4), Q.card = 2 ∧ ∀ a ∈ S, c a = decide (f a ∈ Q) := by
  classical
  obtain ⟨T, hT⟩ := h.nonempty
  let Q := (T.filter fun a => c a = true).image f
  have hQ : Q.card = 2 := by
    rw [Finset.card_image_of_injOn ((hf T hT).mono (Finset.filter_subset _ _))]
    exact hc T hT
  refine ⟨Q, hQ, h.colour_determined hc (hf.partition h Q hQ) hT ?_⟩
  intro a ha
  have he : f a ∈ Q ↔ c a = true := by
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
      have hba := hf T hT (Finset.mem_filter.mp hb).1 ha he
      exact hba ▸ (Finset.mem_filter.mp hb).2
    · intro hm
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hm⟩, rfl⟩
  simp only [he, Bool.decide_eq_true]

end Laminar
