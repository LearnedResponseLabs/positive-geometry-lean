/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourCutClassification
import Laminar.ColourClassCount

noncomputable section
namespace Laminar

lemma colour_relabel_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Finset (Finset (Fin n))) :
    relabelTiles τ (relabelTiles σ K) = relabelTiles (σ.trans τ) K := by
  unfold relabelTiles
  rw [Finset.image_image]
  congr 1
  funext T
  rw [Function.comp_apply, Finset.map_map]
  rfl

@[simp] lemma colour_relabel_refl {n : ℕ} (K : Finset (Finset (Fin n))) :
    relabelTiles (Equiv.refl _) K = K := by
  calc
    _ = K.image id := by
      apply Finset.image_congr
      intro T _
      ext a
      simp
    _ = K := Finset.image_id

def colourFillOrbit {n : ℕ} (K : Finset (Finset (Fin n))) : Set (Finset (Finset (Fin n))) :=
  Set.range (fun σ : Equiv.Perm (Fin n) => relabelTiles σ K)

lemma colourFillOrbit_eq_iff {n : ℕ} (K L : Finset (Finset (Fin n))) :
    colourFillOrbit K = colourFillOrbit L ↔ ∃ σ : Equiv.Perm (Fin n), relabelTiles σ K = L := by
  constructor
  · intro he
    have hm : L ∈ colourFillOrbit L := ⟨Equiv.refl _, colour_relabel_refl L⟩
    rw [← he] at hm
    exact hm
  · rintro ⟨σ, rfl⟩
    ext M
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨σ.symm.trans τ, ?_⟩
      change relabelTiles (σ.symm.trans τ) (relabelTiles σ K) = relabelTiles τ K
      rw [colour_relabel_trans]
      have he : σ.trans (σ.symm.trans τ) = τ := by ext a; simp
      rw [he]
    · rintro ⟨τ, rfl⟩
      exact ⟨σ.trans τ, (colour_relabel_trans σ τ K).symm⟩

lemma colour_pair_orbit_eq_iff {α : Type*} (r : α → α) (hr : Function.Involutive r) (a b : α) :
    ({a, r a} : Set α) = {b, r b} ↔ a = b ∨ a = r b := by
  constructor
  · intro he
    have hm : a ∈ ({b, r b} : Set α) := he ▸ (by simp : a ∈ ({a, r a} : Set α))
    simpa using hm
  · rintro (rfl | rfl)
    · rfl
    · rw [hr, Set.pair_comm]

lemma colour_range_ncard_of_kernel {α β γ : Type*} (f : α → β) (g : α → γ)
    (hkernel : ∀ a b, f a = f b ↔ g a = g b) : (Set.range f).ncard = (Set.range g).ncard := by
  classical
  have rep : ∀ b ∈ Set.range f, ∃ a, f a = b := fun _ hb => hb
  choose r hr using rep
  apply Set.ncard_congr (fun b hb => g (r b hb))
  · intro b hb
    exact ⟨r b hb, rfl⟩
  · intro b c hb hc he
    have hh := (hkernel (r b hb) (r c hc)).mpr he
    simpa only [hr] using hh
  · rintro c ⟨a, rfl⟩
    refine ⟨f a, ⟨a, rfl⟩, ?_⟩
    exact (hkernel _ _).mp (hr _ _)

lemma colour_decoded_orbits_range (m : ℕ) :
    Set.range (fun C : Finset (Fin m) => colourFillOrbit (colourDecodedSlots m C).tiles) =
      fillClasses (m + 6) (fun K => ∃ c, Balanced K c ∧ Thin K c) := by
  ext O
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨(colourDecodedSlots m C).tiles, colourDecodedSlots_stacked m C, colourDecodedSlots_thin m C, rfl⟩
  · rintro ⟨K, hK, ht, hO⟩
    obtain ⟨C, τ, hτ⟩ := colourDecodedSlots_surjective m hK ht
    have he := (colourFillOrbit_eq_iff K (colourDecodedSlots m C).tiles).mpr ⟨τ, hτ⟩
    exact ⟨C, he.symm.trans hO.symm⟩

lemma colour_classes_compositions (m : ℕ) :
    (fillClasses (m + 6) fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      {O : Set (List ℕ) | ∃ l ∈ compositions (m + 1), O = {l, l.reverse}}.ncard := by
  let f : Composition (m + 1) → Set (Finset (Finset (Fin (m + 6)))) :=
    fun c => colourFillOrbit (colourDecodedSlots m (colourCutsEquiv (m + 1) c)).tiles
  let g : Composition (m + 1) → Set (List ℕ) := fun c => {c.blocks, c.blocks.reverse}
  have hf : Set.range f = fillClasses (m + 6) (fun K => ∃ c, Balanced K c ∧ Thin K c) := by
    rw [← colour_decoded_orbits_range]
    ext O
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨colourCutsEquiv (m + 1) c, rfl⟩
    · rintro ⟨C, rfl⟩
      exact ⟨(colourCutsEquiv (m + 1)).symm C, by simp [f]⟩
  have hg : Set.range g = {O : Set (List ℕ) | ∃ l ∈ compositions (m + 1), O = {l, l.reverse}} := by
    ext O
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.blocks, ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩, rfl⟩
    · rintro ⟨l, ⟨hp, hs⟩, rfl⟩
      exact ⟨⟨l, fun hx => hp _ hx, hs⟩, rfl⟩
  rw [← hf, ← hg]
  apply colour_range_ncard_of_kernel
  intro c d
  have hF : f c = f d ↔ c = d ∨ c = d.reverse := by
    change colourFillOrbit _ = colourFillOrbit _ ↔ _
    rw [colourFillOrbit_eq_iff, colourDecodedSlots_iso_iff]
    change colourCutsEquiv (m + 1) c = colourCutsEquiv (m + 1) d ∨
      colourCutsEquiv (m + 1) c = (colourCutsEquiv (m + 1) d).image Fin.rev ↔ _
    rw [← colourCuts_reverse, (colourCutsEquiv (m + 1)).injective.eq_iff,
      (colourCutsEquiv (m + 1)).injective.eq_iff]
  have hG : g c = g d ↔ c = d ∨ c = d.reverse := by
    change ({c.blocks, c.blocks.reverse} : Set (List ℕ)) = {d.blocks, d.blocks.reverse} ↔ _
    rw [colour_pair_orbit_eq_iff List.reverse List.reverse_reverse]
    constructor
    · rintro (he | he)
      · exact Or.inl (Composition.ext he)
      · exact Or.inr (Composition.ext he)
    · rintro (rfl | rfl) <;> simp [Composition.reverse]
  exact hF.trans hG.symm

variable {n : ℕ}

theorem thin_fill_classes_eq (hn : 6 ≤ n) :
    (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      {O : Set (List ℕ) | ∃ l ∈ compositions (n - 5), O = {l, l.reverse}}.ncard := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  exact colour_classes_compositions m

theorem thin_fill_classes_ncard (hn : 6 ≤ n) :
    (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      if n = 6 then 1 else 2 ^ (n - 7) + 2 ^ ((n - 5) / 2 - 1) := by
  exact colour_classes_formula_of_correspondence hn (thin_fill_classes_eq hn)

end Laminar
