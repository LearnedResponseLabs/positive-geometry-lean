/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenDefs
import Laminar.StackSeparators
noncomputable section
namespace Laminar
variable {m n k : ℕ}

lemma frozen_map_gp (X : Config n k) (hgp : GeneralPosition X) (e : Fin m ↪ Fin n) :
    GeneralPosition (fun i => X (e i)) := by
  classical
  intro s hs
  let t := s.map e
  let f : s ↪ t := ⟨fun a => ⟨e a, Finset.mem_map.mpr ⟨a, a.property, rfl⟩⟩,
    fun a b h => Subtype.ext (e.injective (congrArg (fun z : t => (z : Fin n)) h))⟩
  exact (hgp t (by simpa [t] using hs)).comp_embedding f

lemma frozen_map_hull (X : Config n k) (e : Fin m ↪ Fin n) (S : Finset (Fin m)) :
    convexHull ℝ (X '' (S.map e : Set (Fin n))) =
      convexHull ℝ ((fun i => X (e i)) '' (S : Set (Fin m))) := by
  rw [Finset.coe_map, Set.image_image]

lemma frozen_map_supporting (X : Config n k) (e : Fin m ↪ Fin n) (S F : Finset (Fin m)) :
    SupportingIn X (S.map e) (F.map e) ↔ SupportingIn (fun i => X (e i)) S F := by
  simp [SupportingIn, Finset.map_subset_map, Finset.mem_map]

lemma frozen_map_separating (X : Config n k) (e : Fin m ↪ Fin n) (S τ : Finset (Fin m)) :
    SeparatingIn X (S.map e) (τ.map e) ↔ SeparatingIn (fun i => X (e i)) S τ := by
  simp only [SeparatingIn, Finset.map_subset_map, Finset.card_map, Finset.forall_mem_map,
    ← Finset.map_erase, frozen_map_hull]
  simp only [Finset.mem_map, exists_exists_and_eq_and]

/-- Pullback of labels along an embedding, used only on sets in its range. -/
def frozenPull (e : Fin m ↪ Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun a => e a ∈ S

lemma frozen_pull_map (e : Fin m ↪ Fin n) (S : Finset (Fin m)) : frozenPull e (S.map e) = S := by
  ext a
  simp [frozenPull]

lemma frozen_map_pull (e : Fin m ↪ Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.map e) : (frozenPull e S).map e = S := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hb).2
  · intro ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (hS ha)
    exact Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

lemma frozen_pull_insert (e : Fin m ↪ Fin n) (p : Fin m) (S : Finset (Fin n)) :
    frozenPull e (insert (e p) S) = insert p (frozenPull e S) := by
  ext a
  simp [frozenPull]

lemma frozen_map_beyond (X : Config n k) (e : Fin m ↪ Fin n) (S F : Finset (Fin m)) (p : Fin m) :
    BeyondOnly X (S.map e) (F.map e) (e p) ↔ BeyondOnly (fun i => X (e i)) S F p := by
  constructor
  · rintro ⟨hF, hp, hG⟩
    refine ⟨(frozen_map_supporting X e S F).mp hF, ?_, ?_⟩
    · intro g hg hpos
      apply hp g
      · simpa only [Finset.forall_mem_map] using hg
      · simpa only [Finset.forall_mem_map, Finset.mem_map', not_true_eq_false] using hpos
    · intro G hGs hne g hg hpos
      apply hG (G.map e) ((frozen_map_supporting X e S G).mpr hGs)
        (fun he => hne (Finset.map_injective e he)) g
      · simpa only [Finset.forall_mem_map] using hg
      · simpa using hpos
  · rintro ⟨hF, hp, hG⟩
    refine ⟨(frozen_map_supporting X e S F).mpr hF, ?_, ?_⟩
    · intro g hg hpos
      exact hp g (by simpa using hg) (by simpa using hpos)
    · intro G hGs hne g hg hpos
      have hrange : G ⊆ Finset.univ.map e := hGs.1.trans (Finset.map_subset_map.mpr (Finset.subset_univ _))
      have he := frozen_map_pull e hrange
      have hGp : SupportingIn (fun i => X (e i)) S (frozenPull e G) :=
        (frozen_map_supporting X e S _).mp (he.symm ▸ hGs)
      apply hG (frozenPull e G) hGp (fun hh => hne (he.symm.trans (congrArg (Finset.map e) hh))) g
      · intro a ha; exact hg _ ((Finset.mem_filter.mp ha).2)
      · intro a ha haG
        exact hpos _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
          (fun hh => haG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))

lemma frozen_stacking_pull (X : Config n k) (e : Fin m ↪ Fin n)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K)
    (hS : S ⊆ Finset.univ.map e) :
    Stacking (fun i => X (e i)) (frozenPull e S) (K.image (frozenPull e)) := by
  induction h with
  | simplex hc =>
    rw [Finset.image_singleton]
    apply Stacking.simplex
    have he := congrArg Finset.card (frozen_map_pull e hS)
    simpa only [Finset.card_map, hc] using he
  | @stack S F K p h hp hb ih =>
    have hS' := (Finset.subset_insert p S).trans hS
    obtain ⟨q, _, heq⟩ := Finset.mem_map.mp (hS (Finset.mem_insert_self _ _))
    subst p
    rw [frozen_pull_insert, Finset.image_insert, frozen_pull_insert]
    apply Stacking.stack (ih hS')
    · simpa [frozenPull] using hp
    · apply (frozen_map_beyond X e (frozenPull e S) (frozenPull e F) q).mp
      rw [frozen_map_pull e hS', frozen_map_pull e (hb.1.1.trans hS')]
      exact hb

/-- Layer three's separator statement transported to an arbitrary finite label set. -/
lemma frozen_stacking_separators (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K) (τ : Finset (Fin n)) :
    SeparatingIn X V τ ↔ τ.card = k ∧ ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  classical
  let e : Fin V.card ↪ Fin n := (V.orderEmbOfFin rfl).toEmbedding
  have he : Finset.univ.map e = V := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact V.orderEmbOfFin_mem rfl i
    · intro ha
      obtain ⟨i, hi⟩ : a ∈ Set.range (V.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hv : frozenPull e V = Finset.univ := by simpa only [he] using frozen_pull_map e Finset.univ
  have hpK := frozen_stacking_pull X e hK (by rw [he])
  rw [hv] at hpK
  have htiles : ∀ t ∈ K, (frozenPull e t).map e = t := by
    intro t ht
    exact frozen_map_pull e (by rw [he]; exact stacking_tile_subset X hK t ht)
  by_cases hτ : τ ⊆ V
  · have heτ : (frozenPull e τ).map e = τ := frozen_map_pull e (by rw [he]; exact hτ)
    have hc : (frozenPull e τ).card = τ.card := by
      have := congrArg Finset.card heτ
      simpa using this
    have hs := stacking_separators (fun i => X (e i)) hk (frozen_map_gp X hgp e) hpK (frozenPull e τ)
    have ht : SeparatingIn X V τ ↔ SeparatingIn (fun i => X (e i)) Finset.univ (frozenPull e τ) := by
      simpa only [he, heτ] using frozen_map_separating X e Finset.univ (frozenPull e τ)
    rw [ht, hs, hc]
    constructor
    · rintro ⟨hc, a, ha, b, hb, hn, hτa, hτb⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      refine ⟨hc, a', ha', b', hb', fun he => hn (congrArg (frozenPull e) he), ?_, ?_⟩
      · simpa only [heτ, htiles a' ha'] using (Finset.map_subset_map (f := e)).mpr hτa
      · simpa only [heτ, htiles b' hb'] using (Finset.map_subset_map (f := e)).mpr hτb
    · rintro ⟨hc, a, ha, b, hb, hn, hτa, hτb⟩
      refine ⟨hc, frozenPull e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        frozenPull e b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_, ?_, ?_⟩
      · intro hh
        apply hn
        have := congrArg (Finset.map e) hh
        simpa only [htiles a ha, htiles b hb] using this
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτa (Finset.mem_filter.mp hi).2⟩
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτb (Finset.mem_filter.mp hi).2⟩
  · constructor
    · exact fun hs => (hτ hs.1).elim
    · rintro ⟨_, a, ha, _, _, _, hτa, _⟩
      exact (hτ (hτa.trans (stacking_tile_subset X hK a ha))).elim

lemma frozen_map_witness (X : Config n k) (e : Fin m ↪ Fin n)
    (C τ : Finset (Fin m)) (inh : Finset (Finset (Fin m))) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    SplitWitness X (C.map e) (inh.image (Finset.map e)) (τ.map e) g ↔
      SplitWitness (fun i => X (e i)) C inh τ g := by
  simp only [SplitWitness, Finset.map_subset_map, Finset.card_map, Finset.forall_mem_map,
    Finset.forall_mem_image, frozen_map_hull]
  simp only [Finset.mem_map, exists_exists_and_eq_and]

lemma frozen_map_child (X : Config n k) (e : Fin m ↪ Fin n)
    (C τ : Finset (Fin m)) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    childPts X (C.map e) (τ.map e) g = (childPts (fun i => X (e i)) C τ g).map e := by
  simp only [childPts, Finset.filter_map, Finset.map_union, Function.comp_def]

lemma frozen_map_inh (X : Config n k) (e : Fin m ↪ Fin n)
    (C τ : Finset (Fin m)) (inh : Finset (Finset (Fin m))) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    childInh X (C.map e) (inh.image (Finset.map e)) (τ.map e) g =
      (childInh (fun i => X (e i)) C inh τ g).image (Finset.map e) := by
  simp only [childInh, frozen_map_child, Finset.filter_image, Finset.map_subset_map, Finset.image_insert]

lemma frozen_map_separatorTiling (X : Config n k) (e : Fin m ↪ Fin n)
    {C : Finset (Fin m)} {inh T Sp : Finset (Finset (Fin m))}
    (ht : SeparatorTiling (fun i => X (e i)) C inh T Sp) :
    SeparatorTiling X (C.map e) (inh.image (Finset.map e)) (T.image (Finset.map e)) (Sp.image (Finset.map e)) := by
  induction ht with
  | @leaf C inh hs =>
    simp only [Finset.image_singleton, Finset.image_empty]
    apply SeparatorTiling.leaf
    intro σ hσ
    have he := frozen_map_pull e (hσ.1.trans (Finset.map_subset_map.mpr (Finset.subset_univ _)))
    apply hs (frozenPull e σ)
    exact (frozen_map_separating X e C _).mp (he.symm ▸ hσ)
  | @split C τ inh T₁ T₂ Sp₁ Sp₂ g hs hw h₁ h₂ ih₁ ih₂ =>
    rw [Finset.image_union, Finset.image_insert, Finset.image_union]
    apply SeparatorTiling.split ((frozen_map_separating X e C τ).mpr hs)
      ((frozen_map_witness X e C τ inh g).mpr hw)
    · simpa only [frozen_map_child, frozen_map_inh] using ih₁
    · simpa only [frozen_map_child, frozen_map_inh] using ih₂

lemma frozen_stacking_certificate (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K) :
    ∃ Sp, SeparatorTiling X V ∅ K Sp := by
  classical
  let e : Fin V.card ↪ Fin n := (V.orderEmbOfFin rfl).toEmbedding
  have he : Finset.univ.map e = V := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact V.orderEmbOfFin_mem rfl i
    · intro ha
      obtain ⟨i, hi⟩ : a ∈ Set.range (V.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hv : frozenPull e V = Finset.univ := by simpa only [he] using frozen_pull_map e Finset.univ
  have hpK := frozen_stacking_pull X e hK (by rw [he])
  rw [hv] at hpK
  have hgp' := frozen_map_gp X hgp e
  obtain ⟨Sp, ht, hf⟩ := stacking_fill (fun i => X (e i)) hgp' hpK
  have hcert := frozen_map_separatorTiling X e (fill_separatorTiling _ hk hgp' Reached.root ht hf)
  have hKmap : (K.image (frozenPull e)).image (Finset.map e) = K := by
    rw [Finset.image_image]
    have hh : K.image (fun t => (frozenPull e t).map e) = K.image id := by
      apply Finset.image_congr
      intro t ht
      exact frozen_map_pull e (by rw [he]; exact stacking_tile_subset X hK t ht)
    simpa only [Finset.image_id, Function.comp_def] using hh
  refine ⟨Sp.image (Finset.map e), ?_⟩
  simpa only [he, Finset.image_empty, hKmap] using hcert

end Laminar
