/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistQuadStep
import Laminar.CoexistRestriction

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_beyond_of_stack {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K)) : BeyondOnly X S F p := by
  obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
  exact (coexist_remove_data h hp hF ⟨U, hU, hFU⟩ X hX
    (stacking_vertices X (by omega) hX hs)
    (fun a _ b _ => stackFaces_stacking_pairs X (by omega) hX hs a b)).1

lemma coexist_boundary_form {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (X : Config n 3) (hX : GeneralPosition X) (hs : Stacking X S K)
    {G : Finset (Fin n)} (hG : G ∈ colourBoundary K) :
    ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ G, g (X a) = 0) ∧ ∀ a ∈ S, a ∉ G → 0 < g (X a) :=
  ((stacking_facets X hX hs G).mpr (mem_colourBoundary.mp hG)).2.2

lemma coexist_erase_eq_of_card {Q G : Finset (Fin n)} {d : Fin n}
    (hQ : Q.card = 4) (hG : G.card = 3) (hsub : G ⊆ Q) (hd : d ∈ Q) (hdG : d ∉ G) :
    Q.erase d = G := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro a ha
    exact Finset.mem_erase.mpr ⟨fun he => hdG (he ▸ ha), hsub ha⟩
  · rw [Finset.card_erase_of_mem hd, hQ, hG]

/-- At an actual realization, every nonzero face-vertex substitution in a new
constrained quadruple has the same orientation sign as the original quadruple. -/
lemma coexist_reference_replace_sign {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K))
    {q : Fin 4 → Fin n} (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (j : Fin 4) (hj : q j = p) (r : Fin n) (hrF : r ∈ F)
    (hr : Function.Injective (Function.update q j r)) :
    SignType.sign (orient X (Function.update q j r)) = SignType.sign (orient X q) := by
  obtain ⟨U, ⟨hU, hFU⟩, huniq⟩ := hu
  have hu' : ∃! T, T ∈ K ∧ F ⊆ T := ⟨U, ⟨hU, hFU⟩, huniq⟩
  have hFS := hFU.trans (h.tile_subset U hU)
  have hpF : p ∉ F := fun hh => hp (hFS hh)
  have hrp : r ≠ p := fun he => hpF (he ▸ hrF)
  have hrnot := coexist_update_injective_not_mem q j r hr
  rw [hj] at hrnot
  have hrQ : r ∉ coexistQuadLabels q := fun hh => hrnot (Finset.mem_erase.mpr ⟨hrp, hh⟩)
  have hpq : p ∈ coexistQuadLabels q := mem_coexistQuadLabels.mpr ⟨j, hj⟩
  have hQc := coexistQuadLabels_card hq.1
  rcases coexist_required_cases h hp hF hu' hq hpq with ht | hcase | hcase
  · exact (hrQ (ht ▸ Finset.mem_insert_of_mem hrF)).elim
  · obtain ⟨G, hG, hGF, hqG⟩ := hcase
    have hGnew : G ∈ colourBoundary (insert (insert p F) K) := by
      rw [colourBoundary_stack h hp hF hu']
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hGF, hG⟩)
    obtain ⟨g, hg0, hgp⟩ := coexist_boundary_form X hX hs hGnew
    have hpG : p ∉ G := by
      obtain ⟨_, V, ⟨hV, hGV⟩, _⟩ := mem_colourBoundary.mp hG
      exact fun hh => hp (h.tile_subset V hV (hGV hh))
    have hrG : r ∉ G := fun hh => hrQ (hqG ▸ Finset.mem_insert_of_mem hh)
    rw [← coexist_row_label]
    apply coexist_row_same_sign X hX q hq.1 j g
    · intro i hi
      apply hg0
      have hqi : q i ∈ coexistQuadLabels q := mem_coexistQuadLabels.mpr ⟨i, rfl⟩
      rw [hqG] at hqi
      exact (Finset.mem_insert.mp hqi).resolve_left (fun he => hi (hq.1 (he.trans hj.symm)))
    · rw [hj]; exact hgp p (Finset.mem_insert_self _ _) hpG
    · exact hgp r (Finset.mem_insert_of_mem (hFS hrF)) hrG
  · obtain ⟨G, hG, hpG, hGF, hGq⟩ := hcase
    have hGc := (mem_colourBoundary.mp hG).1
    obtain ⟨d, hdQ, hdG⟩ : ∃ d ∈ coexistQuadLabels q, d ∉ G := by
      by_contra hh
      have hsub : coexistQuadLabels q ⊆ G := by intro a ha; by_contra hn; exact hh ⟨a, ha, hn⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨l, hl⟩ := mem_coexistQuadLabels.mp hdQ
    have hjl : j ≠ l := fun he => hdG (hl ▸ (he ▸ hj) ▸ hpG)
    have hdS : d ∈ S := (Finset.mem_insert.mp (hq.2.1 hdQ)).resolve_left (fun he => hdG (he ▸ hpG))
    have hQG := coexist_erase_eq_of_card hQc hGc hGq hdQ hdG
    have hrG : r ∉ G := fun hh => hrQ (hGq hh)
    have hsub : G.erase p ⊆ F := by
      intro a ha
      exact (Finset.mem_insert.mp (hGF (Finset.mem_of_mem_erase ha))).resolve_left (Finset.mem_erase.mp ha).1
    have hFeq : insert r (G.erase p) = F := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hrF hsub)
      rw [Finset.card_insert_of_notMem (fun hh => hrG (Finset.mem_of_mem_erase hh)),
        Finset.card_erase_of_mem hpG, hGc, hF]
    have hdF : d ∉ F := by
      rw [← hFeq]
      intro hh
      rcases Finset.mem_insert.mp hh with he | he
      · exact hrQ (he ▸ hdQ)
      · exact hdG (Finset.mem_of_mem_erase he)
    let q' := Function.update q l r
    have hq' : Function.Injective q' := coexist_update_injective q hq.1 l r
      (fun hh => hrQ (Finset.mem_of_mem_erase hh))
    have hj' : q' j = p := by simp [q', Function.update_of_ne hjl, hj]
    have hl' : q' l = r := by simp [q']
    have hlabels : coexistQuadLabels q' = insert p F := by
      rw [coexist_labels_update q hq.1 l r, hl, hQG, ← hFeq]
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (he | ha)
        · exact Or.inr (Or.inl he)
        · by_cases he : a = p
          · exact Or.inl he
          · exact Or.inr (Or.inr ⟨he, ha⟩)
      · rintro (rfl | he | ⟨_, ha⟩)
        · exact Or.inr hpG
        · exact Or.inl he
        · exact Or.inr ha
    obtain ⟨g, hg0, hgp⟩ := coexist_boundary_form X hX hs hG
    have hfirst : SignType.sign (orient X q) = SignType.sign (orient X q') := by
      have hh := coexist_row_same_sign X hX q' hq' l g (fun i hi => ?_)
        (by rw [hl']; exact hgp r (Finset.mem_insert_of_mem (hFS hrF)) hrG)
        (X d) (hgp d (Finset.mem_insert_of_mem hdS) hdG)
      · rw [coexist_row_label] at hh
        have he : Function.update q' l d = q := by
          funext i
          by_cases hi : i = l <;> simp [q', hi, hl]
        rwa [he] at hh
      · apply hg0
        have hqi : q i ∈ (coexistQuadLabels q).erase d :=
          Finset.mem_erase.mpr ⟨fun he => hi (hq.1 (he.trans hl.symm)), mem_coexistQuadLabels.mpr ⟨i, rfl⟩⟩
        simpa [q', Function.update_of_ne hi, hQG] using hqi
    have hb := coexist_beyond_of_stack h hp hF hu' X hX hs
    obtain ⟨f, hf0, hfp⟩ := hb.1.2.2
    have hfap : f (X p) < 0 := hb.2.1 f hf0 hfp
    have hsecond := coexist_row_opposite_sign X hX q' hq' j f (fun i hi => ?_)
      (by rw [hj']; exact hfap) (X d) (hfp d hdS hdF)
    · rw [coexist_row_label] at hsecond
      have he : Function.update q' j d = (Function.update q j r) ∘ Equiv.swap j l := by
        funext i
        by_cases hi : i = j
        · subst i; simp [q', hjl, hjl.symm, hl]
        · by_cases hil : i = l
          · subst i; simp [q', hjl, hjl.symm, hl]
          · simp [q', hi, hil, Equiv.swap_apply_of_ne_of_ne hi hil, Function.comp_def]
      rw [he, coexist_orient_swap X _ j l hjl, Left.sign_neg] at hsecond
      exact (neg_inj.mp hsecond).trans hfirst.symm
    · apply hf0
      have hm : q' i ∈ coexistQuadLabels q' := mem_coexistQuadLabels.mpr ⟨i, rfl⟩
      rw [hlabels] at hm
      exact (Finset.mem_insert.mp hm).resolve_left (fun he => hi (hq' (he.trans hj'.symm)))

end Laminar
