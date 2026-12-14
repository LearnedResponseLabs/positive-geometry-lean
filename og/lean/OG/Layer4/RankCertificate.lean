/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.TrajectoryForm
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma chord_image {N : ℕ} (p : Matching N) (U : Finset (Fin (2*N))) :
    U.image (fun x => min x (p.partner x)) =
      Finset.univ.filter (fun a => a < p.partner a ∧ (a ∈ U ∨ p.partner a ∈ U)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases le_total x (p.partner x) with he | he
    · rw [min_eq_left he]
      exact ⟨lt_of_le_of_ne he (p.noFixed x).symm, Or.inl hx⟩
    · rw [min_eq_right he, p.involutive]
      exact ⟨lt_of_le_of_ne he (p.noFixed x), Or.inr hx⟩
  · rintro ⟨ha, hu | hu⟩
    · exact ⟨a,hu,min_eq_left ha.le⟩
    · exact ⟨p.partner a, hu, by rw [p.involutive, min_eq_right ha.le]⟩

lemma rank_deficiency {N : ℕ} (p : Matching N) (W U : Finset (Fin (2*N)))
    (hc : ∀ x ∈ U, x ∈ W ∨ (p.partner x ∈ U ∧ p.partner x ∈ W))
    (a : Fin (2*N)) (ha : a ∈ W ∩ U) (hb : p.partner a ∈ W ∩ U) :
    cyclicRank p U < (W ∩ U).card := by
  classical
  let f := fun x => min x (p.partner x)
  have he : U.image f = (W ∩ U).image f := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rcases hc x hx with hw | ⟨hpU,hpW⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨hw,hx⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨p.partner x,Finset.mem_inter.mpr ⟨hpW,hpU⟩,
          by dsimp only [f]; rw [p.involutive x, min_comm]⟩
    · exact Finset.image_subset_image (Finset.inter_subset_right)
  have hle := Finset.card_image_le (s := W ∩ U) (f := f)
  have hne : ((W ∩ U).image f).card ≠ (W ∩ U).card := by
    intro heq
    have hi := Finset.card_image_iff.mp heq
    have hab : f a = f (p.partner a) := by dsimp only [f]; rw [p.involutive a, min_comm]
    exact p.noFixed a (hi hb ha hab.symm)
  unfold cyclicRank
  rw [← chord_image,he]
  omega

lemma not_basis_certificate {N : ℕ} (p : Matching N) (W : Finset (Fin (2*N)))
    (s : Fin (2*N)) (len : Fin (2*N+1))
    (hc : ∀ x ∈ cycInterval N s.val len.val,
      x ∈ W ∨ (p.partner x ∈ cycInterval N s.val len.val ∧ p.partner x ∈ W))
    (a : Fin (2*N)) (ha : a ∈ W ∩ cycInterval N s.val len.val)
    (hb : p.partner a ∈ W ∩ cycInterval N s.val len.val) : ¬ IsBasis p W := by
  intro h
  have hr := rank_deficiency p W _ hc a ha hb
  have hl := h.2 s len
  omega

lemma mem_linear_interval {N : ℕ} (a b : ℕ) (ha : a < 2*N) (hab : a ≤ b) (hb : b ≤ 2*N)
    (x : Fin (2*N)) : x ∈ cycInterval N a (b-a) ↔ a ≤ x.val ∧ x.val < b := by
  simp only [cycInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L1.step_formula ha x.isLt]
  split_ifs <;> omega

lemma mem_compl_interval {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < 2*N)
    (x : Fin (2*N)) : x ∈ cycInterval N b (2*N-(b-a)) ↔ ¬ (a ≤ x.val ∧ x.val < b) := by
  simp only [cycInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L1.step_formula hb x.isLt]
  split_ifs <;> omega

lemma splits_iff {N : ℕ} (W : Finset (Fin (2*N))) (g : Fin (2*N)) (hne : g ≠ succ g) :
    Splits W g ↔ (g ∈ W ↔ succ g ∉ W) := by
  have he : W ∩ {g, succ g} = (if g ∈ W then {g} else ∅) ∪ (if succ g ∈ W then {succ g} else ∅) := by
    ext x; by_cases hg : g ∈ W <;> by_cases hq : succ g ∈ W <;> simp [hg,hq] <;> grind
  unfold Splits
  rw [he]
  by_cases hg : g ∈ W <;> by_cases hq : succ g ∈ W <;> simp [hg,hq,hne]

end OG.L4
