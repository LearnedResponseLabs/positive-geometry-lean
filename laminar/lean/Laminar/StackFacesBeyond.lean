/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesFacets
import Laminar.StackGeometry

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_new_facet (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p a : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) (ha : a ∈ F) :
    SupportingIn X (insert p S) (insert p (F.erase a)) := by
  classical
  obtain ⟨g, hgz, hgpS⟩ := hb.1.2.2
  have hgpneg := hb.2.1 g hgz hgpS
  obtain ⟨f, hfa, hfz⟩ := stackFaces_coord X hgp (show F.card ≤ k + 1 by rw [hb.1.2.1]; omega) ha
  obtain ⟨r, hrS, hrp⟩ := beyond_neighbor_form X hgp hc hb ha g f hgz hgpS hfa hfz
  let t := f (X p) / g (X p)
  have htr : t < r := by
    apply (div_lt_iff_of_neg hgpneg).mpr
    change 0 < f (X p) - r * g (X p) at hrp
    linarith
  let u := f - t • g
  have hup : u (X p) = 0 := by
    change f (X p) - (f (X p) / g (X p)) * g (X p) = 0
    rw [div_mul_cancel₀ _ hgpneg.ne, sub_self]
  have hpf : p ∉ F := fun h => hp (hb.1.1 h)
  refine ⟨Finset.insert_subset_insert p ((Finset.erase_subset _ _).trans hb.1.1), ?_, u, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hpf (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem ha, hb.1.2.1]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    rw [hb.1.2.1] at this
    omega
  · intro b hbb
    rcases Finset.mem_insert.mp hbb with rfl | hbb
    · exact hup
    · change f (X b) - t * g (X b) = 0
      rw [hfz b (Finset.mem_erase.mp hbb).2 (Finset.mem_erase.mp hbb).1,
        hgz b (Finset.mem_erase.mp hbb).2]; ring
  · intro b hbb hbn
    have hbp : b ≠ p := fun he => hbn (he ▸ Finset.mem_insert_self _ _)
    have hbS := (Finset.mem_insert.mp hbb).resolve_left hbp
    by_cases hbF : b ∈ F
    · have hba : b = a := by
        by_contra h
        exact hbn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hbF⟩))
      subst b
      change 0 < f (X a) - t * g (X a)
      rw [hfa, hgz a ha]; norm_num
    · have hgn := hgpS b hbS hbF
      have hfn := hrS b hbS
      change 0 ≤ f (X b) - r * g (X b) at hfn
      change 0 < f (X b) - t * g (X b)
      nlinarith [mul_pos (sub_pos.mpr htr) hgn]

/-- The beneath-beyond facet replacement, including the small dimensional cases. -/
lemma stackFaces_supporting_insert (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) (H : Finset (Fin n)) :
    SupportingIn X (insert p S) H ↔
      (p ∉ H ∧ SupportingIn X S H ∧ H ≠ F) ∨
      (p ∈ H ∧ H ⊆ insert p F ∧ H.card = k) := by
  classical
  constructor
  · intro hH
    obtain ⟨hHS, hHc, g, hgz, hgpS⟩ := hH
    by_cases hpH : p ∈ H
    · right
      have hnon : ∀ a ∈ S, 0 ≤ g (X a) := by
        intro a ha
        by_cases haH : a ∈ H
        · exact (hgz a haH).ge
        · exact (hgpS a (Finset.mem_insert_of_mem ha) haH).le
      have hnz : g ≠ 0 := by
        obtain ⟨q, hqS, hqH⟩ : ∃ q ∈ S, q ∉ H := by
          by_contra! h
          have := Finset.card_le_card h
          omega
        intro he
        have := hgpS q (Finset.mem_insert_of_mem hqS) hqH
        simpa [he] using this
      obtain ⟨G, f, hGS, hGc, hfz, hfp, hHG, hfg⟩ :=
        stackFaces_supporting_form X hgp S hc g hnz hnon (X p)
      have hGF : G = F := by
        by_contra hne
        have := hb.2.2 G ⟨hGS, hGc, f, hfz, hfp⟩ hne f hfz hfp
        rw [hgz p hpH] at hfg
        linarith
      refine ⟨hpH, ?_, hHc⟩
      intro a ha
      by_cases hap : a = p
      · simp [hap]
      · have haS := (Finset.mem_insert.mp (hHS ha)).resolve_left hap
        exact Finset.mem_insert_of_mem (hGF ▸ hHG a haS (hgz a ha))
    · left
      have hHS' : H ⊆ S := by
        intro a ha
        exact (Finset.mem_insert.mp (hHS ha)).resolve_left (fun he => hpH (he ▸ ha))
      refine ⟨hpH, ⟨hHS', hHc, g, hgz, fun a ha hn => hgpS a (Finset.mem_insert_of_mem ha) hn⟩, ?_⟩
      intro he
      subst H
      have hn := hb.2.1 g hgz (fun a ha hn => hgpS a (Finset.mem_insert_of_mem ha) hn)
      have hp' := hgpS p (Finset.mem_insert_self _ _) hpH
      linarith
  · rintro (⟨hpH, hH, hHF⟩ | ⟨hpH, hHT, hHc⟩)
    · obtain ⟨hHS, hHc, g, hgz, hgpS⟩ := hH
      have hgp := hb.2.2 H ⟨hHS, hHc, g, hgz, hgpS⟩ hHF g hgz hgpS
      refine ⟨hHS.trans (Finset.subset_insert _ _), hHc, g, hgz, ?_⟩
      intro a ha hn
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hgp
      · exact hgpS a ha hn
    · have hpF : p ∉ F := fun h => hp (hb.1.1 h)
      obtain ⟨a, haF, haH⟩ : ∃ a ∈ F, a ∉ H := by
        by_contra! h
        have hh := Finset.card_le_card (Finset.insert_subset hpH h)
        rw [Finset.card_insert_of_notMem hpF, hb.1.2.1, hHc] at hh
        omega
      have haT : a ∈ insert p F := Finset.mem_insert_of_mem haF
      have he : H = insert p (F.erase a) := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hbH
          rcases Finset.mem_insert.mp (hHT hbH) with rfl | hbF
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => haH (he ▸ hbH), hbF⟩)
        · have hkpos : 0 < k := by rw [← hb.1.2.1]; exact Finset.card_pos.mpr ⟨a, haF⟩
          rw [Finset.card_insert_of_notMem (fun h => hpF (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem haF, hb.1.2.1, hHc]
          omega
      rw [he]
      exact stackFaces_new_facet X hgp hc hp hb haF

end Laminar
