/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistColour

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma coexist_thin_subset {K L : Finset (Finset (Fin n))} {c : Fin n → Bool}
    (h : Thin L c) (hKL : K ⊆ L) : Thin K c := by
  intro a b hab hc
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hKL)).trans (h a b hab hc)

/-- A monochromatic edge consumed by a stacking step is in exactly one earlier
tile if the resulting fill is thin. -/
lemma coexist_edge_once_before {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hu : ∃ T ∈ K, F ⊆ T)
    {c : Fin n → Bool} (hthin : Thin (insert (insert p F) K) c)
    {a b : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hc : c a = c b) :
    (K.filter fun T => a ∈ T ∧ b ∈ T).card = 1 := by
  classical
  have hnew : insert p F ∉ K := fun hT => hp (h.tile_subset _ hT (by simp))
  have hcount : ((insert (insert p F) K).filter fun T => a ∈ T ∧ b ∈ T).card =
      (K.filter fun T => a ∈ T ∧ b ∈ T).card + 1 := by
    simp [Finset.filter_insert, ha, hb, hnew]
  have hle := hthin a b hab hc
  rw [hcount] at hle
  obtain ⟨T, hT, hFT⟩ := hu
  have hpos : 0 < (K.filter fun T => a ∈ T ∧ b ∈ T).card :=
    Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hFT ha, hFT hb⟩⟩
  omega

/-- Every newly created edge belongs to exactly the new tile. -/
lemma coexist_new_edge_once {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p a : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (ha : a ∈ F) :
    ((insert (insert p F) K).filter fun T => p ∈ T ∧ a ∈ T).card = 1 := by
  classical
  have he : (K.filter fun T => p ∈ T ∧ a ∈ T) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro T hT hpa
    exact hp (h.tile_subset T hT hpa.1)
  simp [Finset.filter_insert, he, ha]

lemma coexist_pair_exists {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    (s t : Bool) : ∃ a ∈ T, c₁ a = s ∧ c₂ a = t := by
  classical
  have hp := coexist_pair_fiber_card hT h₁ h₂ h₃ s t
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (T.filter fun i => c₁ i = s ∧ c₂ i = t).card by omega)
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

/-- Label a stacking face by its three sign quadrants relative to the new label. -/
lemma coexist_face_labels {F : Finset (Fin n)} {p : Fin n}
    (hF : F.card = 3) (hp : p ∉ F) {c₁ c₂ : Fin n → Bool}
    (h₁ : ((insert p F).filter fun i => c₁ i = true).card = 2)
    (h₂ : ((insert p F).filter fun i => c₂ i = true).card = 2)
    (h₃ : ((insert p F).filter fun i => (c₁ i ^^ c₂ i) = true).card = 2) :
    ∃ a b c : Fin n, F = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      c₁ a = !c₁ p ∧ c₂ a = !c₂ p ∧
      c₁ b = !c₁ p ∧ c₂ b = c₂ p ∧ c₁ c = c₁ p ∧ c₂ c = !c₂ p := by
  classical
  have hT : (insert p F).card = 4 := by simp [hp, hF]
  obtain ⟨a, ha, ha₁, ha₂⟩ := coexist_pair_exists hT h₁ h₂ h₃ (!c₁ p) (!c₂ p)
  obtain ⟨b, hb, hb₁, hb₂⟩ := coexist_pair_exists hT h₁ h₂ h₃ (!c₁ p) (c₂ p)
  obtain ⟨c, hc, hc₁, hc₂⟩ := coexist_pair_exists hT h₁ h₂ h₃ (c₁ p) (!c₂ p)
  have hap : a ≠ p := by
    intro he
    have hx := ha₁
    rw [he] at hx
    cases hv : c₁ p <;> simp [hv] at hx
  have hbp : b ≠ p := by
    intro he
    have hx := hb₁
    rw [he] at hx
    cases hv : c₁ p <;> simp [hv] at hx
  have hcp : c ≠ p := by
    intro he
    have hx := hc₂
    rw [he] at hx
    cases hv : c₂ p <;> simp [hv] at hx
  have hab : a ≠ b := by intro he; subst b; cases c₂ p <;> simp_all
  have hac : a ≠ c := by intro he; subst c; cases c₁ p <;> simp_all
  have hbc : b ≠ c := by intro he; subst c; cases c₁ p <;> simp_all
  have haF := (Finset.mem_insert.mp ha).resolve_left hap
  have hbF := (Finset.mem_insert.mp hb).resolve_left hbp
  have hcF := (Finset.mem_insert.mp hc).resolve_left hcp
  have he : ({a, b, c} : Finset (Fin n)) = F :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, haF, hbF, hcF])
      (by simp [hF, hab, hac, hbc])
  exact ⟨a, b, c, he.symm, hab, hac, hbc, ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩

/-- A singleton edge of the enlarged fill with two old endpoints is an old
singleton edge, and cannot lie in the attaching face. -/
lemma coexist_singleton_old_edge {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p u v : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hu : ∃ T ∈ K, F ⊆ T)
    (hup : u ≠ p) (hvp : v ≠ p)
    (hcount : ((insert (insert p F) K).filter fun T => u ∈ T ∧ v ∈ T).card = 1) :
    u ∈ S ∧ v ∈ S ∧ (K.filter fun T => u ∈ T ∧ v ∈ T).card = 1 ∧ ¬(u ∈ F ∧ v ∈ F) := by
  classical
  have hnew : insert p F ∉ K := fun hT => hp (h.tile_subset _ hT (by simp))
  have hn : ¬(u ∈ F ∧ v ∈ F) := by
    rintro ⟨huF, hvF⟩
    have he : ((insert (insert p F) K).filter fun T => u ∈ T ∧ v ∈ T).card =
        (K.filter fun T => u ∈ T ∧ v ∈ T).card + 1 := by
      simp [Finset.filter_insert, huF, hvF, hnew]
    obtain ⟨T, hT, hFT⟩ := hu
    have hpos := Finset.card_pos.mpr
      (show (K.filter fun T => u ∈ T ∧ v ∈ T).Nonempty from
        ⟨T, Finset.mem_filter.mpr ⟨hT, hFT huF, hFT hvF⟩⟩)
    omega
  have hOld : (K.filter fun T => u ∈ T ∧ v ∈ T).card = 1 := by
    simpa [Finset.filter_insert, hup, hvp, hn] using hcount
  obtain ⟨T, hT⟩ := Finset.card_pos.mp
    (show 0 < (K.filter fun T => u ∈ T ∧ v ∈ T).card by omega)
  obtain ⟨hTK, huT, hvT⟩ := Finset.mem_filter.mp hT
  exact ⟨h.tile_subset T hTK huT, h.tile_subset T hTK hvT, hOld, hn⟩

lemma coexist_singleton_new_endpoint {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p v : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hvp : v ≠ p)
    (hcount : ((insert (insert p F) K).filter fun T => p ∈ T ∧ v ∈ T).card = 1) : v ∈ F := by
  classical
  obtain ⟨T, hT⟩ := Finset.card_pos.mp
    (show 0 < ((insert (insert p F) K).filter fun T => p ∈ T ∧ v ∈ T).card by omega)
  obtain ⟨hTK, hpT, hvT⟩ := Finset.mem_filter.mp hT
  rcases Finset.mem_insert.mp hTK with rfl | hTK
  · exact (Finset.mem_insert.mp hvT).resolve_left hvp
  · exact (hp (h.tile_subset T hTK hpT)).elim

end Laminar
