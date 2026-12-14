/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

namespace Laminar.Layer5Controls

def balancedCount {n : ℕ} (K : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter fun c =>
    ∀ T ∈ K, (T.filter fun a => c a = true).card = 2).card

def thinCount {n : ℕ} (cap : ℕ) (K : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter fun c =>
    (∀ T ∈ K, (T.filter fun a => c a = true).card = 2) ∧
    ∀ a b : Fin n, a ≠ b → c a = c b → (K.filter fun T => a ∈ T ∧ b ∈ T).card ≤ cap).card

def boundaryCount {n : ℕ} (K : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun F =>
    F.card = 3 ∧ (K.filter fun T => F ⊆ T).card = 1).card

def spineCount {n : ℕ} (K : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun e => e.card = 2 ∧ ∀ T ∈ K, e ⊆ T).card

def C1 : Finset (Finset (Fin 6)) := {{0,1,2,3}, {0,1,4,5}}
def C2 : Finset (Finset (Fin 6)) := {{0,1,2,3}, {0,1,2,4}, {0,1,2,5}}
def C3 : Finset (Finset (Fin 5)) := {{0,1,2,3}, {0,1,2,4}}
def C4 : Finset (Finset (Fin 6)) := {{0,1,2,3}, {0,1,2,4}, {0,1,4,5}}
def C6 : Finset (Finset (Fin 7)) := {{0,1,2,3}, {1,2,3,4}, {0,2,3,5}, {0,1,3,6}}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem control1_balanced_count : balancedCount C1 = 10 ∧ balancedCount C1 ≠ 6 := by decide

theorem control2_shared_face_count : boundaryCount C2 = 9 ∧ boundaryCount C2 ≠ 2 * 6 - 4 := by decide

theorem control3_not_balanced : ¬ Balanced C3 (fun x => decide (x = 0 ∨ x = 3)) := by
  change ¬ ∀ T ∈ C3, (T.filter fun x => decide (x = 0 ∨ x = 3) = true).card = 2
  decide

theorem control4_nonedge_count :
    (¬ ∃ T ∈ C4, (2 : Fin 6) ∈ T ∧ 5 ∈ T) ∧
    ((Finset.univ : Finset (Fin 6 → Bool)).filter fun c =>
      (∀ T ∈ C4, (T.filter fun a => c a = true).card = 2) ∧ c 2 = c 5).card = 6 := by decide

theorem control5_constant_count :
    ((Finset.univ : Finset (Finset (Fin 5))).filter fun e =>
      e.card = 2 ∧ ∃ T ∈ C3, e ⊆ T).card = 9 ∧
    ((Finset.univ : Finset (Fin 5)).filter fun _ => false = true).card = 0 ∧
    ¬ Balanced C3 (fun _ => false) := by
  change _ ∧ _ ∧ ¬ ∀ T ∈ C3, (T.filter fun _ => false = true).card = 2
  decide

theorem control6_cap_three : thinCount 3 C6 = 6 ∧ thinCount 2 C6 = 0 ∧
    (C6.filter fun T => T ≠ {0,1,2,3} ∧ (({0,1,2,3} : Finset (Fin 7)) ∩ T).card = 3).card = 3 := by decide

theorem control7_five_labels : spineCount C3 = 3 ∧ thinCount 2 C3 = 6 ∧ thinCount 2 C3 ≠ 4 := by decide

theorem control8_small_formula : 2 ^ (6 - 7) + 2 ^ ((6 - 5) / 2 - 1) = (2 : ℕ) := by decide

def C9compositions : Finset (List ℕ) := {[3], [1,2], [2,1], [1,1,1]}
def C9orbits : Finset (Finset (List ℕ)) := C9compositions.image fun l => {l, l.reverse}

theorem control9_finite_count : C9compositions.card = 4 ∧ C9orbits.card = 3 := by decide

theorem control9_complete : compositions 3 = (C9compositions : Set (List ℕ)) := by
  ext l
  constructor
  · rintro ⟨hp, hs⟩
    cases l with
    | nil => simp at hs
    | cons a l =>
      have ha : 0 < a := hp a (by simp)
      cases l with
      | nil =>
        have he : a = 3 := by simpa using hs
        subst a
        simp [C9compositions]
      | cons b l =>
        have hb : 0 < b := hp b (by simp)
        cases l with
        | nil =>
          have he : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by simp at hs; omega
          rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [C9compositions]
        | cons d l =>
          have hd : 0 < d := hp d (by simp)
          cases l with
          | nil =>
            have he : a = 1 ∧ b = 1 ∧ d = 1 := by simp at hs; omega
            rcases he with ⟨rfl,rfl,rfl⟩
            simp [C9compositions]
          | cons e l =>
            have he : 0 < e := hp e (by simp)
            simp only [List.sum_cons] at hs
            omega
  · intro hl
    simp only [C9compositions, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [compositions]

theorem control9_composition_ncard : (compositions 3).ncard = 4 := by
  rw [control9_complete, Set.ncard_coe_finset]
  decide

theorem control9_reversal_ncard :
    {O : Set (List ℕ) | ∃ l ∈ compositions 3, O = {l, l.reverse}}.ncard = 3 := by
  classical
  have he : {O : Set (List ℕ) | ∃ l ∈ compositions 3, O = {l, l.reverse}} =
      ↑(C9orbits.image fun F : Finset (List ℕ) => (F : Set (List ℕ))) := by
    ext O
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hm : l ∈ C9compositions := by rw [control9_complete] at hl; exact hl
      exact Finset.mem_image.mpr ⟨{l, l.reverse}, Finset.mem_image.mpr ⟨l, hm, rfl⟩, by simp⟩
    · intro hO
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hF
      exact ⟨l, by rw [control9_complete]; exact hl, by simp⟩
  rw [he, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective]
  decide

lemma balanced_ncard_eq_count {n : ℕ} (K : Finset (Finset (Fin n))) :
    {c : Fin n → Bool | Balanced K c}.ncard = balancedCount K := by
  classical
  have he : {c : Fin n → Bool | Balanced K c} =
      ↑((Finset.univ : Finset (Fin n → Bool)).filter fun c =>
        ∀ T ∈ K, (T.filter fun a => c a = true).card = 2) := by
    ext c
    simp [Balanced]
  rw [he, Set.ncard_coe_finset]
  rfl

lemma boundary_unique_iff {n : ℕ} (K : Finset (Finset (Fin n))) (F : Finset (Fin n)) :
    (∃! T, T ∈ K ∧ F ⊆ T) ↔ (K.filter fun T => F ⊆ T).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨T, hT, hu⟩
    refine ⟨T, ?_⟩
    ext U
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hU => hu U hU, by rintro rfl; exact hT⟩
  · rintro ⟨T, he⟩
    refine ⟨T, ?_, ?_⟩
    · exact Finset.mem_filter.mp (he.symm ▸ Finset.mem_singleton_self T)
    · intro U hU
      exact Finset.mem_singleton.mp (he ▸ Finset.mem_filter.mpr hU)

theorem control1_frozen_predicate : {c : Fin 6 → Bool | Balanced C1 c}.ncard = 10 := by
  rw [balanced_ncard_eq_count]
  exact control1_balanced_count.1

theorem control2_frozen_predicate :
    {F : Finset (Fin 6) | F.card = 3 ∧ ∃! T, T ∈ C2 ∧ F ⊆ T}.ncard = 9 := by
  classical
  have he : {F : Finset (Fin 6) | F.card = 3 ∧ ∃! T, T ∈ C2 ∧ F ⊆ T} =
      ↑((Finset.univ : Finset (Finset (Fin 6))).filter fun F =>
        F.card = 3 ∧ (C2.filter fun T => F ⊆ T).card = 1) := by
    ext F
    simp [boundary_unique_iff]
  rw [he, Set.ncard_coe_finset]
  exact control2_shared_face_count.1

theorem control7_frozen_predicate : {c : Fin 5 → Bool | Balanced C3 c ∧ Thin C3 c}.ncard = 6 := by
  classical
  have he : {c : Fin 5 → Bool | Balanced C3 c ∧ Thin C3 c} =
      ↑((Finset.univ : Finset (Fin 5 → Bool)).filter fun c =>
        (∀ T ∈ C3, (T.filter fun a => c a = true).card = 2) ∧
        ∀ a b : Fin 5, a ≠ b → c a = c b → (C3.filter fun T => a ∈ T ∧ b ∈ T).card ≤ 2) := by
    ext c
    simp [Balanced, Thin]
  rw [he, Set.ncard_coe_finset]
  exact control7_five_labels.2.1

end Laminar.Layer5Controls
