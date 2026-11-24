/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace CyclicPoint
variable {n k : ℕ}

theorem index_strictMono (I : Bases n k) : StrictMono (TP.index I) :=
  (I.1.orderEmbOfFin I.2).strictMono

theorem endpoint_minors (D : OrderedBlocks n k) (I : Bases n k) :
    plucker (endpointMatrix D) I = if Transversal D I then 1 else 0 := by
  classical
  by_cases h : Transversal D I
  · rw [if_pos h]
    have he : (endpointMatrix D).submatrix id (TP.index I) = 1 := by
      ext a b
      simp [endpointMatrix, Matrix.submatrix_apply, h b, Matrix.one_apply]
    change ((endpointMatrix D).submatrix id (TP.index I)).det = 1
    rw [he, Matrix.det_one]
  · rw [if_neg h]
    have hn : ¬ Function.Injective (fun a => D.block (TP.index I a)) := by
      intro hi
      have hm := (D.monotone.comp (index_strictMono I).monotone).strictMono_of_injective hi
      exact h (fun a => congrFun hm.eq_id a)
    obtain ⟨a,b,heq,hab⟩ := Function.not_injective_iff.mp hn
    apply Matrix.det_zero_of_column_eq hab
    intro r
    simp [endpointMatrix, Matrix.submatrix_apply, heq]

theorem endpoint_fullRank (D : OrderedBlocks n k) : FullRowRank (endpointMatrix D) := by
  intro u v huv
  funext a
  obtain ⟨j,hj⟩ := D.onto a
  have he := congrFun huv j
  simpa [endpointMatrix, hj] using he

abbrev Choices (D : OrderedBlocks n k) := (a : Fin k) → {j : Fin n // D.block j = a}

theorem choice_strictMono (D : OrderedBlocks n k) (t : Choices D) :
    StrictMono (fun a => (t a).val) := by
  intro a b hab
  by_contra h
  have he := D.monotone (le_of_not_gt h)
  rw [(t b).property, (t a).property] at he
  exact (not_le_of_gt hab) he

def chosenBasis (D : OrderedBlocks n k) (t : Choices D) : Bases n k :=
  ⟨Finset.univ.image (fun a => (t a).val), by
    rw [Finset.card_image_of_injective _ (choice_strictMono D t).injective]
    simp⟩

theorem index_chosen (D : OrderedBlocks n k) (t : Choices D) :
    TP.index (chosenBasis D t) = fun a => (t a).val := by
  exact (Finset.orderEmbOfFin_unique (chosenBasis D t).2
    (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) (choice_strictMono D t)).symm

theorem image_index (I : Bases n k) : Finset.univ.image (TP.index I) = I.1 := by
  ext j
  constructor
  · rintro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact (I.1.orderIsoOfFin I.2 a).property
  · intro hj
    obtain ⟨a,ha⟩ := (I.1.orderIsoOfFin I.2).surjective ⟨j,hj⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,congrArg Subtype.val ha⟩

theorem endpoint_support (D : OrderedBlocks n k) (I : Bases n k) :
    I.1 ∈ support (endpointMatrix D) ↔ Transversal D I := by
  have he : TP.maxMinor (endpointMatrix D) I.1 = plucker (endpointMatrix D) I := by
    simp [TP.maxMinor, I.2, plucker]
  simp only [support, Finset.mem_filter, bases, Finset.mem_powersetCard, Finset.subset_univ,
    I.2, and_self, true_and, he, endpoint_minors]
  split <;> simp_all

def supportBasis (D : OrderedBlocks n k) (J : {I // I ∈ support (endpointMatrix D)}) : Bases n k :=
  ⟨J.val, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp J.property).1).2⟩

def choicesEquivSupport (D : OrderedBlocks n k) :
    Choices D ≃ {I // I ∈ support (endpointMatrix D)} where
  toFun t := ⟨(chosenBasis D t).val, (endpoint_support D _).mpr (by
    intro a; rw [index_chosen]; exact (t a).property)⟩
  invFun J a := ⟨TP.index (supportBasis D J) a, (endpoint_support D _).mp J.property a⟩
  left_inv t := by
    funext a
    apply Subtype.ext
    change TP.index (chosenBasis D t) a = (t a).val
    rw [index_chosen]
  right_inv J := by
    apply Subtype.ext
    exact image_index (supportBasis D J)

theorem endpoint_count (D : OrderedBlocks n k) :
    (support (endpointMatrix D)).card = ∏ a, blockSize D a := by
  calc
    _ = Fintype.card {I // I ∈ support (endpointMatrix D)} := (Fintype.card_coe _).symm
    _ = Fintype.card (Choices D) := (Fintype.card_congr (choicesEquivSupport D)).symm
    _ = ∏ a, Fintype.card {j : Fin n // D.block j = a} := Fintype.card_pi
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a ha
      simp [blockSize, Fintype.card_subtype]

theorem endpoint_part (D : OrderedBlocks n k) :
    part (endpointMatrix D) = (∏ a, blockSize D a : ℕ) := by
  classical
  have hcard : 0 < (support (endpointMatrix D)).card := by
    rw [endpoint_count]
    apply Finset.prod_pos
    intro a ha
    obtain ⟨j,hj⟩ := D.onto a
    exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  rw [← endpoint_count]
  apply cleanRepresentative _ (endpoint_fullRank D) _ (Finset.card_pos.mp hcard)
    (Finset.filter_subset _ _) 1 (by norm_num)
  · intro I hI
    have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    have ht := (endpoint_support D ⟨I,hIc⟩).mp hI
    simpa [TP.maxMinor, hIc, plucker] using (endpoint_minors D ⟨I,hIc⟩).trans (if_pos ht)
  · intro I hI hn
    by_contra hz
    exact hn (Finset.mem_filter.mpr ⟨hI,hz⟩)
end CyclicPoint
