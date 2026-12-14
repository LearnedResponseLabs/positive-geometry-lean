/- SPDX-License-Identifier: Apache-2.0 -/

import Laminar.FrozenCertificates

noncomputable section

namespace Laminar.FrozenFixtures

open Laminar Laminar.SeparatorFixtures

set_option maxHeartbeats 2000000

set_option maxRecDepth 65536

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail Matrix.cons_val_succ Matrix.cons_val_zero

def octa46Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (878) + (-132 : ℝ) • axis 0 + (-89 : ℝ) • axis 1 + (-72 : ℝ) • axis 2)

lemma octa46_section : convexHull ℝ (octa4 '' (↑({0,1,2,3,4,5,6} : Finset (Fin 10)) : Set (Fin 10))) ∩ {y | octa46Form y = 0} =

    convexHull ℝ (octa4 '' (↑({0,2,4} : Finset (Fin 10)) : Set (Fin 10))) := by

  apply frozen_section3 octa4 {0,1,2,3,4,5,6} 0 2 4 (by decide) (by decide) (by decide)

    octa46Form (AffineMap.const ℝ _ (207) + (-31 : ℝ) • axis 0 + (-21 : ℝ) • axis 1 + (-17 : ℝ) • axis 2) (AffineMap.const ℝ _ (366) + (-55 : ℝ) • axis 0 + (-37 : ℝ) • axis 1 + (-30 : ℝ) • axis 2) (AffineMap.const ℝ _ (306) + (-46 : ℝ) • axis 0 + (-31 : ℝ) • axis 1 + (-25 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

  · intro y hz; norm_num [octa46Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [octa46Form, axis, octa4] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [octa46Form, axis, octa4] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [octa46Form, axis, octa4] at *; linarith

lemma octa46_split : SplitWitness octa4 {0,1,2,3,4,5,6} {{0,3,5},{1,2,5},{1,3,4}} {0,2,4} octa46Form := by

  refine ⟨by decide, by decide, ?_, ⟨1, by decide, by norm_num [octa46Form, axis, octa4]⟩,

    ⟨6, by decide, by norm_num [octa46Form, axis, octa4]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

  · intro F hF

    simp only [Finset.mem_insert, Finset.mem_singleton] at hF

    rcases hF with rfl | rfl | rfl

    · apply affine_nonzero_on_facet octa4 {0,3,5} octa46Form ?_ (a := 3) (by decide)

        (by norm_num [octa46Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

    · apply affine_nonzero_on_facet octa4 {1,2,5} octa46Form ?_ (a := 1) (by decide)

        (by norm_num [octa46Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

    · apply affine_nonzero_on_facet octa4 {1,3,4} octa46Form ?_ (a := 1) (by decide)

        (by norm_num [octa46Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa46Form, axis, octa4, Fin.ext_iff] at *

lemma octa46_children : childPts octa4 {0,1,2,3,4,5,6} {0,2,4} octa46Form = {0,1,2,3,4,5} ∧

    childPts octa4 {0,1,2,3,4,5,6} {0,2,4} (-octa46Form) = {0,2,4,6} ∧

    childInh octa4 {0,1,2,3,4,5,6} {{0,3,5},{1,2,5},{1,3,4}} {0,2,4} octa46Form = {{0,2,4},{0,3,5},{1,2,5},{1,3,4}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa46Form, axis, octa4]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa46Form, axis, octa4]

  · have hh : childPts octa4 {0,1,2,3,4,5,6} {0,2,4} octa46Form = {0,1,2,3,4,5} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa46Form, axis, octa4]

    simp only [childInh, hh]; decide +kernel

def octa47Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (256/41) + (-27/41 : ℝ) • axis 0 + (20/41 : ℝ) • axis 1 + (29/41 : ℝ) • axis 2)

lemma octa47_section : convexHull ℝ (octa4 '' (↑({0,1,2,3,4,5,6,7} : Finset (Fin 10)) : Set (Fin 10))) ∩ {y | octa47Form y = 0} =

    convexHull ℝ (octa4 '' (↑({0,3,5} : Finset (Fin 10)) : Set (Fin 10))) := by

  apply frozen_section3 octa4 {0,1,2,3,4,5,6,7} 0 3 5 (by decide) (by decide) (by decide)

    octa47Form (AffineMap.const ℝ _ (107/41) + (-6/41 : ℝ) • axis 0 + (9/41 : ℝ) • axis 1 + (11/41 : ℝ) • axis 2) (AffineMap.const ℝ _ (292/123) + (-34/123 : ℝ) • axis 0 + (10/123 : ℝ) • axis 1 + (35/123 : ℝ) • axis 2) (AffineMap.const ℝ _ (278/123) + (-29/123 : ℝ) • axis 0 + (23/123 : ℝ) • axis 1 + (19/123 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

  · intro y hz; norm_num [octa47Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [octa47Form, axis, octa4] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [octa47Form, axis, octa4] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [octa47Form, axis, octa4] at *; linarith

lemma octa47_split : SplitWitness octa4 {0,1,2,3,4,5,6,7} {{1,2,5},{1,3,4}} {0,3,5} octa47Form := by

  refine ⟨by decide, by decide, ?_, ⟨1, by decide, by norm_num [octa47Form, axis, octa4]⟩,

    ⟨7, by decide, by norm_num [octa47Form, axis, octa4]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

  · intro F hF

    simp only [Finset.mem_insert, Finset.mem_singleton] at hF

    rcases hF with rfl | rfl

    · apply affine_nonzero_on_facet octa4 {1,2,5} octa47Form ?_ (a := 1) (by decide)

        (by norm_num [octa47Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

    · apply affine_nonzero_on_facet octa4 {1,3,4} octa47Form ?_ (a := 1) (by decide)

        (by norm_num [octa47Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa47Form, axis, octa4, Fin.ext_iff] at *

lemma octa47_children : childPts octa4 {0,1,2,3,4,5,6,7} {0,3,5} octa47Form = {0,1,2,3,4,5,6} ∧

    childPts octa4 {0,1,2,3,4,5,6,7} {0,3,5} (-octa47Form) = {0,3,5,7} ∧

    childInh octa4 {0,1,2,3,4,5,6,7} {{1,2,5},{1,3,4}} {0,3,5} octa47Form = {{0,3,5},{1,2,5},{1,3,4}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa47Form, axis, octa4]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa47Form, axis, octa4]

  · have hh : childPts octa4 {0,1,2,3,4,5,6,7} {0,3,5} octa47Form = {0,1,2,3,4,5,6} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa47Form, axis, octa4]

    simp only [childInh, hh]; decide +kernel

def octa48Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (415/117) + (47/117 : ℝ) • axis 0 + (-1/3 : ℝ) • axis 1 + (4/13 : ℝ) • axis 2)

lemma octa48_section : convexHull ℝ (octa4 '' (↑({0,1,2,3,4,5,6,7,8} : Finset (Fin 10)) : Set (Fin 10))) ∩ {y | octa48Form y = 0} =

    convexHull ℝ (octa4 '' (↑({1,2,5} : Finset (Fin 10)) : Set (Fin 10))) := by

  apply frozen_section3 octa4 {0,1,2,3,4,5,6,7,8} 1 2 5 (by decide) (by decide) (by decide)

    octa48Form (AffineMap.const ℝ _ (457/234) + (23/234 : ℝ) • axis 0 + (-1/6 : ℝ) • axis 1 + (5/26 : ℝ) • axis 2) (AffineMap.const ℝ _ (40/39) + (5/39 : ℝ) • axis 0 + (0 : ℝ) • axis 1 + (1/13 : ℝ) • axis 2) (AffineMap.const ℝ _ (367/234) + (41/234 : ℝ) • axis 0 + (-1/6 : ℝ) • axis 1 + (1/26 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

  · intro y hz; norm_num [octa48Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [octa48Form, axis, octa4] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [octa48Form, axis, octa4] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [octa48Form, axis, octa4] at *; linarith

lemma octa48_split : SplitWitness octa4 {0,1,2,3,4,5,6,7,8} {{1,3,4}} {1,2,5} octa48Form := by

  refine ⟨by decide, by decide, ?_, ⟨0, by decide, by norm_num [octa48Form, axis, octa4]⟩,

    ⟨8, by decide, by norm_num [octa48Form, axis, octa4]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

  · intro F hF

    simp only [Finset.mem_insert, Finset.mem_singleton] at hF

    rcases hF with rfl

    · apply affine_nonzero_on_facet octa4 {1,3,4} octa48Form ?_ (a := 3) (by decide)

        (by norm_num [octa48Form, axis, octa4])

      intro i hi; fin_cases i <;> norm_num [octa48Form, axis, octa4, Fin.ext_iff] at *

lemma octa48_children : childPts octa4 {0,1,2,3,4,5,6,7,8} {1,2,5} octa48Form = {0,1,2,3,4,5,6,7} ∧

    childPts octa4 {0,1,2,3,4,5,6,7,8} {1,2,5} (-octa48Form) = {1,2,5,8} ∧

    childInh octa4 {0,1,2,3,4,5,6,7,8} {{1,3,4}} {1,2,5} octa48Form = {{1,2,5},{1,3,4}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa48Form, axis, octa4]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa48Form, axis, octa4]

  · have hh : childPts octa4 {0,1,2,3,4,5,6,7,8} {1,2,5} octa48Form = {0,1,2,3,4,5,6,7} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa48Form, axis, octa4]

    simp only [childInh, hh]; decide +kernel

def octa49Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (883/24) + (31/6 : ℝ) • axis 0 + (109/24 : ℝ) • axis 1 + (-83/24 : ℝ) • axis 2)

lemma octa49_section : convexHull ℝ (octa4 '' (↑({0,1,2,3,4,5,6,7,8,9} : Finset (Fin 10)) : Set (Fin 10))) ∩ {y | octa49Form y = 0} =

    convexHull ℝ (octa4 '' (↑({1,3,4} : Finset (Fin 10)) : Set (Fin 10))) := by

  apply frozen_section3 octa4 {0,1,2,3,4,5,6,7,8,9} 1 3 4 (by decide) (by decide) (by decide)

    octa49Form (AffineMap.const ℝ _ (335/24) + (11/6 : ℝ) • axis 0 + (41/24 : ℝ) • axis 1 + (-31/24 : ℝ) • axis 2) (AffineMap.const ℝ _ (115/12) + (4/3 : ℝ) • axis 0 + (13/12 : ℝ) • axis 1 + (-11/12 : ℝ) • axis 2) (AffineMap.const ℝ _ (57/4) + (2 : ℝ) • axis 0 + (7/4 : ℝ) • axis 1 + (-5/4 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [octa49Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa49Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa49Form, axis, octa4, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [octa49Form, axis, octa4, Fin.ext_iff] at *

  · intro y hz; norm_num [octa49Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [octa49Form, axis, octa4] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [octa49Form, axis, octa4] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [octa49Form, axis, octa4] at *; linarith

lemma octa49_split : SplitWitness octa4 {0,1,2,3,4,5,6,7,8,9} {} {1,3,4} octa49Form := by

  refine ⟨by decide, by decide, ?_, ⟨0, by decide, by norm_num [octa49Form, axis, octa4]⟩,

    ⟨9, by decide, by norm_num [octa49Form, axis, octa4]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [octa49Form, axis, octa4, Fin.ext_iff] at *

  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma octa49_children : childPts octa4 {0,1,2,3,4,5,6,7,8,9} {1,3,4} octa49Form = {0,1,2,3,4,5,6,7,8} ∧

    childPts octa4 {0,1,2,3,4,5,6,7,8,9} {1,3,4} (-octa49Form) = {1,3,4,9} ∧

    childInh octa4 {0,1,2,3,4,5,6,7,8,9} {} {1,3,4} octa49Form = {{1,3,4}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa49Form, axis, octa4]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa49Form, axis, octa4]

  · have hh : childPts octa4 {0,1,2,3,4,5,6,7,8,9} {1,3,4} octa49Form = {0,1,2,3,4,5,6,7,8} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [octa49Form, axis, octa4]

    simp only [childInh, hh]; decide +kernel

end Laminar.FrozenFixtures
