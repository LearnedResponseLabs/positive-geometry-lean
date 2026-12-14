/- SPDX-License-Identifier: Apache-2.0 -/

import Laminar.FrozenCertificates

noncomputable section

namespace Laminar.FrozenFixtures

open Laminar Laminar.SeparatorFixtures

set_option maxHeartbeats 2000000

set_option maxRecDepth 65536

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail Matrix.cons_val_succ Matrix.cons_val_zero

def tetraCaps5Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (105/2) + (-105/2 : ℝ) • axis 0 + (-105/2 : ℝ) • axis 1 + (-105/2 : ℝ) • axis 2)

lemma tetraCaps5_section : convexHull ℝ (tetraCaps '' (↑({0,1,2,3,4,5} : Finset (Fin 8)) : Set (Fin 8))) ∩ {y | tetraCaps5Form y = 0} =

    convexHull ℝ (tetraCaps '' (↑({1,2,3} : Finset (Fin 8)) : Set (Fin 8))) := by

  apply frozen_section3 tetraCaps {0,1,2,3,4,5} 1 2 3 (by decide) (by decide) (by decide)

    tetraCaps5Form (AffineMap.const ℝ _ (21) + (-20 : ℝ) • axis 0 + (-21 : ℝ) • axis 1 + (-21 : ℝ) • axis 2) (AffineMap.const ℝ _ (35/2) + (-35/2 : ℝ) • axis 0 + (-33/2 : ℝ) • axis 1 + (-35/2 : ℝ) • axis 2) (AffineMap.const ℝ _ (15) + (-15 : ℝ) • axis 0 + (-15 : ℝ) • axis 1 + (-14 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro y hz; norm_num [tetraCaps5Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [tetraCaps5Form, axis, tetraCaps] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [tetraCaps5Form, axis, tetraCaps] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [tetraCaps5Form, axis, tetraCaps] at *; linarith

lemma tetraCaps5_split : SplitWitness tetraCaps {0,1,2,3,4,5} {{0,2,3},{0,1,3}} {1,2,3} tetraCaps5Form := by

  refine ⟨by decide, by decide, ?_, ⟨0, by decide, by norm_num [tetraCaps5Form, axis, tetraCaps]⟩,

    ⟨5, by decide, by norm_num [tetraCaps5Form, axis, tetraCaps]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro F hF

    simp only [Finset.mem_insert, Finset.mem_singleton] at hF

    rcases hF with rfl | rfl

    · apply affine_nonzero_on_facet tetraCaps {0,2,3} tetraCaps5Form ?_ (a := 0) (by decide)

        (by norm_num [tetraCaps5Form, axis, tetraCaps])

      intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

    · apply affine_nonzero_on_facet tetraCaps {0,1,3} tetraCaps5Form ?_ (a := 0) (by decide)

        (by norm_num [tetraCaps5Form, axis, tetraCaps])

      intro i hi; fin_cases i <;> norm_num [tetraCaps5Form, axis, tetraCaps, Fin.ext_iff] at *

lemma tetraCaps5_children : childPts tetraCaps {0,1,2,3,4,5} {1,2,3} tetraCaps5Form = {0,1,2,3,4} ∧

    childPts tetraCaps {0,1,2,3,4,5} {1,2,3} (-tetraCaps5Form) = {1,2,3,5} ∧

    childInh tetraCaps {0,1,2,3,4,5} {{0,2,3},{0,1,3}} {1,2,3} tetraCaps5Form = {{1,2,3},{0,2,3},{0,1,3}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps5Form, axis, tetraCaps]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps5Form, axis, tetraCaps]

  · have hh : childPts tetraCaps {0,1,2,3,4,5} {1,2,3} tetraCaps5Form = {0,1,2,3,4} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps5Form, axis, tetraCaps]

    simp only [childInh, hh]; decide +kernel

def tetraCaps6Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (0) + (5 : ℝ) • axis 0 + (0 : ℝ) • axis 1 + (0 : ℝ) • axis 2)

lemma tetraCaps6_section : convexHull ℝ (tetraCaps '' (↑({0,1,2,3,4,5,6} : Finset (Fin 8)) : Set (Fin 8))) ∩ {y | tetraCaps6Form y = 0} =

    convexHull ℝ (tetraCaps '' (↑({0,2,3} : Finset (Fin 8)) : Set (Fin 8))) := by

  apply frozen_section3 tetraCaps {0,1,2,3,4,5,6} 0 2 3 (by decide) (by decide) (by decide)

    tetraCaps6Form (AffineMap.const ℝ _ (1) + (40/21 : ℝ) • axis 0 + (-1 : ℝ) • axis 1 + (-1 : ℝ) • axis 2) (AffineMap.const ℝ _ (0) + (10/7 : ℝ) • axis 0 + (1 : ℝ) • axis 1 + (0 : ℝ) • axis 2) (AffineMap.const ℝ _ (0) + (5/3 : ℝ) • axis 0 + (0 : ℝ) • axis 1 + (1 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro y hz; norm_num [tetraCaps6Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [tetraCaps6Form, axis, tetraCaps] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [tetraCaps6Form, axis, tetraCaps] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [tetraCaps6Form, axis, tetraCaps] at *; linarith

lemma tetraCaps6_split : SplitWitness tetraCaps {0,1,2,3,4,5,6} {{0,1,3}} {0,2,3} tetraCaps6Form := by

  refine ⟨by decide, by decide, ?_, ⟨1, by decide, by norm_num [tetraCaps6Form, axis, tetraCaps]⟩,

    ⟨6, by decide, by norm_num [tetraCaps6Form, axis, tetraCaps]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro F hF

    simp only [Finset.mem_insert, Finset.mem_singleton] at hF

    rcases hF with rfl

    · apply affine_nonzero_on_facet tetraCaps {0,1,3} tetraCaps6Form ?_ (a := 1) (by decide)

        (by norm_num [tetraCaps6Form, axis, tetraCaps])

      intro i hi; fin_cases i <;> norm_num [tetraCaps6Form, axis, tetraCaps, Fin.ext_iff] at *

lemma tetraCaps6_children : childPts tetraCaps {0,1,2,3,4,5,6} {0,2,3} tetraCaps6Form = {0,1,2,3,4,5} ∧

    childPts tetraCaps {0,1,2,3,4,5,6} {0,2,3} (-tetraCaps6Form) = {0,2,3,6} ∧

    childInh tetraCaps {0,1,2,3,4,5,6} {{0,1,3}} {0,2,3} tetraCaps6Form = {{0,2,3},{0,1,3}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps6Form, axis, tetraCaps]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps6Form, axis, tetraCaps]

  · have hh : childPts tetraCaps {0,1,2,3,4,5,6} {0,2,3} tetraCaps6Form = {0,1,2,3,4,5} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps6Form, axis, tetraCaps]

    simp only [childInh, hh]; decide +kernel

def tetraCaps7Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (0) + (0 : ℝ) • axis 0 + (5 : ℝ) • axis 1 + (0 : ℝ) • axis 2)

lemma tetraCaps7_section : convexHull ℝ (tetraCaps '' (↑({0,1,2,3,4,5,6,7} : Finset (Fin 8)) : Set (Fin 8))) ∩ {y | tetraCaps7Form y = 0} =

    convexHull ℝ (tetraCaps '' (↑({0,1,3} : Finset (Fin 8)) : Set (Fin 8))) := by

  apply frozen_section3 tetraCaps {0,1,2,3,4,5,6,7} 0 1 3 (by decide) (by decide) (by decide)

    tetraCaps7Form (AffineMap.const ℝ _ (1) + (-1 : ℝ) • axis 0 + (65/28 : ℝ) • axis 1 + (-1 : ℝ) • axis 2) (AffineMap.const ℝ _ (0) + (1 : ℝ) • axis 0 + (5/4 : ℝ) • axis 1 + (0 : ℝ) • axis 2) (AffineMap.const ℝ _ (0) + (0 : ℝ) • axis 0 + (10/7 : ℝ) • axis 1 + (1 : ℝ) • axis 2)

  · intro i hi; fin_cases i <;> norm_num [tetraCaps7Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps7Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps7Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro i hi; fin_cases i <;> norm_num [tetraCaps7Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro y hz; norm_num [tetraCaps7Form, axis] at *; linarith

  · intro y hz; ext i; fin_cases i
    · change y (0 : Fin 3) = _; norm_num [tetraCaps7Form, axis, tetraCaps] at *; linarith
    · change y (1 : Fin 3) = _; norm_num [tetraCaps7Form, axis, tetraCaps] at *; linarith
    · change y (2 : Fin 3) = _; norm_num [tetraCaps7Form, axis, tetraCaps] at *; linarith

lemma tetraCaps7_split : SplitWitness tetraCaps {0,1,2,3,4,5,6,7} {} {0,1,3} tetraCaps7Form := by

  refine ⟨by decide, by decide, ?_, ⟨2, by decide, by norm_num [tetraCaps7Form, axis, tetraCaps]⟩,

    ⟨7, by decide, by norm_num [tetraCaps7Form, axis, tetraCaps]⟩, ?_⟩

  · intro i hi; fin_cases i <;> norm_num [tetraCaps7Form, axis, tetraCaps, Fin.ext_iff] at *

  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma tetraCaps7_children : childPts tetraCaps {0,1,2,3,4,5,6,7} {0,1,3} tetraCaps7Form = {0,1,2,3,4,5,6} ∧

    childPts tetraCaps {0,1,2,3,4,5,6,7} {0,1,3} (-tetraCaps7Form) = {0,1,3,7} ∧

    childInh tetraCaps {0,1,2,3,4,5,6,7} {} {0,1,3} tetraCaps7Form = {{0,1,3}} := by

  refine ⟨?_, ?_, ?_⟩

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps7Form, axis, tetraCaps]

  · ext i; fin_cases i <;>
      simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps7Form, axis, tetraCaps]

  · have hh : childPts tetraCaps {0,1,2,3,4,5,6,7} {0,1,3} tetraCaps7Form = {0,1,2,3,4,5,6} := by

      ext i; fin_cases i <;>
        simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff] <;> norm_num [tetraCaps7Form, axis, tetraCaps]

    simp only [childInh, hh]; decide +kernel

end Laminar.FrozenFixtures
