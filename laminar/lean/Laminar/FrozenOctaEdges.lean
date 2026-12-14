/- SPDX-License-Identifier: Apache-2.0 -/

import Laminar.FrozenCertificates

noncomputable section

namespace Laminar.FrozenFixtures

open Laminar Laminar.SeparatorFixtures

set_option maxHeartbeats 2000000

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

lemma frozen_edge_symm {a b : Fin 10} (h : CoreEdge octa4 octaCore a b) : CoreEdge octa4 octaCore b a := by
  obtain ⟨ha,hb,hab,g,hga,hgb,hg⟩ := h
  exact ⟨hb,ha,hab.symm,g,hgb,hga,fun c hc hcb hca => hg c hc hca hcb⟩

def octaEdge02Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (1541572/1603305) + (-74521/534435 : ℝ) • axis 0 + (-123466/1603305 : ℝ) • axis 1 + (9261/356290 : ℝ) • axis 2)

lemma octaEdge02 : CoreEdge octa4 octaCore 0 2 := by
  refine ⟨by decide, by decide, by decide, octaEdge02Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge02Form, axis, octa4]
  · norm_num [octaEdge02Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge02Form, axis, octa4, Fin.ext_iff] at *

def octaEdge03Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (213058/203811) + (-29345/271748 : ℝ) • axis 0 + (18494/203811 : ℝ) • axis 1 + (24437/815244 : ℝ) • axis 2)

lemma octaEdge03 : CoreEdge octa4 octaCore 0 3 := by
  refine ⟨by decide, by decide, by decide, octaEdge03Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge03Form, axis, octa4]
  · norm_num [octaEdge03Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge03Form, axis, octa4, Fin.ext_iff] at *

def octaEdge04Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (3059996/3057165) + (-127028/1019055 : ℝ) • axis 0 + (5662/3057165 : ℝ) • axis 1 + (-23096/339685 : ℝ) • axis 2)

lemma octaEdge04 : CoreEdge octa4 octaCore 0 4 := by
  refine ⟨by decide, by decide, by decide, octaEdge04Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge04Form, axis, octa4]
  · norm_num [octaEdge04Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge04Form, axis, octa4, Fin.ext_iff] at *

def octaEdge05Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (107522/106887) + (-17497/142516 : ℝ) • axis 0 + (1270/106887 : ℝ) • axis 1 + (52999/427548 : ℝ) • axis 2)

lemma octaEdge05 : CoreEdge octa4 octaCore 0 5 := by
  refine ⟨by decide, by decide, by decide, octaEdge05Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge05Form, axis, octa4]
  · norm_num [octaEdge05Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge05Form, axis, octa4, Fin.ext_iff] at *

def octaEdge12Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (1515622/1603305) + (55844/534435 : ℝ) • axis 0 + (-175366/1603305 : ℝ) • axis 1 + (-3917/178145 : ℝ) • axis 2)

lemma octaEdge12 : CoreEdge octa4 octaCore 1 2 := by
  refine ⟨by decide, by decide, by decide, octaEdge12Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge12Form, axis, octa4]
  · norm_num [octaEdge12Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge12Form, axis, octa4, Fin.ext_iff] at *

def octaEdge13Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (216314/203811) + (10055/67937 : ℝ) • axis 0 + (25006/203811 : ℝ) • axis 1 + (-3581/203811 : ℝ) • axis 2)

lemma octaEdge13 : CoreEdge octa4 octaCore 1 3 := by
  refine ⟨by decide, by decide, by decide, octaEdge13Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge13Form, axis, octa4]
  · norm_num [octaEdge13Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge13Form, axis, octa4, Fin.ext_iff] at *

def octaEdge14Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (3059126/3057165) + (127627/1019055 : ℝ) • axis 0 + (3922/3057165 : ℝ) • axis 1 + (-38556/339685 : ℝ) • axis 2)

lemma octaEdge14 : CoreEdge octa4 octaCore 1 4 := by
  refine ⟨by decide, by decide, by decide, octaEdge14Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge14Form, axis, octa4]
  · norm_num [octaEdge14Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge14Form, axis, octa4, Fin.ext_iff] at *

def octaEdge15Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (107530/106887) + (4534/35629 : ℝ) • axis 0 + (1286/106887 : ℝ) • axis 1 + (7904/106887 : ℝ) • axis 2)

lemma octaEdge15 : CoreEdge octa4 octaCore 1 5 := by
  refine ⟨by decide, by decide, by decide, octaEdge15Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge15Form, axis, octa4]
  · norm_num [octaEdge15Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge15Form, axis, octa4, Fin.ext_iff] at *

def octaEdge24Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (1741/1845) + (-13/615 : ℝ) • axis 0 + (-208/1845 : ℝ) • axis 1 + (-21/205 : ℝ) • axis 2)

lemma octaEdge24 : CoreEdge octa4 octaCore 2 4 := by
  refine ⟨by decide, by decide, by decide, octaEdge24Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge24Form, axis, octa4]
  · norm_num [octaEdge24Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge24Form, axis, octa4, Fin.ext_iff] at *

def octaEdge25Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (837/869) + (-12/869 : ℝ) • axis 0 + (-64/869 : ℝ) • axis 1 + (185/1738 : ℝ) • axis 2)

lemma octaEdge25 : CoreEdge octa4 octaCore 2 5 := by
  refine ⟨by decide, by decide, by decide, octaEdge25Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge25Form, axis, octa4]
  · norm_num [octaEdge25Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge25Form, axis, octa4, Fin.ext_iff] at *

def octaEdge34Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (1753/1657) + (36/1657 : ℝ) • axis 0 + (192/1657 : ℝ) • axis 1 + (-131/1657 : ℝ) • axis 2)

lemma octaEdge34 : CoreEdge octa4 octaCore 3 4 := by
  refine ⟨by decide, by decide, by decide, octaEdge34Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge34Form, axis, octa4]
  · norm_num [octaEdge34Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge34Form, axis, octa4, Fin.ext_iff] at *

def octaEdge35Form : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (AffineMap.const ℝ _ (43/41) + (3/164 : ℝ) • axis 0 + (4/41 : ℝ) • axis 1 + (15/164 : ℝ) • axis 2)

lemma octaEdge35 : CoreEdge octa4 octaCore 3 5 := by
  refine ⟨by decide, by decide, by decide, octaEdge35Form, ?_, ?_, ?_⟩
  · norm_num [octaEdge35Form, axis, octa4]
  · norm_num [octaEdge35Form, axis, octa4]
  · intro c hc hca hcb; fin_cases c <;> norm_num [octaCore, octaEdge35Form, axis, octa4, Fin.ext_iff] at *

lemma octaNoEdge01 : ¬ CoreEdge octa4 octaCore 0 1 := by
  rintro ⟨_,_,_,g,ha,hb,hpos⟩
  have e0 := affine_value3 g (octa4 0)
  have e1 := affine_value3 g (octa4 1)
  have e2 := affine_value3 g (octa4 2)
  have e3 := affine_value3 g (octa4 3)
  have e4 := affine_value3 g (octa4 4)
  have e5 := affine_value3 g (octa4 5)
  have h2 := hpos 2 (by decide) (by decide) (by decide)
  have h3 := hpos 3 (by decide) (by decide) (by decide)
  have h4 := hpos 4 (by decide) (by decide) (by decide)
  have h5 := hpos 5 (by decide) (by decide) (by decide)
  norm_num [octa4] at ha hb e0 e1 e2 e3 e4 e5 h2 h3 h4 h5
  linarith

lemma octaNoEdge23 : ¬ CoreEdge octa4 octaCore 2 3 := by
  rintro ⟨_,_,_,g,ha,hb,hpos⟩
  have e0 := affine_value3 g (octa4 0)
  have e1 := affine_value3 g (octa4 1)
  have e2 := affine_value3 g (octa4 2)
  have e3 := affine_value3 g (octa4 3)
  have e4 := affine_value3 g (octa4 4)
  have e5 := affine_value3 g (octa4 5)
  have h0 := hpos 0 (by decide) (by decide) (by decide)
  have h1 := hpos 1 (by decide) (by decide) (by decide)
  have h4 := hpos 4 (by decide) (by decide) (by decide)
  have h5 := hpos 5 (by decide) (by decide) (by decide)
  norm_num [octa4] at ha hb e0 e1 e2 e3 e4 e5 h0 h1 h4 h5
  linarith

lemma octaNoEdge45 : ¬ CoreEdge octa4 octaCore 4 5 := by
  rintro ⟨_,_,_,g,ha,hb,hpos⟩
  have e0 := affine_value3 g (octa4 0)
  have e1 := affine_value3 g (octa4 1)
  have e2 := affine_value3 g (octa4 2)
  have e3 := affine_value3 g (octa4 3)
  have e4 := affine_value3 g (octa4 4)
  have e5 := affine_value3 g (octa4 5)
  have h0 := hpos 0 (by decide) (by decide) (by decide)
  have h1 := hpos 1 (by decide) (by decide) (by decide)
  have h2 := hpos 2 (by decide) (by decide) (by decide)
  have h3 := hpos 3 (by decide) (by decide) (by decide)
  norm_num [octa4] at ha hb e0 e1 e2 e3 e4 e5 h0 h1 h2 h3
  linarith

def octaEdgePairs : Finset (Fin 10 × Fin 10) := {(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(2,0),(3,0),(4,0),(5,0),(2,1),(3,1),(4,1),(5,1),(4,2),(5,2),(4,3),(5,3)}

lemma octa4_edge_iff (a : Fin 10) (ha : a ∈ octaCore) (b : Fin 10) (hb : b ∈ octaCore) :
    CoreEdge octa4 octaCore a b ↔ (a,b) ∈ octaEdgePairs := by
  constructor
  · intro he
    have hc : ∀ a ∈ octaCore, ∀ b ∈ octaCore, (a,b) ∈ octaEdgePairs ∨ a = b ∨
        (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=4 ∧ b=5) ∨ (a=5 ∧ b=4) := by decide +kernel
    rcases hc a ha b hb with hh | hh | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hh
    · exact False.elim (he.2.2.1 hh)
    · exact False.elim (octaNoEdge01 he)
    · exact False.elim (octaNoEdge01 (frozen_edge_symm he))
    · exact False.elim (octaNoEdge23 he)
    · exact False.elim (octaNoEdge23 (frozen_edge_symm he))
    · exact False.elim (octaNoEdge45 he)
    · exact False.elim (octaNoEdge45 (frozen_edge_symm he))
  · intro he
    simp only [octaEdgePairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact octaEdge02
    · exact octaEdge03
    · exact octaEdge04
    · exact octaEdge05
    · exact octaEdge12
    · exact octaEdge13
    · exact octaEdge14
    · exact octaEdge15
    · exact octaEdge24
    · exact octaEdge25
    · exact octaEdge34
    · exact octaEdge35
    · exact frozen_edge_symm octaEdge02
    · exact frozen_edge_symm octaEdge03
    · exact frozen_edge_symm octaEdge04
    · exact frozen_edge_symm octaEdge05
    · exact frozen_edge_symm octaEdge12
    · exact frozen_edge_symm octaEdge13
    · exact frozen_edge_symm octaEdge14
    · exact frozen_edge_symm octaEdge15
    · exact frozen_edge_symm octaEdge24
    · exact frozen_edge_symm octaEdge25
    · exact frozen_edge_symm octaEdge34
    · exact frozen_edge_symm octaEdge35


theorem octa4_edges_parity :
    ∀ a ∈ octaCore, ∀ b ∈ octaCore, CoreEdge octa4 octaCore a b ↔ ∃! t, t ∈ octa4Caps ∧ a ∈ t ∧ b ∈ t := by
  intro a ha b hb
  have hc : ∀ a ∈ octaCore, ∀ b ∈ octaCore, (a,b) ∈ octaEdgePairs ↔
      (octa4Caps.filter fun t => a ∈ t ∧ b ∈ t).card = 1 := by decide +kernel
  rw [octa4_edge_iff a ha b hb, hc a ha b hb, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter]


end Laminar.FrozenFixtures
