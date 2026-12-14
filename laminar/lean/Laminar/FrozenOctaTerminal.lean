/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCertificates
noncomputable section
namespace Laminar.FrozenFixtures
open Laminar
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

lemma octa4_core_terminal : Terminal octa4 octaCore octa4Splits := by
  intro τ ⟨g, hw⟩
  obtain ⟨a, ha, hga⟩ := hw.2.2.2.1
  obtain ⟨b, hb, hgb⟩ := hw.2.2.2.2.1
  have hab : a ≠ b := by intro he; subst b; linarith
  have hav := frozen_avoids_pair octa4 hw hga hgb
  have hpairs : ∀ a ∈ octaCore, ∀ b ∈ octaCore, a ≠ b →
      (a ∉ ({0,2,4} : Finset (Fin 10)) ∨ b ∉ ({0,2,4} : Finset (Fin 10))) →
      (a ∉ ({0,3,5} : Finset (Fin 10)) ∨ b ∉ ({0,3,5} : Finset (Fin 10))) →
      (a ∉ ({1,2,5} : Finset (Fin 10)) ∨ b ∉ ({1,2,5} : Finset (Fin 10))) →
      (a ∉ ({1,3,4} : Finset (Fin 10)) ∨ b ∉ ({1,3,4} : Finset (Fin 10))) →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by decide +kernel
  have e0 := affine_value3 g (octa4 0)
  have e1 := affine_value3 g (octa4 1)
  have e2 := affine_value3 g (octa4 2)
  have e3 := affine_value3 g (octa4 3)
  have e4 := affine_value3 g (octa4 4)
  have e5 := affine_value3 g (octa4 5)
  rcases hpairs a ha b hb hab (hav {0,2,4} (by decide)) (hav {0,3,5} (by decide)) (hav {1,2,5} (by decide)) (hav {1,3,4} (by decide)) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have z2 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {1,2,5})
      (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z3 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {1,3,4})
      (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z4 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {1,3,4})
      (q := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z5 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {1,2,5})
      (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z2 z3 z4 z5 hga hgb
    linarith
  · have z2 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {0,2,4})
      (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z3 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {0,3,5})
      (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z4 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {0,2,4})
      (q := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z5 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {0,3,5})
      (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z2 z3 z4 z5 hga hgb
    linarith
  · have z0 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {0,3,5})
      (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z1 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {1,3,4})
      (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z4 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {1,3,4})
      (q := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z5 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {0,3,5})
      (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z0 z1 z4 z5 hga hgb
    linarith
  · have z0 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {0,2,4})
      (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z1 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {1,2,5})
      (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z4 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {0,2,4})
      (q := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z5 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {1,2,5})
      (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z0 z1 z4 z5 hga hgb
    linarith
  · have z0 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {0,3,5})
      (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z1 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {1,2,5})
      (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z2 := frozen_two_blockers_zero octa4 hw (F := {0,2,4}) (G := {1,2,5})
      (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z3 := frozen_two_blockers_zero octa4 hw (F := {1,3,4}) (G := {0,3,5})
      (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z0 z1 z2 z3 hga hgb
    linarith
  · have z0 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {0,2,4})
      (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z1 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {1,3,4})
      (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z2 := frozen_two_blockers_zero octa4 hw (F := {1,2,5}) (G := {0,2,4})
      (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    have z3 := frozen_two_blockers_zero octa4 hw (F := {0,3,5}) (G := {1,3,4})
      (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hga hgb
    norm_num [octa4] at e0 e1 e2 e3 e4 e5 z0 z1 z2 z3 hga hgb
    linarith

end Laminar.FrozenFixtures
