/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FixtureProofs
noncomputable section
open scoped Matrix
namespace Laminar.Fixtures
open Laminar
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rationalOrient (X : Fin n → Fin 3 → ℚ) (s : Fin 4 → Fin n) : ℚ :=
      (X (s 1) 0 * (X (s 2) 1 * X (s 3) 2 - X (s 2) 2 * X (s 3) 1) -
       X (s 1) 1 * (X (s 2) 0 * X (s 3) 2 - X (s 2) 2 * X (s 3) 0) +
       X (s 1) 2 * (X (s 2) 0 * X (s 3) 1 - X (s 2) 1 * X (s 3) 0)) -
      (X (s 0) 0 * (X (s 2) 1 * X (s 3) 2 - X (s 2) 2 * X (s 3) 1) -
       X (s 0) 1 * (X (s 2) 0 * X (s 3) 2 - X (s 2) 2 * X (s 3) 0) +
       X (s 0) 2 * (X (s 2) 0 * X (s 3) 1 - X (s 2) 1 * X (s 3) 0)) +
      (X (s 0) 0 * (X (s 1) 1 * X (s 3) 2 - X (s 1) 2 * X (s 3) 1) -
       X (s 0) 1 * (X (s 1) 0 * X (s 3) 2 - X (s 1) 2 * X (s 3) 0) +
       X (s 0) 2 * (X (s 1) 0 * X (s 3) 1 - X (s 1) 1 * X (s 3) 0)) -
      (X (s 0) 0 * (X (s 1) 1 * X (s 2) 2 - X (s 1) 2 * X (s 2) 1) -
       X (s 0) 1 * (X (s 1) 0 * X (s 2) 2 - X (s 1) 2 * X (s 2) 0) +
       X (s 0) 2 * (X (s 1) 0 * X (s 2) 1 - X (s 1) 1 * X (s 2) 0))

lemma orient_cast (X : Fin n → Fin 3 → ℚ) (s : Fin 4 → Fin n) :
    orient (fun i j => (X i j : ℝ)) s = (rationalOrient X s : ℝ) := by
  simp only [orient_three, rationalOrient]
  push_cast
  rfl

def moment6Q : Fin 6 → Fin 3 → ℚ := fun i => ![(i : ℚ), (i : ℚ) ^ 2, (i : ℚ) ^ 3]

def fillAQ : Fin 6 → Fin 3 → ℚ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![-6, 9, -18], ![-26/3, 17, -18]]

def fillBQ : Fin 6 → Fin 3 → ℚ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![-11/57, 8/57, -4/19], ![-143/497, 40/71, -180/497]]

lemma gp_of_rational (X : Fin 6 → Fin 3 → ℚ)
    (h : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      rationalOrient X ![a,b,c,d] ≠ 0) :
    GeneralPosition (fun i j => (X i j : ℝ)) := by
  apply (generalPosition_iff_orient_ne_zero (by norm_num) _).mpr
  intro s hs
  rw [orient_cast]
  apply Rat.cast_ne_zero.mpr
  have he : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))

lemma moment6Q_minors : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient moment6Q ![a,b,c,d] ≠ 0 := by decide +kernel

lemma fillAQ_minors : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient fillAQ ![a,b,c,d] ≠ 0 := by decide +kernel

lemma fillBQ_minors : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient fillBQ ![a,b,c,d] ≠ 0 := by decide +kernel

theorem moment6_gp : GeneralPosition moment6 := by
  convert gp_of_rational moment6Q moment6Q_minors using 1
  ext i j
  fin_cases j <;> simp [moment6, moment6Q, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem fillAB_gp : GeneralPosition fillA ∧ GeneralPosition fillB := by
  constructor
  · convert gp_of_rational fillAQ fillAQ_minors using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [fillA, fillAQ]
  · convert gp_of_rational fillBQ fillBQ_minors using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [fillB, fillBQ]
end Laminar.Fixtures
