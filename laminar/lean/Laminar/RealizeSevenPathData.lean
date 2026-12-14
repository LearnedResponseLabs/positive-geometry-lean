/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSevenCore

noncomputable section
open Classical
namespace Laminar
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_succ Matrix.vecHead Matrix.vecTail

def realizePath7Q : Fin 7 → Fin 3 → ℚ := ![![(0),(0),(0)],![(1),(0),(0)],![(0),(1),(0)],![(0),(0),(1)],![(1/3),(-1/16),(4/9)],![(41/144),(19/48),(73/144)],![(13/27),(-1/18),(4015/20736)]]
def realizePath7 : Config 7 3 := fun i j => (realizePath7Q i j : ℝ)
def realizePath7Tiles : Finset (Finset (Fin 7)) := {{0,1,2,3},{0,1,3,4},{0,1,4,6},{1,2,3,5}}

lemma realizePath7_minors : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Fixtures.rationalOrient realizePath7Q ![a,b,c,d] ≠ 0 := by decide +kernel

lemma realizePath7_gp : GeneralPosition realizePath7 := by
  apply (generalPosition_iff_orient_ne_zero (by norm_num) _).mpr
  intro s hs
  change orient (fun i j => (realizePath7Q i j : ℝ)) s ≠ 0
  rw [Fixtures.orient_cast]
  apply Rat.cast_ne_zero.mpr
  have he : s = ![s 0,s 1,s 2,s 3] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact realizePath7_minors _ _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))

end Laminar
