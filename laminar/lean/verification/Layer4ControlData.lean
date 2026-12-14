/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenOctaFill
import Laminar.FrozenOctaEdges
import Laminar.FrozenTile
import verification.Layer3ControlFacts
noncomputable section
namespace Laminar.Layer4Controls
open Laminar Laminar.Fixtures Laminar.BisectionFixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

def tetraOut : Config 5 3 := ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![1/2,1/2,1/2]]
def tetraOutQ : Fin 5 → Fin 3 → ℚ := ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![1/2,1/2,1/2]]
def octa6 : Config 6 3 := ![![8,-2,0],![-8,1,0],![1,10,-2],![1,-10,-1],![2,-2,11],![-2,-1,-10]]
def octa6Q : Fin 6 → Fin 3 → ℚ := ![![8,-2,0],![-8,1,0],![1,10,-2],![1,-10,-1],![2,-2,11],![-2,-1,-10]]
def square5 : Config 5 2 := ![![0,0],![1,0],![1,1],![0,1],![2/3,1/4]]
def square5Q : Fin 5 → Fin 2 → ℚ := ![![0,0],![1,0],![1,1],![0,1],![2/3,1/4]]

lemma tetraOut_gp : GeneralPosition tetraOut := by
  have hm : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      rationalOrient tetraOutQ ![a,b,c,d] ≠ 0 := by decide +kernel
  convert gp_of_rational3 (by decide) tetraOutQ hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [tetraOut,tetraOutQ]

lemma octa6_gp : GeneralPosition octa6 := by
  have hm : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      rationalOrient octa6Q ![a,b,c,d] ≠ 0 := by decide +kernel
  convert gp_of_rational3 (by decide) octa6Q hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [octa6,octa6Q]

lemma square5_gp : GeneralPosition square5 := by
  have hm : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      Layer2aControls.rationalOrient2 square5Q ![a,b,c] ≠ 0 := by decide +kernel
  convert Layer2aControls.gp_of_rational2 (by decide) square5Q hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [square5,square5Q]

end Laminar.Layer4Controls
