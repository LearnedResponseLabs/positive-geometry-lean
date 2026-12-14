/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionOctoMinors0
import Laminar.BisectionOctoMinors1
import Laminar.BisectionOctoMinors2
import Laminar.BisectionOctoMinors3
import Laminar.BisectionOctoMinors4
import Laminar.BisectionOctoMinors5
import Laminar.BisectionOctoMinors6
import Laminar.BisectionOctoMinors7
noncomputable section
namespace Laminar.BisectionFixtures
open Laminar Laminar.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma bipyramidQ_minors : ∀ a b c d : Fin 5,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient bipyramidQ ![a,b,c,d] ≠ 0 := by decide +kernel

theorem bipyramid_gp : GeneralPosition bipyramid := by
  convert gp_of_rational3 (by decide) bipyramidQ bipyramidQ_minors using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bipyramid, bipyramidQ]

theorem bipyramid_contact :
    convexHull ℝ (bipyramid '' ({0, 1, 2, 3} : Set (Fin 5))) ∩ convexHull ℝ (bipyramid '' ({0, 1, 2, 4} : Set (Fin 5))) =
      convexHull ℝ (bipyramid '' ({0, 1, 2} : Set (Fin 5))) := by
  have hd := hulls_disjoint_of_sides bipyramid {0,1,2,3} {0,1,2,4}
    (LinearMap.proj (2 : Fin 3)).toAffineMap
    (by intro i hi; fin_cases i <;> norm_num [bipyramid, Fin.ext_iff] at *)
    (by intro i hi; fin_cases i <;> norm_num [bipyramid, Fin.ext_iff] at *)
    (p := ![0,0,1]) (by norm_num)
  have hh := hull_inter_eq_of_disjoint_interiors bipyramid bipyramid_gp {0,1,2,3} {0,1,2,4}
    (by decide) (by decide) hd
  have he : ({0,1,2,3} ∩ {0,1,2,4} : Finset (Fin 5)) = {0,1,2} := by decide
  simpa only [he, Finset.coe_insert, Finset.coe_singleton] using hh

lemma octoQ_minors : ∀ a b c d : Fin 8,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient octoQ ![a,b,c,d] ≠ 0 := by
  intro a
  fin_cases a
  · exact octoQ_minors_0
  · exact octoQ_minors_1
  · exact octoQ_minors_2
  · exact octoQ_minors_3
  · exact octoQ_minors_4
  · exact octoQ_minors_5
  · exact octoQ_minors_6
  · exact octoQ_minors_7

theorem octo_gp : GeneralPosition octo := by
  convert gp_of_rational3 (by decide) octoQ octoQ_minors using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [octo, octoQ]

end Laminar.BisectionFixtures
