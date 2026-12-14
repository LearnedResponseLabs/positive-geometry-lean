/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionRational
noncomputable section
namespace Laminar.BisectionFixtures
open Laminar.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

lemma octoQ_minors_6 : ∀ b c d : Fin 8,
    (6 : Fin 8) ≠ b → (6 : Fin 8) ≠ c → (6 : Fin 8) ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient octoQ ![6,b,c,d] ≠ 0 := by decide +kernel
end Laminar.BisectionFixtures
