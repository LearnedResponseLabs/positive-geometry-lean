-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Profiles

open Filter
open scoped Topology

namespace LuceCycles.Statements

/-- Theorem 3.1 (Excedance profile) (TV and excedances note), thm:exc. -/
def thm_exc : Prop :=
  ∀ d : ℝ, 0 < d →
    InProbability (fun k => permLaw (k + 1) .fastFirst d)
      (fun _ => excedanceFraction) (excedanceProfile d)

/-- Proposition 3.2 (The small-$d$ limit) (TV and excedances note), prop:exc-zero. -/
def prop_exc_zero : Prop :=
  Tendsto excedanceProfile (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-Real.eulerMascheroniConstant))))

end LuceCycles.Statements
