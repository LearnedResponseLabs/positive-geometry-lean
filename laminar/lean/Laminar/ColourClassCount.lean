/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourCompositions

noncomputable section
namespace Laminar

lemma colour_classes_formula_of_correspondence {n : ℕ} (hn : 6 ≤ n)
    (hclasses : (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      {O : Set (List ℕ) | ∃ l ∈ compositions (n - 5), O = {l, l.reverse}}.ncard) :
    (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      if n = 6 then 1 else 2 ^ (n - 7) + 2 ^ ((n - 5) / 2 - 1) := by
  rw [hclasses, compositions_reversal_ncard (by omega)]
  by_cases he : n = 6
  · subst n
    decide
  · rw [if_neg he]
    have h1 : n - 5 - 1 = (n - 7) + 1 := by omega
    have h2 : (n - 5) / 2 = ((n - 5) / 2 - 1) + 1 := by omega
    rw [h1, h2, Nat.pow_succ, Nat.pow_succ]
    have hexp : ((n - 5) / 2 - 1 + 1) - 1 = (n - 5) / 2 - 1 := by omega
    rw [hexp, ← Nat.add_mul, Nat.mul_div_cancel]
    norm_num

end Laminar
