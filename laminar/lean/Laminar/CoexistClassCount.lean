/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistTwoSections
import Laminar.ColourFillOrbits

noncomputable section
namespace Laminar
variable {n : ℕ}

theorem twoSections_fill_classes_ncard (hn : 6 ≤ n) :
    (fillClasses n fun K => TwoSections K).ncard = if n = 6 then 1 else 2 ^ (n - 7) + 2 ^ ((n - 5) / 2 - 1) := by
  have he : (fillClasses n fun K => TwoSections K) =
      (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c) := by
    ext O
    constructor
    · rintro ⟨K, hK, hP, rfl⟩
      exact ⟨K, hK, (twoSections_iff_exists_thin hK).mp hP, rfl⟩
    · rintro ⟨K, hK, hP, rfl⟩
      exact ⟨K, hK, (twoSections_iff_exists_thin hK).mpr hP, rfl⟩
  rw [he]
  exact thin_fill_classes_ncard hn

end Laminar
