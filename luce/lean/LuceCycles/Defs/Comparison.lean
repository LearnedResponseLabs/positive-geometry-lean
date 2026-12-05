-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Layers
import Mathlib.Logic.Equiv.Fin.Basic

open MeasureTheory

namespace LuceCycles

/-- Lemma 8.2. The physical labels of the two colours A and B and the possible
middle label, in the order A, middle, reversed B. -/
def auxiliaryLabels (n : ℕ) : Coloured (n / 2) ⊕ Fin (n % 2) ≃ Fin n :=
  (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.refl _) Fin.revPerm))).trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans <|
    finSumFinEquiv.trans (finCongr (by omega))

/-- Lemma 8.2. The two-colour permutation on physical labels, fixing the middle label. -/
def auxiliaryPermutation {n : ℕ} (U V : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) :=
  (auxiliaryLabels n).symm.trans
    ((Equiv.sumCongr (twoColour U V) (Equiv.refl _)).trans (auxiliaryLabels n))

/-- Lemma 8.2. The permutation law of the auxiliary completion. -/
noncomputable def auxiliaryLaw (n : ℕ) (d : ℝ) : Measure (Equiv.Perm (Fin n)) :=
  (twoCopies (n / 2) d).map (fun uv => auxiliaryPermutation uv.1 uv.2)

/-- Lemma 8.2(a,c). The innermost M layers in physical coordinates,
including the middle point if the size is odd. -/
def comparisonBand (n M : ℕ) : Set (Fin n) :=
  {i | n / 2 - M < index i ∧ index i ≤ n - n / 2 + M}

/-- Lemma 8.2(c). The union of auxiliary cycles meeting the band or middle point. -/
def comparisonRegion {n : ℕ} (σAux : Equiv.Perm (Fin n)) (M : ℕ) : Set (Fin n) :=
  {i | ∃ j ∈ comparisonBand n M, σAux.SameCycle i j}

end LuceCycles
