/- SPDX-License-Identifier: Apache-2.0
   Ordered pair minor calculation extends TP.ExchangeTwo (Apache-2.0).
   The rank-two identity uses the direct determinant expansion, no division. -/
import OG.Layer1Defs
import Mathlib.Tactic
noncomputable section
namespace OG

private theorem pair_index {m : ℕ} {a b : Fin m} (hab : a < b)
    (h : ({a,b} : Finset (Fin m)).card = 2) : TP.index ⟨{a,b},h⟩ = ![a,b] := by
  symm
  apply Finset.orderEmbOfFin_unique h
  · intro i
    fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem L1.pair_minor {R : Type*} [CommRing R] {m : ℕ}
    (X : Matrix (Fin 2) (Fin m) R) {a b : Fin m} (h : a < b) :
    TP.maxMinor X {a,b} = X 0 a * X 1 b - X 0 b * X 1 a := by
  have hc : ({a,b} : Finset (Fin m)).card = 2 := by simp [h.ne]
  simp [TP.maxMinor_eq_old_body, hc, pair_index h hc, Matrix.det_fin_two]

private theorem triple_index {m : ℕ} {a b c : Fin m} (hab : a < b) (hbc : b < c)
    (h : ({a,b,c} : Finset (Fin m)).card = 3) : TP.index ⟨{a,b,c},h⟩ = ![a,b,c] := by
  symm
  apply Finset.orderEmbOfFin_unique h
  · intro i
    fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem L1.triple_minor {R : Type*} [CommRing R] {m : ℕ}
    (X : Matrix (Fin 3) (Fin m) R) {a b c : Fin m} (hab : a < b) (hbc : b < c) :
    TP.maxMinor X {a,b,c} =
      X 0 a * X 1 b * X 2 c - X 0 a * X 1 c * X 2 b -
      X 0 b * X 1 a * X 2 c + X 0 b * X 1 c * X 2 a +
      X 0 c * X 1 a * X 2 b - X 0 c * X 1 b * X 2 a := by
  have hc : ({a,b,c} : Finset (Fin m)).card = 3 := by simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  simp [TP.maxMinor_eq_old_body, hc, triple_index hab hbc hc, Matrix.det_fin_three]

theorem plucker_three_term_rank_two {R : Type*} [CommRing R] {m : ℕ}
    (X : Matrix (Fin 2) (Fin m) R) (a b c d : Fin m)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    TP.maxMinor X {a,b} * TP.maxMinor X {c,d} -
    TP.maxMinor X {a,c} * TP.maxMinor X {b,d} +
    TP.maxMinor X {a,d} * TP.maxMinor X {b,c} = 0 := by
  rw [L1.pair_minor X hab, L1.pair_minor X hcd, L1.pair_minor X (hab.trans hbc),
    L1.pair_minor X (hbc.trans hcd), L1.pair_minor X (hab.trans (hbc.trans hcd)), L1.pair_minor X hbc]
  ring
end OG
#print axioms OG.plucker_three_term_rank_two
