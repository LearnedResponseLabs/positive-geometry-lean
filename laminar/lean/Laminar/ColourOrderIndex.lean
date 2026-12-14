/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourOrder

noncomputable section
namespace Laminar

lemma colour_pair_getElem_sublist {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    [l[i], l[j]].Sublist l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < l.length := by simpa using hj
        have hs : [l[j]].Sublist l := List.singleton_sublist.mpr (by simp)
        simpa using hs.cons_cons a
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hi' : i < l.length := by simpa using hi
        have hj' : j < l.length := by simpa using hj
        simpa using (ih hi' hj' (by omega)).cons a

lemma colour_triple_getElem_sublist {α : Type*} (l : List α) {i j k : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length)
    (hij : i < j) (hjk : j < k) : [l[i], l[j], l[k]].Sublist l := by
  induction l generalizing i j k with
  | nil => simp at hk
  | cons a l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          have hj' : j < l.length := by simpa using hj
          have hk' : k < l.length := by simpa using hk
          simpa using (colour_pair_getElem_sublist l hj' hk' (by omega)).cons_cons a
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          have hi' : i < l.length := by simpa using hi
          have hj' : j < l.length := by simpa using hj
          have hk' : k < l.length := by simpa using hk
          simpa using (ih hi' hj' hk' (by omega) (by omega)).cons a

lemma ColourConvex.getElem {α : Type*} {P : α → Prop} {l : List α}
    (h : ColourConvex P l) {i j k : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length)
    (hij : i ≤ j) (hjk : j ≤ k) (hPi : P l[i]) (hPk : P l[k]) : P l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact hPi
  rcases eq_or_lt_of_le hjk with rfl | hjk
  · exact hPk
  exact h _ _ _ (colour_triple_getElem_sublist l hi hj hk hij hjk) hPi hPk

end Laminar
