/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma stacking_tile_subset (X : Config n k) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : ∀ t ∈ K, t ⊆ S := by
  induction h with
  | simplex hc => simpa
  | @stack S F K p h hp hb ih =>
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Finset.insert_subset_insert _ hb.1.1
    · exact (ih t ht).trans (Finset.subset_insert _ _)

lemma stacking_tile_card (X : Config n k) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : ∀ t ∈ K, t.card = k + 1 := by
  induction h with
  | simplex hc => simpa using hc
  | @stack S F K p h hp hb ih =>
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [Finset.card_insert_of_notMem (fun h => hp (hb.1.1 h)), hb.1.2.1]
    · exact ih t ht

lemma stacking_card_lower (X : Config n k) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : k + 1 ≤ S.card := by
  induction h with
  | simplex hc => omega
  | stack h hp hb ih => exact ih.trans (Finset.card_le_card (Finset.subset_insert _ _))

theorem stacking_card (X : Config n k) {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    K.card + k = S.card := by
  induction h with
  | simplex hc => simp [hc, Nat.add_comm]
  | @stack S F K p h hp hb ih =>
    have hnew : insert p F ∉ K := fun ht => hp (stacking_tile_subset X h _ ht (Finset.mem_insert_self _ _))
    rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem hp]
    omega

end Laminar
