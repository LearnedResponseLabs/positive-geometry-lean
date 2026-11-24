/- SPDX-License-Identifier: Apache-2.0
L1 matrix consumers. No spectral selection or calibrated-plane premise. -/
import PG.LinearAlgebra.Layer2
import CyclicPoint.Layer2Symmetry
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer2
variable {n r k : ℕ}

lemma bases_nonempty (h : r ≤ n) : Nonempty (Bases n r) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin n)) (by simpa using h)
  exact ⟨⟨s, hs⟩⟩

lemma weightedSkew (s : Fin n → ℝ) : (weightedSign s).transpose = -weightedSign s := by
  simp [weightedSign, Matrix.transpose_mul, Layer1.signSkew, Matrix.mul_assoc]

lemma exchange_ne (I J : Bases n r) (h : Layer1.exchange I J) : I ≠ J := by
  intro he
  subst J
  simp [Layer1.exchange] at h

lemma connected_of_exchange (H : Matrix (Bases n r) (Bases n r) ℝ)
    (hr : 0 < r) (hrn : r < n)
    (he : ∀ I J, Layer1.exchange I J → 0 < H I J) : Connected H := by
  intro I J
  exact Relation.ReflTransGen.mono (r:=Layer1.exchange) (p:=adjacency H)
    (fun A B h => ⟨exchange_ne A B h, he A B h⟩) I J
    (Layer1.exchangeConnected hr hrn I J)

theorem evenCompoundPerron (he : Even r) (hr : 0 < r) (hrn : r < n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (L : ℝ) (v : Bases n r → ℝ), RayleighMaximum (Layer1.compound (r:=r) (weightedSign s)) L ∧
      Positive v ∧ normSq v = 1 ∧ Eigen (Layer1.compound (weightedSign s)) L v ∧
      (∀ w, Eigen (Layer1.compound (weightedSign s)) L w ↔ ∃ c : ℝ, w = c • v) := by
  letI := bases_nonempty hrn.le
  have hsym : (Layer1.compound (r:=r) (weightedSign s)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro I J
    exact Layer1.evenSymmetric _ (weightedSkew s) he J I
  have hn : Nonnegative (Layer1.compound (r:=r) (weightedSign s)) := by
    intro I J
    rw [weightedSign, Layer1.diagonalScaling]
    exact mul_nonneg (mul_nonneg (Layer1.scalePositive s hs I).le
      (Layer1.scalePositive s hs J).le) (Layer1.evenNonnegative he I J)
  have hc : Connected (Layer1.compound (r:=r) (weightedSign s)) := by
    apply connected_of_exchange _ hr hrn
    intro I J h
    rw [weightedSign, Layer1.diagonalScaling]
    exact mul_pos (mul_pos (Layer1.scalePositive s hs I)
      (Layer1.scalePositive s hs J)) (Layer1.strictEdge he hr I J h)
  obtain ⟨L, v, hL, hv, hvn, hev, hline, _⟩ := symmetricPerron _ hsym hn hc
  exact ⟨L, v, hL, hv, hvn, hev, hline⟩

theorem oddContractedPerron (hk : Even k) (hkn : k+1 < n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (L : ℝ) (v : Bases n (k+1) → ℝ), RayleighMaximum (Layer1.contracted (k:=k) (weightedSign s) s) L ∧
      Positive v ∧ normSq v = 1 ∧ Eigen (Layer1.contracted (weightedSign s) s) L v ∧
      (∀ w, Eigen (Layer1.contracted (weightedSign s) s) L w ↔ ∃ c : ℝ, w = c • v) := by
  letI := bases_nonempty hkn.le
  have hc : Connected (Layer1.contracted (k:=k) (weightedSign s) s) := by
    apply connected_of_exchange _ (Nat.succ_pos k) hkn
    exact Layer1.oddStrictEdge hk s hs
  obtain ⟨L, v, hL, hv, hvn, hev, hline, _⟩ := symmetricPerron _
    (oddContractedSymmetric _ (weightedSkew s) hk s) (Layer1.oddNonnegative hk s hs) hc
  exact ⟨L, v, hL, hv, hvn, hev, hline⟩
end CyclicPoint.Layer2
