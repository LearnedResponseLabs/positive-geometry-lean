/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowPath
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma chain_parity {α : Type*} [DecidableEq α] (v : ℕ → α) (n : ℕ) (x : α) :
    (∑ i ∈ Finset.range n, ((if v i=x then 1 else 0)+(if v (i+1)=x then 1 else 0)))%2 =
      ((if v 0=x then 1 else 0)+(if v n=x then 1 else 0))%2 := by
  induction n with
  | zero => simp; split_ifs <;> decide
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih]
    split_ifs <;> omega

lemma row_degree_parity {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (v : Fin (stGraph N).vertexCount) :
    (∑ e ∈ rowEdges hN r, ((if ((stGraph N).ends e).1=v then 1 else 0)+
      (if ((stGraph N).ends e).2=v then 1 else 0)))%2 =
      ((if gridV N r.k (mu N r.k)=v then 1 else 0)+(if gridV N r.l (mu N r.l)=v then 1 else 0))%2 := by
  rw [sum_rowEdges hN r]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [moveEdge_ends,pathMove,moveE,moveS,moveEndP,moveEndC,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if gridV N (r.k+i) (rowLevel r)=v then 1 else 0)+(if gridV N (r.k+i+1) (rowLevel r)=v then 1 else 0)) (r.l-r.k)]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if gridV N r.k (rowLevel r+i)=v then 1 else 0)+(if gridV N r.k (rowLevel r+i+1)=v then 1 else 0)) (mu N r.k-rowLevel r)]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if gridV N r.l (rowLevel r+i)=v then 1 else 0)+(if gridV N r.l (rowLevel r+i+1)=v then 1 else 0)) (mu N r.l-rowLevel r)]
  have hH := chain_parity (fun i => gridV N (r.k+i) (rowLevel r)) (r.l-r.k) v
  have hK := chain_parity (fun i => gridV N r.k (rowLevel r+i)) (mu N r.k-rowLevel r) v
  have hL := chain_parity (fun i => gridV N r.l (rowLevel r+i)) (mu N r.l-rowLevel r) v
  have hk : r.k+(r.l-r.k)=r.l := by have := r.hkl; omega
  have hcK : rowLevel r+(mu N r.k-rowLevel r)=mu N r.k := by have := (row_level_bounds r).1; unfold rowLevel; omega
  have hcL : rowLevel r+(mu N r.l-rowLevel r)=mu N r.l := by have := (row_level_bounds r).2.1; unfold rowLevel; omega
  simp only [Nat.add_zero,hk,hcK,hcL,Nat.add_assoc] at hH hK hL
  simp only [← Nat.add_assoc] at hH hK hL
  split_ifs at hH hK hL ⊢ <;> omega

lemma rowEdges_odd {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) :
    oddVertices (stGraph N) (rowEdges hN r)={gridV N r.k (mu N r.k),gridV N r.l (mu N r.l)} := by
  have hab : gridV N r.k (mu N r.k) ≠ gridV N r.l (mu N r.l) := by
    intro he
    have hi := gridV_injective N r.k (mu N r.k) r.l (mu N r.l) r.hk (by have := r.hkl; have := r.hl; omega)
      (le_refl _) (by have := r.hk; have := r.hkl; omega) r.hl (le_refl _) he
    have := r.hkl
    omega
  ext v
  simp only [oddVertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  rw [row_degree_parity hN r v]
  by_cases ha : gridV N r.k (mu N r.k)=v <;> by_cases hb : gridV N r.l (mu N r.l)=v <;> simp_all [eq_comm]

end OG.L4
