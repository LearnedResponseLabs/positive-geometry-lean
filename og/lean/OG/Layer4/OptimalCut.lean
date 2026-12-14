/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.WeightedCut
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma unique_cut_minimum {N : ℕ} (G : BGraph N) (Fstar : Finset (Fin G.edgeCount))
    (a b : Fin G.vertexCount) (hab : a ≠ b) (P : Fin G.vertexCount → ℤ)
    (W : Fin G.edgeCount → ℕ) (d : ℕ) (ha : P a=0) (hb : P b=d)
    (hcost : ∑ e ∈ Fstar, W e=d) (hpos : ∀ e, 0 < W e)
    (hlip : ∀ e, potentialJump (P (G.ends e).1) (P (G.ends e).2) ≤ W e)
    (hstrict : ∀ e, e ∉ Fstar → potentialJump (P (G.ends e).1) (P (G.ends e).2) < W e)
    (F : Finset (Fin G.edgeCount)) (hodd : oddVertices G F={a,b}) (hne : F ≠ Fstar) :
    ∑ e ∈ Fstar, W e < ∑ e ∈ F, W e := by
  have hlo := potential_cut_bound G F a b hab hodd P d ha hb
  by_cases hsub : F ⊆ Fstar
  · have hnsub : ¬ Fstar ⊆ F := fun hh => hne (Finset.Subset.antisymm hsub hh)
    obtain ⟨e,he,hen⟩ := Finset.not_subset.mp hnsub
    have hlt := Finset.sum_lt_sum_of_subset hsub he hen (hpos e) (fun j hj hnj => Nat.zero_le (W j))
    have hle := Finset.sum_le_sum (fun e he => hlip e) (s := F)
    omega
  · obtain ⟨e,he,hen⟩ := Finset.not_subset.mp hsub
    have hlt := Finset.sum_lt_sum (fun e he => hlip e) ⟨e,he,hstrict e hen⟩
    omega

end OG.L4
