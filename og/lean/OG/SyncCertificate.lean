/- SPDX-License-Identifier: Apache-2.0 -/
import OG.PivotCompare
import OG.PivotDecompose
set_option backward.isDefEq.respectTransparency false
namespace OG
open L1

theorem sync_certificate {N : ℕ} (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i) :
    SyncCertificate s t i := by
  classical
  by_cases he : fPivotP t i = fPivotP s i
  · exact Or.inl he
  obtain ⟨D⟩ := coverPair_exists s t hst
  have hd := D.pivots_difference i hs ht
  have hp (M : Matching N) (hM : liftable M i) : i ∈ fPivotP M i := by
    rw [pivotP_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(next_ne i).symm,self_mem_necklace M i⟩)
  have hq (M : Matching N) : next i ∉ fPivotP M i := by
    rw [pivotP_eq]
    simp [Ne.symm (M.noFixed (next i))]
  obtain ⟨K,x,y,hiK,hqK,hxK,hyK,hix,hiy,hqx,hqy,hxy,hPt,hPs,hxt,hxs,hys,hyt⟩ :=
    one_difference_decompose (fPivotP t i) (fPivotP s i) i (next i)
      ((forced_pivot_basis t i ht).1.trans (forced_pivot_basis s i hs).1.symm)
      he (hp t ht) (hp s hs) (hq t) (hq s) hd.1
  have hK : K.card + 2 = N := by
    have hh := (forced_pivot_basis t i ht).1
    rw [hPt,Finset.card_insert_of_notMem (by simp [hix,hiK]),Finset.card_insert_of_notMem hxK] at hh
    omega
  exact Or.inr ⟨K,x,y,hK,(next_ne i).symm,hix,hiy,hqx,hqy,hxy,hiK,hqK,hxK,hyK,hPt,hPs,
    pivot_residual_nonbasis t i ht K x y hiK hqK hxK hyK hix.symm hqx.symm hiy.symm hqy.symm hxy
      hPt hyt (hd.2 x hxt hxs y hys hyt)⟩

end OG
#print axioms OG.sync_certificate
