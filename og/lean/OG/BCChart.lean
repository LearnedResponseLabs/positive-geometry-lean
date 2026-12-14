/- SPDX-License-Identifier: Apache-2.0 -/
import OG.SyncCertificate
import OG.ChartAlgebra
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem pivotQ_from_P {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    fPivotQ t i = insert (next i) ((fPivotP t i).erase i) := by
  have hn := necklace_liftable t i hi
  have hbi : t.partner (next i) ≠ i := by
    intro h
    have hh := congrArg t.partner h
    rw [t.involutive] at hh
    exact liftable_not_paired t i hi hh.symm
  have hiq := next_ne i
  rw [pivotP_eq,pivotQ_eq]
  ext z
  simp only [Finset.mem_insert,Finset.mem_erase]
  grind
end OG.L1

namespace OG
open L1
/-- This identity concerns matrices whose nonbasis minors vanish. -/
theorem bc_chart_i {R : Type*} [CommRing R] {N : ℕ}
    (X : Matrix (Fin N) (Fin (2*N)) R) (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i)
    (hvan : ∀ I : Finset (Fin (2*N)), ¬ IsBasis (exchange t i) I → TP.maxMinor X I = 0) :
    TP.maxMinor X (fPivotQ t i) * TP.maxMinor X (fPivotP s i) =
      TP.maxMinor X (fPivotP t i) * TP.maxMinor X (fPivotQ s i) := by
  rcases sync_certificate s t i hst hs ht with he | hc
  · rw [pivotQ_from_P t i ht,pivotQ_from_P s i hs,he,mul_comm]
  obtain ⟨K,x,y,hK,hiq,hix,hiy,hqx,hqy,hxy,hiK,hqK,hxK,hyK,hPt,hPs,hzero⟩ := hc
  rw [pivotQ_from_P t i ht,pivotQ_from_P s i hs,hPt,hPs]
  have htx : (insert i (insert x K)).erase i = insert x K := by
    rw [Finset.erase_insert (by simp [hix,hiK])]
  have hsy : (insert i (insert y K)).erase i = insert y K := by
    rw [Finset.erase_insert (by simp [hiy,hiK])]
  rw [htx,hsy]
  apply adjacent_plucker_cancel X K i x y hK hiK hqK hxK hyK hix hiy hqx hqy hxy
  exact hzero.imp (hvan _) (hvan _)
end OG
#print axioms OG.bc_chart_i
