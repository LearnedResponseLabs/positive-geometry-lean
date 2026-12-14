/- SPDX-License-Identifier: Apache-2.0
   Generated exhaustive case proof; the kernel checks every case. -/
import OG.Defs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem catalogue_complete_1 (p : Matching 1) : p.encode ∈ Raw.matchings 1 := by
  have bound : (p.partner (⟨0, by decide⟩ : Fin 2)).val < 2 := (p.partner (⟨0, by decide⟩ : Fin 2)).isLt
  have nf : (p.partner (⟨0, by decide⟩ : Fin 2)).val ≠ 0 := by
    intro h; exact p.noFixed (⟨0, by decide⟩ : Fin 2) (Fin.ext h)
  have cases : (p.partner (⟨0, by decide⟩ : Fin 2)).val = 1 := by omega
  have h0 : p.partner (⟨0, by decide⟩ : Fin 2) = (⟨1, by decide⟩ : Fin 2) := Fin.ext cases
  have h1 : p.partner (⟨1, by decide⟩ : Fin 2) = (⟨0, by decide⟩ : Fin 2) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 2)
  have hp : p.encode = [1, 0] := by
    change [(p.partner (⟨0, by decide⟩ : Fin 2)).val, (p.partner (⟨1, by decide⟩ : Fin 2)).val] = [1, 0]
    rw [h0, h1]
  rw [hp]
  decide +kernel
end OG
#print axioms OG.catalogue_complete_1
