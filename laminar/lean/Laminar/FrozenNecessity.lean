/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCapping
noncomputable section
namespace Laminar
variable {m n k : ℕ}

lemma frozen_tile_necessity (C : Config m k) (X : Config n k) (hk : 3 ≤ k)
    (e : Fin m ↪ Fin n) {T Sp : Finset (Finset (Fin n))}
    (hgp : GeneralPosition X) (he : ∀ i, X (e i) = C i)
    (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T)
    (hmem : Finset.univ.map e ∈ T) : ∀ τ, ¬ SeparatingIn C Finset.univ τ := by
  obtain ⟨inh, hp⟩ := (fill_tiles_eq_pieces X hk hgp ht hf (Finset.univ.map e)).mp hmem
  intro τ hs
  apply hp.2 (τ.map e)
  apply (frozen_map_separating X e Finset.univ τ).mpr
  have heq : (fun i => X (e i)) = C := funext he
  rwa [heq]

end Laminar
