/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCapAll
import Laminar.FrozenNecessity
noncomputable section
open Classical
namespace Laminar
variable {m n k : ℕ}

lemma frozen_map_edge (X : Config n k) (e : Fin m ↪ Fin n) (C : Finset (Fin m)) (a b : Fin m) :
    CoreEdge X (C.map e) (e a) (e b) ↔ CoreEdge (fun i => X (e i)) C a b := by
  simp [CoreEdge, Finset.mem_map]

lemma frozen_no_separator_map (X : Config n k) (e : Fin m ↪ Fin n) (C : Finset (Fin m))
    (hsep : ∀ τ, ¬ SeparatingIn (fun i => X (e i)) C τ) :
    ∀ τ, ¬ SeparatingIn X (C.map e) τ := by
  intro τ hs
  have hsub : τ ⊆ Finset.univ.map e := hs.1.trans (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have hmap := frozen_map_pull e hsub
  apply hsep (frozenPull e τ)
  apply (frozen_map_separating X e C (frozenPull e τ)).mp
  rwa [hmap]

theorem frozen_tile_iff {m : ℕ} (C : Config m k) (hk : 3 ≤ k) (hm : k + 1 < m) (hgp : GeneralPosition C) :
    (∃ (n : ℕ) (X : Config n k) (e : Fin m ↪ Fin n) (T Sp : Finset (Finset (Fin n))),
        GeneralPosition X ∧ (∀ i, X (e i) = C i) ∧ Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T ∧
          Finset.univ.map e ∈ T) ↔
      ∀ τ : Finset (Fin m), ¬ SeparatingIn C Finset.univ τ := by
  constructor
  · rintro ⟨n,X,e,T,Sp,hgpX,he,ht,hf,hmem⟩
    exact frozen_tile_necessity C X hk e hgpX he ht hf hmem
  · intro hsep
    let todo := Finset.univ.filter fun F : Finset (Fin m) => SupportingIn C Finset.univ F
    obtain ⟨n,X,e,caps,hgpX,he,hcap,hcover,_⟩ := frozen_cap_finite todo.card C
      (by omega) hgp (by omega) Finset.univ ∅ todo Capping.core (le_refl _) (by
        intro F hF
        exact ⟨(Finset.mem_filter.mp hF).2,Finset.subset_univ _⟩)
    have heq : (fun i => X (e i)) = C := funext he
    have hnosep : ∀ τ, ¬ SeparatingIn X (Finset.univ.map e) τ := by
      apply frozen_no_separator_map X e Finset.univ
      simpa only [heq] using hsep
    have hedge : ∀ a b, CoreEdge X (Finset.univ.map e) a b → ∃ t ∈ caps, a ∈ t ∧ b ∈ t := by
      intro a b hab
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hab.1
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hab.2.1
      have hij : CoreEdge C Finset.univ i j := by
        simpa only [heq] using (frozen_map_edge X e Finset.univ i j).mp hab
      obtain ⟨F,hF,hi,hj⟩ := frozen_edge_in_facet C (by omega) hgp (by simpa using (le_of_lt hm)) hij
      obtain ⟨t,ht,hsub⟩ := hcover F (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩)
      exact ⟨t,ht,hsub (Finset.mem_map.mpr ⟨i,hi,rfl⟩),hsub (Finset.mem_map.mpr ⟨j,hj,rfl⟩)⟩
    obtain ⟨Sp,ht,hf⟩ := capping_fill X hk hgpX hcap hnosep hedge
    exact ⟨n,X,e,insert (Finset.univ.map e) caps,Sp,hgpX,he,ht,hf,Finset.mem_insert_self _ _⟩

end Laminar
