/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenFill
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_certificate_laminar (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : SeparatorTiling X C inh T Sp) :
    ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint
      (interior (convexHull ℝ (X '' (A : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (B : Set (Fin n))))) := by
  induction ht with
  | leaf h => simp
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hB with hB | hB
    · exact ih₁ A hA B hB hne
    · exact (children_interiors_disjoint X hw).mono
        (interior_mono (labels_hull_mono X (separatorTiling_tile_subset X h₁ A hA)))
        (interior_mono (labels_hull_mono X (separatorTiling_tile_subset X h₂ B hB)))
    · exact (children_interiors_disjoint X hw).symm.mono
        (interior_mono (labels_hull_mono X (separatorTiling_tile_subset X h₂ A hA)))
        (interior_mono (labels_hull_mono X (separatorTiling_tile_subset X h₁ B hB)))
    · exact ih₂ A hA B hB hne

lemma frozen_stacking_interior_unique (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    {T U : Finset (Fin n)} (hT : T ∈ K) (hU : U ∈ K) {z : Fin k → ℝ}
    (hzT : z ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hzU : z ∈ interior (convexHull ℝ (X '' (U : Set (Fin n))))) : T = U := by
  obtain ⟨Sp, ht⟩ := frozen_stacking_certificate X hk hgp hK
  by_contra hn
  exact Set.disjoint_left.mp (frozen_certificate_laminar X ht T hT U hU hn) hzT hzU

lemma frozen_one_point_data (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)} {p : Fin n}
    (hK : Stacking X V K) (hV : V = Finset.univ.erase p) (hT : T ∈ K)
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    (∀ a, a ∉ V → ∃ U ∈ K, X a ∈ interior (convexHull ℝ (X '' (U : Set (Fin n))))) ∧
      interiorPts X V T = {p} ∧ ∀ U ∈ K, U ≠ T → interiorPts X V U = ∅ := by
  have outside (a : Fin n) (ha : a ∉ V) : a = p := by simpa [hV] using ha
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [outside a ha]
    exact ⟨T, hT, hp⟩
  · ext a
    simp only [interiorPts, hV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, not_not, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hp
  · intro U hU hne
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨_, haV, haI⟩ := Finset.mem_filter.mp ha
    rw [outside a haV] at haI
    exact hne (frozen_stacking_interior_unique X hk hgp hK hU hT haI hp)

theorem one_point_fill (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {V : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} {p : Fin n} {T : Finset (Fin n)} (hK : Stacking X V K)
    (hV : V = Finset.univ.erase p) (hT : T ∈ K) (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    ((∃ T' Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T' Sp ∧ Fills X Finset.univ T') ↔
        hullFacetCount X T ≤ k - 2) ∧
      ∀ T' Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T' Sp → Fills X Finset.univ T' →
        T' = insert (insert p T) (K.erase T) := by
  obtain ⟨hVall, hA, hother⟩ := frozen_one_point_data X hk hgp hK hV hT hp
  constructor
  · rw [stacked_interior_fill_iff X hk hgp hK hVall]
    constructor
    · exact fun hh => hh T hT (by rw [hA]; simp)
    · intro hb U hU hne
      by_cases he : U = T
      · simpa only [he] using hb
      · rw [hother U hU he] at hne
        exact (Finset.not_nonempty_empty hne).elim
  · intro T' Sp ht hf
    rw [stacked_interior_fill_tiles X hk hgp hK hVall ht hf]
    ext C
    constructor
    · intro hC
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hC
      by_cases he : U = T
      · subst U; simp [hA]
      · rw [hother U hU he, Finset.union_empty]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hU⟩)
    · intro hC
      rcases Finset.mem_insert.mp hC with he | hC
      · refine Finset.mem_image.mpr ⟨T, hT, ?_⟩
        simpa only [hA, Finset.union_singleton] using he.symm
      · obtain ⟨hne, hCK⟩ := Finset.mem_erase.mp hC
        exact Finset.mem_image.mpr ⟨C, hCK, by rw [hother C hCK hne, Finset.union_empty]⟩

theorem one_point_piece_splits (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {V : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} {p : Fin n} {T : Finset (Fin n)} (hK : Stacking X V K)
    (hV : V = Finset.univ.erase p) (hT : T ∈ K) (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {inh : Finset (Finset (Fin n))} (hpc : Piece X (insert p T) inh) :
    {τ : Finset (Fin n) | AdmissibleSplit X (insert p T) inh τ}.ncard = (hullFacetCount X T).choose (k - 1) ∧
      ∀ τ : Finset (Fin n), AdmissibleSplit X (insert p T) inh τ → p ∈ τ := by
  obtain ⟨hVall, hA, _⟩ := frozen_one_point_data X hk hgp hK hV hT hp
  have hpc' : Piece X (T ∪ interiorPts X V T) inh := by simpa only [hA, Finset.union_singleton] using hpc
  have hi := stacked_interior_piece_inh X hk hgp hK hVall hT hpc'
  have htc := stacking_tile_card X hK T hT
  have hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k := fun F hF => ⟨(hi F).mp hF |>.1, (hi F).mp hF |>.2.1⟩
  have hsum := frozen_facet_partition X htc hi
  constructor
  · rw [simplex_point_admissible_card X (by omega) hgp htc hp hinh]
    congr 1
    omega
  · intro τ hτ
    obtain ⟨x, hx, y, hy, hxy, rfl, _⟩ := (simplex_point_admissible_iff X (by omega) hgp htc hp hinh τ).mp hτ
    exact Finset.mem_insert_self _ _

end Laminar
