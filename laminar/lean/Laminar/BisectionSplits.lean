/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionDefs
import Laminar.CellInterior

noncomputable section
namespace Laminar
variable {n k : ℕ}

theorem splitWitness_neg (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    SplitWitness X C inh τ (-g) := by
  rcases hw with ⟨hs, hc, hz, ⟨a, ha, hp⟩, ⟨b, hb, hn⟩, hf⟩
  exact ⟨hs, hc, by simpa using hz, ⟨b, hb, by simpa⟩, ⟨a, ha, by simpa⟩,
    fun F hF y hy => neg_ne_zero.mpr (hf F hF y hy)⟩

theorem childPts_subset (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    childPts X C τ g ⊆ C := by
  exact Finset.union_subset (Finset.filter_subset _ _) hw.1

lemma child_hull_nonneg (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    ∀ y ∈ convexHull ℝ (X '' (childPts X C τ g : Set (Fin n))), 0 ≤ g y := by
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
  rintro _ ⟨a, ha, rfl⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · exact (Finset.mem_filter.mp ha).2.le
  · exact le_of_eq (hw.2.2.1 a ha).symm

theorem children_interiors_disjoint (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    Disjoint (interior (convexHull ℝ (X '' (childPts X C τ g : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (childPts X C τ (-g) : Set (Fin n))))) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  obtain ⟨a, _, ha⟩ := hw.2.2.2.1
  have hp := affine_pos_on_interior g (child_hull_nonneg X hw) ha hy
  have hn := child_hull_nonneg X (splitWitness_neg X hw) y (interior_subset hz)
  change 0 ≤ -g y at hn
  linarith

theorem reached_inherited_supporting (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hr : Reached X C inh) : ∀ F ∈ inh, SupportingIn X C F := by
  induction hr with
  | root => simp
  | @split C inh τ g hr hw ih =>
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · refine ⟨Finset.subset_union_right, hw.2.1, g, hw.2.2.1, ?_⟩
      intro c hc hct
      exact (Finset.mem_filter.mp ((Finset.mem_union.mp hc).resolve_right hct)).2
    · obtain ⟨hFinh, hsub⟩ := Finset.mem_filter.mp hF
      obtain ⟨_, hcard, f, hf, hpos⟩ := ih F hFinh
      exact ⟨hsub, hcard, f, hf, fun c hc hcf => hpos c (childPts_subset X hw hc) hcf⟩

theorem cellConfig_gp (X : Config n k) (hgp : GeneralPosition X) (C : Finset (Fin n)) (hC : C.card = k + 2) :
    GeneralPosition (cellConfig X C hC) := by
  classical
  intro s hs
  let e := C.orderEmbOfFin hC
  let t := s.map e.toEmbedding
  have ht : t.card ≤ k + 1 := by simpa [t] using hs
  let f : s ↪ t := ⟨fun a => ⟨e a, Finset.mem_map.mpr ⟨a, a.property, rfl⟩⟩,
    fun a b h => Subtype.ext (e.injective (congrArg (fun z : t => (z : Fin n)) h))⟩
  exact (hgp t ht).comp_embedding f
end Laminar
