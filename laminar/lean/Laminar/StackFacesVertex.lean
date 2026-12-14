/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesFacets

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_vertex_expose (X : Config n k) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) (hc : X v ∉ convexHull ℝ (X '' (↑(S.erase v) : Set (Fin n)))) :
    HullFaceIn X S {v} := by
  classical
  obtain ⟨l, u, hlu, hlS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (((S.erase v).finite_toSet.image X).isCompact_convexHull ℝ).isClosed hc
  let g := l.toLinearMap.toAffineMap - AffineMap.const ℝ (Fin k → ℝ) (l (X v))
  refine ⟨Finset.singleton_subset_iff.mpr hv, g, ?_, ?_⟩
  · intro a ha
    have he := Finset.mem_singleton.mp ha
    subst a
    exact sub_self _
  · intro a ha hn
    have hav : a ≠ v := by simpa using hn
    have hla := hlS (X a) (subset_convexHull ℝ _ ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩, rfl⟩)
    change 0 < l (X a) - l (X v)
    linarith

/-- A vertex and another label can be separated by a supporting facet through the vertex. -/
lemma stackFaces_facet_omit (X : Config n k) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    (hS : k + 1 ≤ S.card) {v w : Fin n} (hv : v ∈ S) (hw : w ∈ S) (hwv : w ≠ v)
    (hcv : X v ∉ convexHull ℝ (X '' (↑(S.erase v) : Set (Fin n)))) :
    ∃ F : Finset (Fin n), SupportingIn X S F ∧ v ∈ F ∧ w ∉ F := by
  classical
  obtain ⟨_, g, hgz, hgpS⟩ := stackFaces_vertex_expose X hv hcv
  have hgv : g (X v) = 0 := hgz v (by simp)
  have hgw : 0 < g (X w) := hgpS w hw (by simpa using hwv)
  have hgnz : g ≠ 0 := by intro he; simpa [he] using hgw
  have hn : ∀ a ∈ S, 0 ≤ g (X a) := by
    intro a ha
    by_cases hav : a = v
    · simpa [hav, hgv]
    · exact (hgpS a ha (by simpa using hav)).le
  let y := (2 : ℝ) • X v + (-1 : ℝ) • X w
  have hgy : g y < 0 := by
    rw [show y = (2 : ℝ) • X v + (-1 : ℝ) • X w from rfl,
      affine_combo g _ _ _ _ (by norm_num), hgv]
    linarith
  obtain ⟨F, f, hFS, hFc, hfz, hfp, hgF, hfy⟩ := stackFaces_supporting_form X hgp S hS g hgnz hn y
  have hvF := hgF v hv hgv
  refine ⟨F, ⟨hFS, hFc, f, hfz, hfp⟩, hvF, ?_⟩
  intro hwF
  have hfyz : f y = 0 := by
    rw [show y = (2 : ℝ) • X v + (-1 : ℝ) • X w from rfl,
      affine_combo f _ _ _ _ (by norm_num), hfz v hvF, hfz w hwF]
    ring
  linarith

end Laminar
