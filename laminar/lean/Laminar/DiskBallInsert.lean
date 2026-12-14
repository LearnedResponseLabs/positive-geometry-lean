/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallPlane

/-! # Laminar, layer 6 (batch 3): inserting a vertex into a parabola polygon

If `A, B` are the ends of a side of the polygon with corners on the parabola at the parameters `V` (every other
corner is on its left), and a new parameter `s` lies on its right, then the hull of the corners with `s` is the old
hull together with the triangle `A, s, B`. The proof finds, for every point `y` of the old hull, the point where the
segment from `y` to the new corner crosses the side. -/

noncomputable section
namespace Laminar

/-- The undirected chord function. -/
def chordl (A B : ℝ) (z : Pl) : ℝ := z 1 - (A + B) * z 0 + A * B

/-- The two crossing numbers of the point `y` against the corner `u`. -/
def cross1 (A B : ℝ) (u y : Pl) : ℝ := chordl A B y * (u 0 - A) - chordl A B u * (y 0 - A)
def cross2 (A B : ℝ) (u y : Pl) : ℝ := chordl A B y * (B - u 0) - chordl A B u * (B - y 0)

lemma chordL_eq_mul (A B : ℝ) (z : Pl) : chordL A B z = (B - A) * chordl A B z := rfl

lemma cross1_eq (A B : ℝ) (u : Pl) :
    cross1 A B u = aff (-((A + B) * (u 0 - A)) - chordl A B u) (u 0 - A) (A * B * (u 0 - A) + chordl A B u * A) := by
  ext y; simp only [cross1, chordl, aff]; ring

lemma cross2_eq (A B : ℝ) (u : Pl) :
    cross2 A B u = aff (-((A + B) * (B - u 0)) + chordl A B u) (B - u 0) (A * B * (B - u 0) - chordl A B u * B) := by
  ext y; simp only [cross2, chordl, aff]; ring

lemma crossing_identity (A B : ℝ) (y u : Pl) :
    (- chordL A B u) • y + (chordL A B y) • u = cross2 A B u y • parab A + cross1 A B u y • parab B := by
  apply pl_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parab_zero, chordL, cross1, cross2, chordl]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parab_one, chordL, cross1, cross2, chordl]; ring

lemma cross_sum (A B : ℝ) (u y : Pl) :
    cross1 A B u y + cross2 A B u y = chordL A B y - chordL A B u := by
  simp only [cross1, cross2, chordL, chordl]; ring

lemma cross1_parab (A B s v : ℝ) : cross1 A B (parab s) (parab v) = omg A s v := by
  simp only [cross1, chordl, parab_zero, parab_one, omg]; ring

lemma cross2_parab (A B s v : ℝ) : cross2 A B (parab s) (parab v) = omg s B v := by
  simp only [cross2, chordl, parab_zero, parab_one, omg]; ring

/-- **Inserting a vertex.** -/
theorem hull_insert_sub {V : Set ℝ} {A B s : ℝ} (hA : A ∈ V) (hB : B ∈ V)
    (h1 : ∀ v ∈ V, 0 ≤ omg A B v) (h2 : omg A B s < 0)
    (h3 : ∀ v ∈ V, 0 ≤ omg A s v) (h4 : ∀ v ∈ V, 0 ≤ omg s B v) :
    convexHull ℝ (parab '' insert s V) ⊆
      convexHull ℝ (parab '' V) ∪ convexHull ℝ {parab A, parab s, parab B} := by
  have hne : (parab '' V).Nonempty := ⟨parab A, A, hA, rfl⟩
  rw [Set.image_insert_eq, convexHull_insert hne]
  intro z hz
  obtain ⟨u, hu, y, hy, hzs⟩ := mem_convexJoin.mp hz
  rw [Set.mem_singleton_iff] at hu
  subst hu
  set P := convexHull ℝ (parab '' V) with hP
  set M := convexHull ℝ {parab A, parab s, parab B} with hM
  have hpA : parab A ∈ P := subset_convexHull ℝ _ ⟨A, hA, rfl⟩
  have hpB : parab B ∈ P := subset_convexHull ℝ _ ⟨B, hB, rfl⟩
  have hMs : parab s ∈ M := subset_convexHull ℝ _ (by simp)
  have hMA : parab A ∈ M := subset_convexHull ℝ _ (by simp)
  have hMB : parab B ∈ M := subset_convexHull ℝ _ (by simp)
  have hS : P ⊆ {y : Pl | 0 ≤ chordL A B y} ∩ ({y : Pl | 0 ≤ cross1 A B (parab s) y} ∩
      {y : Pl | 0 ≤ cross2 A B (parab s) y}) := by
    apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨by simpa using h1 v hv, by rw [Set.mem_setOf_eq, cross1_parab]; exact h3 v hv,
        by rw [Set.mem_setOf_eq, cross2_parab]; exact h4 v hv⟩
    · have c2 : Convex ℝ {y : Pl | 0 ≤ cross1 A B (parab s) y} := by
        rw [cross1_eq]; exact convex_aff_nonneg _ _ _
      have c3 : Convex ℝ {y : Pl | 0 ≤ cross2 A B (parab s) y} := by
        rw [cross2_eq]; exact convex_aff_nonneg _ _ _
      exact (convex_chordL_nonneg A B).inter (c2.inter c3)
  obtain ⟨ha, hn1, hn2⟩ := hS hy
  simp only [Set.mem_setOf_eq] at ha hn1 hn2
  set a := chordL A B y with hadef
  set b := - chordL A B (parab s) with hbdef
  have hb : 0 < b := by rw [hbdef, chordL_parab]; linarith
  have hab : 0 < a + b := by linarith
  have hsum : cross1 A B (parab s) y + cross2 A B (parab s) y = a + b := by
    rw [cross_sum]; simp only [hadef, hbdef]; ring
  have hid := crossing_identity A B y (parab s)
  -- the crossing point
  set w : Pl := (b / (a + b)) • y + (a / (a + b)) • parab s with hw
  have hw1 : w ∈ segment ℝ y (parab s) :=
    ⟨b / (a + b), a / (a + b), by positivity, by positivity,
      by rw [← add_div, add_comm b a, div_self hab.ne'], rfl⟩
  have hid' : b • y + a • parab s = cross2 A B (parab s) y • parab A + cross1 A B (parab s) y • parab B := hid
  have hw2 : w ∈ segment ℝ (parab A) (parab B) := by
    refine ⟨cross2 A B (parab s) y / (a + b), cross1 A B (parab s) y / (a + b), by positivity, by positivity,
      by rw [← add_div, add_comm, hsum, div_self hab.ne'], ?_⟩
    have : w = (1 / (a + b)) • (b • y + a • parab s) := by
      rw [hw, smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [this, hid', smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hwP : w ∈ P := (convex_convexHull ℝ _).segment_subset hpA hpB hw2
  have hwM : w ∈ M := (convex_convexHull ℝ _).segment_subset hMA hMB hw2
  have hz' : z ∈ segment ℝ y (parab s) := by rwa [segment_symm] at hzs
  rcases segment_split hw1 hz' with h | h
  · left; exact (convex_convexHull ℝ _).segment_subset hy hwP h
  · right; exact (convex_convexHull ℝ _).segment_subset hwM hMs h

theorem hull_insert_eq {V : Set ℝ} {A B s : ℝ} (hA : A ∈ V) (hB : B ∈ V)
    (h1 : ∀ v ∈ V, 0 ≤ omg A B v) (h2 : omg A B s < 0)
    (h3 : ∀ v ∈ V, 0 ≤ omg A s v) (h4 : ∀ v ∈ V, 0 ≤ omg s B v) :
    convexHull ℝ (parab '' insert s V) =
      convexHull ℝ (parab '' V) ∪ convexHull ℝ {parab A, parab s, parab B} := by
  apply Set.Subset.antisymm (hull_insert_sub hA hB h1 h2 h3 h4)
  apply Set.union_subset
  · exact convexHull_mono (Set.image_mono (Set.subset_insert _ _))
  · apply convexHull_mono
    rintro _ (rfl | rfl | rfl)
    · exact ⟨A, Set.mem_insert_of_mem _ hA, rfl⟩
    · exact ⟨s, Set.mem_insert _ _, rfl⟩
    · exact ⟨B, Set.mem_insert_of_mem _ hB, rfl⟩

end Laminar
