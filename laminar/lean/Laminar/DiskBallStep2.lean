/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep
import Laminar.DiskIntersection

/-! # Laminar, layer 6 (batch 3): one stacking step, the new stage

Given the invariant of a stage `K₀`, a label `p` stacked on a facet `F = {u, a, b}`, builds the invariant of the new stage:
the new edges `pa, pb` of mixed colour go to two new corners of the parabola, between the corners of `ua` and `ub`. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The data of a stacking step. -/
structure StepHyp (X : Config n 3) (c : Fin n → Bool) (Kf : Finset (Finset (Fin n)))
    (S F : Finset (Fin n)) (K₀ : Finset (Finset (Fin n))) (p u a b : Fin n)
    (τ : Finset (Fin n) → ℝ) (Φ : (Fin 3 → ℝ) → Pl) : Prop where
  roles : Roles c p u a b
  hKf : Stacking X Finset.univ Kf
  hb : Balanced Kf c
  h : TetStack S K₀
  hp : p ∉ S
  hF : F.card = 3
  hu : ∃! T, T ∈ K₀ ∧ F ⊆ T
  hFF : F = {u, a, b}
  hsub : insert (insert p F) K₀ ⊆ Kf
  inv : DiskInv X c K₀ τ Φ
  hAm : ({u, a} : Finset (Fin n)) ∈ mixedEdges K₀ c
  hBm : ({u, b} : Finset (Fin n)) ∈ mixedEdges K₀ c
  hside : IsSide (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b})
  hall : ∀ e ∈ mixedEdges K₀ c, e ⊆ F → e = {u, a} ∨ e = {u, b}

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ)
include H

lemma hT : insert p F = roleTile p u a b := by rw [H.hFF]; rfl

lemma old_no_p {U : Finset (Fin n)} (hU : U ∈ K₀) : p ∉ U := fun hpU => H.hp (H.h.tile_subset U hU hpU)

lemma edge_no_p {e : Finset (Fin n)} (he : e ∈ mixedEdges K₀ c) : p ∉ e := by
  obtain ⟨-, ⟨U, hU, heU⟩, -⟩ := he
  exact fun hpe => H.old_no_p hU (heU hpe)

lemma hE : mixedEdges (insert (insert p F) K₀) c =
    insert {p, a} (insert {p, b} (mixedEdges K₀ c)) := by
  have hU : ∃ U ∈ K₀, ({u, a, b} : Finset (Fin n)) ⊆ U := by
    obtain ⟨U, hU, _⟩ := H.hu
    exact ⟨U, hU.1, H.hFF ▸ hU.2⟩
  have := disk_mixed_stack H.h H.hp hU (c := c) (u := u) (a := a) (b := b)
    H.roles.cpu (by rw [H.roles.cpu]; exact H.roles.cua) (by rw [H.roles.cpu, ← H.roles.cab]; exact H.roles.cua)
  rw [H.hFF]
  exact this

lemma C_notin : ({p, a} : Finset (Fin n)) ∉ mixedEdges K₀ c := fun hm => H.edge_no_p hm (by simp)

lemma D_notin : ({p, b} : Finset (Fin n)) ∉ mixedEdges K₀ c := fun hm => H.edge_no_p hm (by simp)

lemma CD_ne : ({p, a} : Finset (Fin n)) ≠ {p, b} := by
  simp [disk_pair_eq, H.roles.ab, H.roles.pb, H.roles.pa, H.roles.pa.symm, H.roles.pb.symm]

lemma face_sub_old : tileLevel X F c ⊆ levelDisk X K₀ c := by
  obtain ⟨U, ⟨hU, hFU⟩, -⟩ := H.hu
  exact (disk_level_mono X hFU c).trans (tileLevel_subset_levelDisk X hU c)

lemma face_sub_new : tileLevel X F c ⊆ tileLevel X (roleTile p u a b) c := by
  rw [← H.hT]
  exact disk_level_mono X (Finset.subset_insert _ _) c

/-- The new tile meets the old stage only along the hull facet it was stacked on. -/
lemma inter_face (hgp : GeneralPosition X) {x : Fin 3 → ℝ} (hxT : x ∈ tileLevel X (roleTile p u a b) c)
    (hxL : x ∈ levelDisk X K₀ c) : x ∈ tileLevel X F c := by
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp hxL
  have hT' : insert p F ∈ Kf := H.hsub (Finset.mem_insert_self _ _)
  have hU' : U ∈ Kf := H.hsub (Finset.mem_insert_of_mem hU)
  rw [← H.hT] at hxT
  have hint := tileLevel_inter X hgp H.hKf H.hb hT' hU'
  have hx : x ∈ tileLevel X (insert p F) c ∩ tileLevel X U c := ⟨hxT, hxU⟩
  rw [hint] at hx
  have hsub : insert p F ∩ U ⊆ F := by
    intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hy).1 with rfl | hyF
    · exact absurd (Finset.mem_inter.mp hy).2 (H.old_no_p hU)
    · exact hyF
  rw [diskLevel_hull]
  refine convexHull_mono ?_ hx
  rintro q ⟨x', hx', y', hy', hcx, hcy, rfl⟩
  exact ⟨x', hsub hx', y', hsub hy', hcx, hcy, rfl⟩

end StepHyp

end Laminar
