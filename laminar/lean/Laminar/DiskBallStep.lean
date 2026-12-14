/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallBase
import Laminar.DiskBallOrder

/-! # Laminar, layer 6 (batch 3): one stacking step, extraction of the data

Stacking a label `p` on a hull facet `F = {u, a, b}` of a stage: the facet has two edges of mixed colour `ua, ub`,
adjacent on the polygon. The new tile is `{p, u, a, b}`; its four edges of mixed colour are the old `ua, ub` and the
new `pa, pb`. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The data of a stacking step: the facet's two mixed edges, adjacent on the old polygon. -/
lemma stack_extract {X : Config n 3} {c : Fin n → Bool} {S F : Finset (Fin n)}
    {K₀ : Finset (Finset (Fin n))} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
    (h : TetStack S K₀) (hF : F.card = 3) (hu : ∃! T, T ∈ K₀ ∧ F ⊆ T)
    (hb0 : Balanced K₀ c) (inv : DiskInv X c K₀ τ Φ) :
    ∃ u a b : Fin n, F = {u, a, b} ∧ u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ c u ≠ c a ∧ c u ≠ c b ∧
      ({u, a} : Finset (Fin n)) ∈ mixedEdges K₀ c ∧ ({u, b} : Finset (Fin n)) ∈ mixedEdges K₀ c ∧
      IsSide (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b}) ∧
      (∀ e ∈ mixedEdges K₀ c, e ⊆ F → e = {u, a} ∨ e = {u, b}) := by
  have hFb : F ∈ boundaryFaces K₀ := ⟨hF, hu⟩
  obtain ⟨A₀, B₀, hAB₀, hset⟩ := Set.ncard_eq_two.mp (boundaryFace_mixed_ncard_gen h hb0 hFb)
  have hA₀ : A₀ ∈ {e | e ∈ mixedEdges K₀ c ∧ e ⊆ F} := by rw [hset]; simp
  have hB₀ : B₀ ∈ {e | e ∈ mixedEdges K₀ c ∧ e ⊆ F} := by rw [hset]; simp
  have hall0 : ∀ e ∈ mixedEdges K₀ c, e ⊆ F → e = A₀ ∨ e = B₀ := by
    intro e he hef
    have : e ∈ {e | e ∈ mixedEdges K₀ c ∧ e ⊆ F} := ⟨he, hef⟩
    rw [hset] at this
    simpa using this
  obtain ⟨A, B, hAm, hBm, hAF, hBF, hAB, hsd, hall⟩ : ∃ A B, A ∈ mixedEdges K₀ c ∧ B ∈ mixedEdges K₀ c ∧
      A ⊆ F ∧ B ⊆ F ∧ A ≠ B ∧ IsSide (τ '' mixedEdges K₀ c) (τ A) (τ B) ∧
      ∀ e ∈ mixedEdges K₀ c, e ⊆ F → e = A ∨ e = B := by
    rcases inv.side1 F hFb A₀ hA₀.1 B₀ hB₀.1 hA₀.2 hB₀.2 hAB₀ with h1 | h1
    · exact ⟨A₀, B₀, hA₀.1, hB₀.1, hA₀.2, hB₀.2, hAB₀, h1, hall0⟩
    · exact ⟨B₀, A₀, hB₀.1, hA₀.1, hB₀.2, hA₀.2, hAB₀.symm, h1,
        fun e he hef => (hall0 e he hef).symm⟩
  obtain ⟨u, a, b, hua, hub, hab, hA, hB, hFF⟩ :=
    disk_pair_decompose hAm.1 hBm.1 hF (disk_pair_union hAm.1 hBm.1 hF hAF hBF hAB)
  subst hA hB
  have hca : c u ≠ c a := (disk_mixed_pair.mp hAm).2.2
  have hcb : c u ≠ c b := (disk_mixed_pair.mp hBm).2.2
  exact ⟨u, a, b, hFF, hua, hub, hab, hca, hcb, hAm, hBm, hsd, hall⟩

/-- The roles of the labels of the new tile. -/
lemma stack_roles {S F : Finset (Fin n)} {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {c : Fin n → Bool}
    (h : TetStack S K₀) (hp : p ∉ S) (hu : ∃! T, T ∈ K₀ ∧ F ⊆ T) (hFF : F = {u, a, b})
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (hca : c u ≠ c a) (hcb : c u ≠ c b)
    (hbK : Balanced (insert (insert p F) K₀) c) : Roles c p u a b := by
  have hU : ∃ U ∈ K₀, ({u, a, b} : Finset (Fin n)) ⊆ U := by
    obtain ⟨U, hU, _⟩ := hu
    exact ⟨U, hU.1, hFF ▸ hU.2⟩
  have hpn (x) (hx : x ∈ ({u, a, b} : Finset (Fin n))) : p ≠ x := by
    obtain ⟨U, hU, hFU⟩ := hU
    intro he
    exact hp (he.symm ▸ h.tile_subset U hU (hFU hx))
  have hpu := hpn u (by simp)
  have hpa := hpn a (by simp)
  have hpb := hpn b (by simp)
  have hcol := disk_stack_colours hpu hpa hpb hua hub hab hca hcb
    (show (({p, u, a, b} : Finset (Fin n)).filter fun x => c x = true).card = 2 by
      simpa only [hFF] using hbK (insert p F) (Finset.mem_insert_self _ _))
  exact ⟨hpu, hpa, hpb, hua, hub, hab, hcol.1, hcol.2, hca⟩

end Laminar
