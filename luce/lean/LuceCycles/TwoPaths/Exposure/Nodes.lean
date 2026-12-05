-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Exposure.Graphs
import LuceCycles.Tier2.FiniteLaw

open Set ProbabilityTheory

namespace LuceCycles.TwoPaths.Exposure

variable {n : ℕ} {W : WindowData n} {σ π : Equiv.Perm (Fin n)}

theorem window_state_completes (hσ : σ ∈ fibre W) (t : ℕ) :
    σ ∈ completions (windowState W σ t) := by
  rw [window_state_reveal W hσ]
  exact reveal_completes σ _

theorem mem_fibre_iff : π ∈ fibre W ↔
    respectsDeadlines W.b π ∧ allottedPart (windowPart W.arr) π = W.rows := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro _ _ he
    cases he

private theorem completions_reveal_of_le {P Q : Fin n → Fin n → Prop}
    (h : ∀ i, P i (σ i) → Q i (σ i)) (hπ : π ∈ completions (revealEdges σ Q)) :
    π ∈ completions (revealEdges σ P) := by
  classical
  intro i r he
  change (if P i (σ i) then some (σ i) else none) = some r at he
  by_cases hp : P i (σ i)
  · simp [hp] at he
    subst r
    apply hπ i (σ i)
    simp [revealEdges, h i hp]
  · simp [hp] at he

private theorem reveal_rows_cols_eq {row col : Fin n → Prop}
    (h : π ∈ completions (revealEdges σ (fun i r => col r ∨ row i))) :
    revealEdges σ (fun i r => col r ∨ row i) =
      revealEdges π (fun i r => col r ∨ row i) := by
  classical
  unfold revealEdges
  congr 1
  funext i
  by_cases hs : col (σ i) ∨ row i
  · have hi := h i (σ i) (by simp [revealEdges, hs])
    simp [hi, hs]
  · have hp : ¬ (col (π i) ∨ row i) := by
      rintro (hc | hr)
      · let u := σ.symm (π i)
        have hu : σ u = π i := σ.apply_symm_apply _
        have hpu : π u = σ u := h u (σ u) (by simp [revealEdges, hu, hc])
        have he : u = i := π.injective (hpu.trans hu)
        exact hs (Or.inl (by rwa [← hu, he] at hc))
      · exact hs (Or.inr hr)
    simp [hs, hp]

/-- A completion of the exposed graph reconstructs every earlier graph. -/
theorem earlier_graph_eq (hσ : σ ∈ fibre W) (hπ : π ∈ fibre W)
    {u t : ℕ} (hut : u ≤ t) (hc : π ∈ completions (windowState W σ t)) :
    windowState W σ u = windowState W π u := by
  rw [window_state_reveal W hσ] at hc
  rw [window_state_reveal W hσ, window_state_reveal W hπ]
  apply reveal_rows_cols_eq
  apply completions_reveal_of_le _ hc
  intro i hi
  have hsub := List.take_subset_take_left (windowQueries W) hut
  rcases hi with (hcol | hcol) | (hrow | ⟨j, hj⟩)
  · exact Or.inl (Or.inl hcol)
  · exact Or.inl (Or.inr (hsub hcol))
  · exact Or.inr (Or.inl hrow)
  · exact Or.inr (Or.inr ⟨j, hsub hj⟩)

private theorem fibre_node_eq (hσ : σ ∈ fibre W) (t : ℕ) :
    fibre W ∩ graphNode W t (windowState W σ t) =
      deadlineCompletions W.b (windowPart W.arr) W.rows (windowState W σ t) := by
  ext π
  constructor
  · rintro ⟨hf, hg⟩
    have hc := window_state_completes hf t
    exact ⟨(show windowState W π t = windowState W σ t from hg) ▸ hc, hf.2⟩
  · intro h
    have hf := mem_fibre_iff.mpr h.2
    exact ⟨hf, (earlier_graph_eq hσ hf le_rfl h.1).symm⟩

/-- Conditioning the uniform allotment fibre on an observed graph restricts its completions. -/
theorem observed_node_mass : WindowNodeLaw := by
  intro n W s₁ t σ _ _ _ hσ
  let H := windowState W σ t
  let S := deadlineCompletions W.b (windowPart W.arr) W.rows H
  have he : fibre W ∩ graphNode W t H = S := fibre_node_eq hσ t
  refine ⟨he, fun E => ?_⟩
  have hs : S.Nonempty := ⟨σ, ⟨window_state_completes hσ t, hσ.2⟩⟩
  have hne : (S.ncard : ℝ) ≠ 0 := by
    exact_mod_cast ncard_ne_zero_of_mem hs.choose_spec
  change chance (fibreLaw W) (graphNode W t H ∩ E) =
    chance (fibreLaw W) (graphNode W t H) * chance (uniformOn S) E
  simp only [fibreLaw, Tier2.chance_uniform, ← inter_assoc, he]
  rw [mul_comm, div_mul_div_cancel₀ hne]

end LuceCycles.TwoPaths.Exposure
