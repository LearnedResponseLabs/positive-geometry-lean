/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.LipschitzDefs
import Conj43.Hessian

/-! # The witness cell of the group `extensions_nonvacuous`

Helpers for `Conj43/ExtensionsNonvacuous.lean`, which proves the frozen statements of
`Challenge/ExtensionsNonvacuous.lean`. The witnesses:
* the shift: the reversal `p ↦ 2N − 1 − p` of `Fin (2N)`, a perfect matching;
* the sandwich and the Lipschitz bound: the cell `σ = (2, 0, 1)` (zero-based; the top cell of Gr(2, 3)), whose
  crossing graph is the directed 3-cycle `0 → 1 → 2 → 0`, with the partition `[[0, 1, 2]]`, the equally spaced angles
  `θ = (0, π/3, 2π/3)`, every crossing angle `π/3`, and `η = π/3`. Its graph Laplacian is `3 I − J`, with spectrum
  `{0, 3}`, so `lam = 3`; the convex set is the singleton `{θ}`, and `θ' = θ`. -/

noncomputable section
namespace Conj43

namespace ExtensionsNonvacuous

/-- The window permutation `σ = (2, 0, 1)`, zero-based. -/
def perm3 : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- The cell `σ = (2, 0, 1)`. -/
def F3 : LooplessBAP 3 := ⟨perm3⟩

/-- Its winding-one partition: one cycle. -/
def cycles3 : List (List (Fin 3)) := [[0, 1, 2]]

/-- Equally spaced angles. -/
def theta3 : Fin 3 → ℝ := ![0, Real.pi / 3, 2 * Real.pi / 3]

/-- The crossing edges of `F3`, in the order of `crossEdges`: the directed 3-cycle `0 → 1 → 2 → 0`. -/
theorem crossEdges_F3 : crossEdges F3 = [(0, 1), (1, 2), (2, 0)] := by
  decide

/-- The partition's cycle has three vertices, no repetition and winding one (total advance `3`). -/
theorem cycles3_hc : ∀ c ∈ cycles3, 3 ≤ c.length ∧ c.Nodup ∧ winding c = 3 := by
  decide

/-- The cycle's edges are exactly the crossing edges. -/
theorem cycles3_hp : (cycles3.flatMap cycleEdges).Perm (crossEdges F3) := by
  rw [crossEdges_F3]
  decide

/-- `η = π/3` is at most `π/|Z|` for the one cycle `Z`, of length `3`. -/
theorem cycles3_eta : ∀ c ∈ cycles3, Real.pi / 3 ≤ Real.pi / c.length := by
  simp [cycles3]

/-- Every crossing angle of `θ = (0, π/3, 2π/3)` is `π/3` (the wrapped edge `2 → 0` gains `π`). -/
theorem theta3_delta : ∀ p q, CrossEdge F3 p q → Real.pi / 3 ≤ delta theta3 (p, q) := by
  intro p q h
  have hm := (l5_mem_crossEdges F3 p q).mpr h
  rw [crossEdges_F3] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [delta, theta3] <;> linarith [Real.pi_pos]

/-- The integer form of the graph Laplacian of `F3`: `3 I − J`. -/
theorem Bmat_F3_gram :
    Bmat F3 * (Bmat F3).transpose = !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
  decide

/-- The graph Laplacian `L = B Bᵀ` of `F3` over `ℝ`. -/
theorem graphLaplacian_F3 :
    graphLaplacian F3 = !![(2 : ℝ), -1, -1; -1, 2, -1; -1, -1, 2] := by
  have h : graphLaplacian F3 = (Bmat F3 * (Bmat F3).transpose).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul, Matrix.transpose_map]
    rfl
  rw [h, Bmat_F3_gram]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `det(μ I − L) = μ (μ − 3)²`. -/
theorem det_F3 (μ : ℝ) :
    (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - graphLaplacian F3).det = μ * (μ - 3) ^ 2 := by
  rw [graphLaplacian_F3, Algebra.algebraMap_eq_smul_one, Matrix.det_fin_three]
  simp
  ring

/-- The spectrum of `L` is `{0, 3}`. -/
theorem spectrum_F3 (μ : ℝ) : μ ∈ spectrum ℝ (graphLaplacian F3) ↔ μ * (μ - 3) ^ 2 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_F3]

/-- The least positive eigenvalue of `L` is `3`. -/
theorem lam_F3 : IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian F3) ∧ 0 < μ} 3 := by
  refine ⟨⟨(spectrum_F3 3).mpr (by ring), by norm_num⟩, ?_⟩
  rintro μ ⟨hμ, hpos⟩
  rcases mul_eq_zero.mp ((spectrum_F3 μ).mp hμ) with h | h
  · linarith
  · have : μ - 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith

end ExtensionsNonvacuous

end Conj43
