/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowSupport
import OG.Layer4.PolynomialSupport
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def rowLevel {N : ℕ} (r : GridPair N) : ℕ := min (mu N r.k) (mu N r.l)
def rowMoves {N : ℕ} (r : GridPair N) : Finset (GridMove N) :=
  Finset.univ.filter fun m => movePos m ∈ rowSupport N r.k r.l

def rowEdges {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) : Finset (Fin (stGraph N).edgeCount) :=
  (rowMoves r).image (moveEdge hN)

abbrev PathStep {N : ℕ} (r : GridPair N) :=
  Fin (r.l-r.k) ⊕ (Fin (mu N r.k-rowLevel r) ⊕ Fin (mu N r.l-rowLevel r))

def pathMove {N : ℕ} (r : GridPair N) : PathStep r → GridMove N
  | Sum.inl i => moveE N (r.k+i.val) (rowLevel r)
      (by have := r.hk; omega) (by have := r.hkl; have := r.hl; have := i.isLt; omega)
      (by have hh := (row_level_bounds r).2.2 (r.k+i.val) (by omega) (by have := i.isLt; omega); exact hh.2.2)
  | Sum.inr (Sum.inl i) => moveS N r.k (rowLevel r+i.val) r.hk
      (by have := r.hkl; have := r.hl; omega) (by have := i.isLt; have := (row_level_bounds r).1; change _ < mu N r.k; unfold rowLevel at *; omega)
  | Sum.inr (Sum.inr i) => moveS N r.l (rowLevel r+i.val)
      (by have := r.hk; have := r.hkl; omega) r.hl
      (by have := i.isLt; have := (row_level_bounds r).2.1; change _ < mu N r.l; unfold rowLevel at *; omega)

lemma pathMove_mem {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (s : PathStep r) : pathMove r s ∈ rowMoves r := by
  simp only [rowMoves,Finset.mem_filter,Finset.mem_univ,true_and,mem_rowSupport_move hN]
  rcases s with i | (i | i)
  · simp only [pathMove,moveE,Bool.false_eq_true,↓reduceIte]
    exact ⟨by omega,by have := i.isLt; omega,rfl⟩
  · simp only [pathMove,moveS,↓reduceIte,true_or,true_and]
    unfold rowLevel
    omega
  · simp only [pathMove,moveS,↓reduceIte,or_true,true_and]
    unfold rowLevel
    omega

lemma pathMove_injective {N : ℕ} (r : GridPair N) : Function.Injective (pathMove r) := by
  intro a b he
  have hp := congrArg GridMove.p he
  have hc := congrArg GridMove.c he
  have hs := congrArg GridMove.spike he
  have hkl := r.hkl
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  all_goals simp only [pathMove,moveE,moveS] at hp hc hs
  all_goals first | (simp only [Bool.false_eq_true,Bool.true_eq_false] at hs) | (simp only [Sum.inl.injEq,Sum.inr.injEq]; apply Fin.ext; omega) | omega

lemma pathMove_surjective {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (m : GridMove N)
    (hm : m ∈ rowMoves r) : ∃ s : PathStep r, pathMove r s=m := by
  have hh := (mem_rowSupport_move hN r m).mp (Finset.mem_filter.mp hm).2
  cases hs : m.spike
  · simp only [hs,Bool.false_eq_true,↓reduceIte] at hh
    refine ⟨Sum.inl ⟨m.p-r.k,by have := hh.1; have := hh.2.1; omega⟩,?_⟩
    apply GridMove.ext <;> dsimp only [pathMove,moveE]
    · omega
    · exact hh.2.2.symm
    · exact hs.symm
  · simp only [hs,↓reduceIte] at hh
    have hb := moveS_bounds m hs
    rcases hh.1 with hp | hp
    · refine ⟨Sum.inr (Sum.inl ⟨m.c-rowLevel r,by rw [hp] at hb; unfold rowLevel; omega⟩),?_⟩
      apply GridMove.ext <;> dsimp only [pathMove,moveS]
      · exact hp.symm
      · unfold rowLevel; omega
      · exact hs.symm
    · refine ⟨Sum.inr (Sum.inr ⟨m.c-rowLevel r,by rw [hp] at hb; unfold rowLevel; omega⟩),?_⟩
      apply GridMove.ext <;> dsimp only [pathMove,moveS]
      · exact hp.symm
      · unfold rowLevel; omega
      · exact hs.symm

lemma sum_rowEdges {A : Type*} [AddCommMonoid A] {N : ℕ} (hN : 3 ≤ N) (r : GridPair N)
    (f : Fin (stGraph N).edgeCount → A) :
    ∑ e ∈ rowEdges hN r, f e=∑ s : PathStep r, f (moveEdge hN (pathMove r s)) := by
  unfold rowEdges
  rw [Finset.sum_image (moveEdge_injective hN).injOn]
  symm
  apply Finset.sum_bij (fun s _ => pathMove r s)
  · intro s hs; exact pathMove_mem hN r s
  · intro a ha b hb he; exact pathMove_injective r he
  · intro m hm
    obtain ⟨s,hs⟩ := pathMove_surjective hN r m hm
    exact ⟨s,Finset.mem_univ _,hs⟩
  · intro s hs; rfl

end OG.L4
