/- SPDX-License-Identifier: Apache-2.0
   Layer-3 definitions, frozen before any proof: the cut pairs and sum classes of the OG manuscript's
   subsection `sec:support-splitting`, vertex degrees, the edge weight, sorted minors, and the Frobenius trace.
   Zero-based throughout: Lean facet `j` is the paper's `F_{j+1}`; Lean pair `k` owns the positions `2k, 2k+1`,
   which are the paper's `2m-1, 2m` for `m = k+1`; Lean label `x` is the paper's label `x+1`. -/
import OG.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.ZMod.Basic

open Matrix BigOperators
namespace OG.Layer3

/-- The paper's `P_j`: the pairs with both positions in the facet interval. Its card is layer 0's `pairCount`. -/
def pairsIn (N : ℕ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N =>
    (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N ∧
    (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N

/-- The paper's `U_j`: the first position of the pair in the interval, the second not. -/
def upperCut (N : ℕ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N =>
    (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N ∧
    (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ∉ cycInterval N j.val N

/-- The paper's `V_j`: the second position of the pair in the interval, the first not. -/
def lowerCut (N : ℕ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N =>
    (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ∉ cycInterval N j.val N ∧
    (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N

/-- The paper's `T_j`, the cut pairs. -/
def cutPairs (N : ℕ) (j : Fin N) : Finset (Fin N) := upperCut N j ∪ lowerCut N j

/-- The paper's `Z_j`, the absent labels. -/
def absent (N : ℕ) (j : Fin N) : Finset (Fin N) := Finset.univ \ (pairsIn N j ∪ cutPairs N j)

/-- The paper's sum class `M_{j+1}`: edges `{x, y}` whose one-based labels sum to `j+1` mod `N`. -/
def sumClass (N : ℕ) (j : Fin N) : Finset (SkewVar N) :=
  Finset.univ.filter fun e : SkewVar N => (e.val.1.val + e.val.2.val + 1) % N = j.val

/-- The vertex degree `deg_x` of an exponent vector read as a multigraph on the labels. -/
def vdeg {N : ℕ} (b : SkewVar N →₀ ℕ) (x : Fin N) : ℕ :=
  ∑ e : SkewVar N, if e.val.1 = x ∨ e.val.2 = x then b e else 0

/-- Total degree `|b|`. -/
def totalDeg {N : ℕ} (b : SkewVar N →₀ ℕ) : ℕ := ∑ e : SkewVar N, b e

/-- The exponent vector of the squarefree monomial `∏_{i<k} a_ik`. -/
noncomputable def ones (N : ℕ) : SkewVar N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

/-- The exponent vector of a set of edges. -/
noncomputable def edgeIndicator {N : ℕ} (E : Finset (SkewVar N)) : SkewVar N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun e => if e ∈ E then 1 else 0

/-- `W(d) = d^2 - N d`. -/
def weightW (N : ℕ) (d : ℤ) : ℤ := d ^ 2 - N * d

/-- `w({x,y}) = W((x - y) mod N)`; `W(d) = W(N - d)`, so the order of the ends does not matter. -/
def edgeWeight {N : ℕ} (e : SkewVar N) : ℤ := weightW N (((e.val.1.val : ℤ) - e.val.2.val) % (N : ℤ))

/-- The weight, extended additively to exponent vectors. -/
def weight {N : ℕ} (b : SkewVar N →₀ ℕ) : ℤ := ∑ e : SkewVar N, (b e : ℤ) * edgeWeight e

/-- `det A[rows, cols]`, rows and columns in increasing order; `0` when the sizes differ, `1` when both are empty. -/
noncomputable def minorRC {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (rows cols : Finset (Fin N)) : R :=
  if h : cols.card = rows.card then
    (A.submatrix (rows.orderEmbOfFin rfl) (cols.orderEmbOfFin h)).det
  else 0

/-- The trace `Tr(F_* x^b) = x^((b - (p-1))/p)` when `b ≡ p-1` componentwise mod `p`, and `0` otherwise
    (`lem:compatible-splitting`(iv)), extended linearly. -/
noncomputable def frobTrace (p : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ (ZMod p)) : MvPolynomial σ (ZMod p) :=
  ∑ b ∈ f.support,
    if ∀ i, b i % p = p - 1 then
      MvPolynomial.monomial (Finsupp.mapRange (fun v => v / p) (Nat.zero_div p) b) (f.coeff b)
    else 0

/-- `S_N` reduced mod `p`. -/
noncomputable def sModP (N p : ℕ) : MvPolynomial (SkewVar N) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (S N)

/-- The facet `F_{j+1}` reduced mod `p`. -/
noncomputable def facetModP (N p : ℕ) (j : Fin N) : MvPolynomial (SkewVar N) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (facet (genericSkew N) j)

/-- `φ(F_* g) = Tr(F_*(S_N^{p-1} g))`, the map whose splitting property is the chart splitting. -/
noncomputable def splittingMap (N p : ℕ) (g : MvPolynomial (SkewVar N) (ZMod p)) :
    MvPolynomial (SkewVar N) (ZMod p) :=
  frobTrace p (sModP N p ^ (p - 1) * g)

end OG.Layer3
