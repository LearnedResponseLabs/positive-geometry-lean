/- SPDX-License-Identifier: Apache-2.0
   Layer 4 definitions: the ambient-form combinatorics along the staircase build. Frozen by the parent on
   2026-11-02, before any proof, against the OG manuscript as it stands after the (Z-gen) appendix move.
   Conventions are lean_og's, zero-based: rank N, positions 0..2N-1, labels 0..N-1. Gap g exchanges the positions
   g and g+1 mod 2N. An even gap g is the boundary spike at label g/2; an odd gap g is the boundary edge between the
   labels (g-1)/2 and (g+1)/2 mod N. The paper's gap j is g = j-1, its label k is k-1, and its move position q
   (eq:positions) is the list index q-1. The functions mu, posE, posS and rowSupport keep the paper's one-based
   labels and positions, as printed. -/
import OG.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Group.Abs

open BigOperators

namespace OG.L4

/-- The successor position mod 2N; the same position as the partner swapped by `OG.exchange`. -/
def succ {N : ℕ} (g : Fin (2 * N)) : Fin (2 * N) :=
  ⟨(g.val + 1) % (2 * N), Nat.mod_lt _ (Nat.zero_lt_of_lt g.isLt)⟩

/-- The medial matching of the empty presentation, the paper's {{2k-1, 2k}}: here {2k, 2k+1}. -/
def emptyMatching (N : ℕ) : Matching N where
  partner i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩
  involutive i := by
    apply Fin.ext
    simp only
    split_ifs <;> omega
  noFixed i h := by
    have h' := congrArg Fin.val h
    simp only at h'
    split_ifs at h' <;> omega

/-- A legal move at gap g (lem:zgen-exchange and the sentence after it): the two endpoints of the gap are not
    partners, and their two chords do not cross. -/
def Legal {N : ℕ} (t : Matching N) (g : Fin (2 * N)) : Prop :=
  t.partner g ≠ succ g ∧ ¬ crosses g (t.partner g) (succ g) (t.partner (succ g))

instance {N : ℕ} (t : Matching N) (g : Fin (2 * N)) : Decidable (Legal t g) := by
  unfold Legal crosses; infer_instance

/-- The matching after applying the gaps in order. -/
def run {N : ℕ} (t : Matching N) (gs : List (Fin (2 * N))) : Matching N :=
  gs.foldl exchange t

/-- B_n of thm:zgen-staircase: block h = 1, ..., N-1 is the paper's (2h, 2h-1, ..., h+1), here (2h-1, ..., h). -/
def staircaseNat (N : ℕ) : List ℕ :=
  (List.range N).flatMap fun h => if h = 0 then [] else (List.range h).map fun t => 2 * h - 1 - t

/-- Gaps as positions; an entry not below 2N is dropped (none is, for the staircase). -/
def toGaps (N : ℕ) (xs : List ℕ) : List (Fin (2 * N)) :=
  xs.filterMap fun g => if h : g < 2 * N then some ⟨g, h⟩ else none

def staircase (N : ℕ) : List (Fin (2 * N)) := toGaps N (staircaseNat N)

/-- sigma_k of thm:zgen-staircase as a partner list: {i, i+k} for i < k, and {2l, 2l+1} for l >= k. -/
def sigmaList (N k : ℕ) : List ℕ :=
  (List.range (2 * N)).map fun i =>
    if i < k then i + k else if i < 2 * k then i - k else if i % 2 = 0 then i + 1 else i - 1

/-- The facet interval I_j, j in [2n]: the cyclic interval of length N starting at position j. -/
def facetSet (N : ℕ) (j : Fin (2 * N)) : Finset (Fin (2 * N)) := cycInterval N j.val N

/-- s_g acting on a set of positions. -/
def swapSet {N : ℕ} (g : Fin (2 * N)) (W : Finset (Fin (2 * N))) : Finset (Fin (2 * N)) :=
  W.image (Equiv.swap g (succ g))

/-- The always-swap trajectory (def:trajectory): W^(m) is J carried back through the moves m+1, ..., M of the
    gap list, the last move first; W^(M) = J. -/
def trajAt {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) (m : ℕ) : Finset (Fin (2 * N)) :=
  (gs.drop m).foldr swapSet J

/-- W splits the gap g: it contains exactly one of g and g+1. -/
def Splits {N : ℕ} (W : Finset (Fin (2 * N))) (g : Fin (2 * N)) : Prop :=
  (W ∩ {g, succ g}).card = 1

instance {N : ℕ} (W : Finset (Fin (2 * N))) (g : Fin (2 * N)) : Decidable (Splits W g) := by
  unfold Splits; infer_instance

/-- W meets every chord of t exactly once. -/
def IsTransversal {N : ℕ} (t : Matching N) (W : Finset (Fin (2 * N))) : Prop :=
  ∀ i, i ∈ W ↔ t.partner i ∉ W

instance {N : ℕ} (t : Matching N) (W : Finset (Fin (2 * N))) : Decidable (IsTransversal t W) := by
  unfold IsTransversal; infer_instance

/-- Whether the move with zero-based index m lies in the frozen set E_j of def:trajectory: a spike move whose
    trajectory set does not split its gap, or an edge move whose trajectory set does. -/
def recordAt {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) (m : ℕ) : Bool :=
  match gs[m]? with
  | some g => decide ((g.val % 2 = 0 ∧ ¬ Splits (trajAt gs J (m + 1)) g) ∨
                      (g.val % 2 = 1 ∧ Splits (trajAt gs J (m + 1)) g))
  | none => false

/-- E_j as a set of zero-based move indices. -/
def record {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) : Finset ℕ :=
  (Finset.range gs.length).filter fun m => recordAt gs J m = true

/-- +1 for an edge move whose trajectory set splits its gap, -1 for such a spike move, 0 otherwise. -/
def splitWeight {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) (m : ℕ) : ℤ :=
  match gs[m]? with
  | some g => if Splits (trajAt gs J (m + 1)) g then (if g.val % 2 = 0 then -1 else 1) else 0
  | none => 0

/-- c_j of thm:facet-half-under-V's proof: edge moves that split minus spike moves that split. -/
def cValue {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) : ℤ :=
  ∑ m ∈ Finset.range gs.length, splitWeight gs J m

/-- The number of spike moves; each creates one internal vertex, so this is v. -/
def spikeCount {N : ℕ} (gs : List (Fin (2 * N))) : ℕ :=
  (gs.filter fun g => g.val % 2 = 0).length

/-- The build in progress: the vertex at each label, the vertex count, and the edges in move order. -/
structure BuildState (N : ℕ) where
  vertexCount : ℕ
  bd : Fin N → ℕ
  ends : List (ℕ × ℕ)

/-- One move: a spike at label k adds a vertex and the edge (old vertex, new vertex), and label k moves to the new
    vertex; an edge move joins the current vertices at its two labels. -/
def stepState {N : ℕ} (s : BuildState N) (g : Fin (2 * N)) : BuildState N :=
  if g.val % 2 = 0 then
    let k : Fin N := ⟨g.val / 2, by have := g.isLt; omega⟩
    { vertexCount := s.vertexCount + 1
      bd := Function.update s.bd k s.vertexCount
      ends := s.ends ++ [(s.bd k, s.vertexCount)] }
  else
    let a : Fin N := ⟨(g.val - 1) / 2, by have := g.isLt; omega⟩
    let b : Fin N := ⟨((g.val + 1) / 2) % N, Nat.mod_lt _ (by have := g.isLt; omega)⟩
    { s with ends := s.ends ++ [(s.bd a, s.bd b)] }

/-- The empty presentation: vertex k at label k, no edge. -/
def startState (N : ℕ) : BuildState N := ⟨N, fun k => k.val, []⟩

def buildState (N : ℕ) (gs : List (Fin (2 * N))) : BuildState N := gs.foldl stepState (startState N)

/-- The presentation a gap list builds, edge e being move e. Every recorded vertex is below the vertex count, so
    the reductions mod `max vertexCount 1` change nothing on a built state; they only make the definition total. -/
def buildGraph (N : ℕ) (gs : List (Fin (2 * N))) : BGraph N :=
  let s := buildState N gs
  let V := max s.vertexCount 1
  { vertexCount := V
    edgeCount := s.ends.length
    ends := fun e =>
      let p := s.ends.getD e.val (0, 0)
      (⟨p.1 % V, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % V, Nat.mod_lt _ (by omega)⟩)
    boundary := fun k => ⟨s.bd k % V, Nat.mod_lt _ (by omega)⟩ }

/-- The label pair of an edge move (empty for a spike move or an index out of range). -/
def edgePair {N : ℕ} (gs : List (Fin (2 * N))) (e : ℕ) : Finset (Fin N) :=
  match gs[e]? with
  | some g =>
      if g.val % 2 = 1 then
        {⟨(g.val - 1) / 2, by have := g.isLt; omega⟩,
         ⟨((g.val + 1) / 2) % N, Nat.mod_lt _ (by have := g.isLt; omega)⟩}
      else ∅
  | none => ∅

/-- The label of a spike move. -/
def spikeLabel {N : ℕ} (gs : List (Fin (2 * N))) (e : ℕ) : Option (Fin N) :=
  match gs[e]? with
  | some g => if g.val % 2 = 0 then some ⟨g.val / 2, by have := g.isLt; omega⟩ else none
  | none => none

/-- The symmetric difference of the label pairs of a set of moves: the labels met an odd number of times. -/
def labelsOdd {N : ℕ} (gs : List (Fin (2 * N))) {E : ℕ} (T : Finset (Fin E)) : Finset (Fin N) :=
  Finset.univ.filter fun x => (T.filter fun e => x ∈ edgePair gs e.val).card % 2 = 1

/-- The right side of lem:Z-monomials: the sum over sets T of edge moves whose label pairs have symmetric difference
    S of prod_{e in T} t_e times the spike parameters t_q of the spike moves q whose label lies in the symmetric
    difference S_q(T) of the label pairs of the edges of T before q. -/
noncomputable def zFormula (N : ℕ) (gs : List (Fin (2 * N))) (S : Finset (Fin N)) :
    MvPolynomial (Fin (buildGraph N gs).edgeCount) ℤ :=
  ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin (buildGraph N gs).edgeCount) =>
      (∀ e ∈ T, (gs[e.val]?).map (fun g => (g.val % 2 = 1 : Bool)) = some true) ∧ labelsOdd gs T = S),
    (∏ e ∈ T, MvPolynomial.X e) *
      ∏ q ∈ (Finset.univ.filter fun q : Fin (buildGraph N gs).edgeCount =>
          ∃ k, spikeLabel gs q.val = some k ∧ k ∈ labelsOdd gs (T.filter fun e => e < q)),
        MvPolynomial.X q

/-- mu_p = min(n-p, p-1), paper label p >= 1. -/
def mu (N p : ℕ) : ℕ := min (N - p) (p - 1)

/-- eq:positions: the one-based position of e(j, c), the (c+1)st occurrence of the edge {j, j+1}. -/
def posE (j c : ℕ) : ℕ := (j + c).choose 2 + 2 * c + 1

/-- eq:positions: the one-based position of s(p, c), the (c+1)st spike at p. -/
def posS (p c : ℕ) : ℕ := (p + c).choose 2 + 2 * c + 2

/-- The row (k, l) of prop:leading-matrix, paper labels 1 <= k < l <= N, as a set of one-based move positions:
    e(j, c*) for k <= j <= l-1, s(k, c) for c* <= c <= mu_k - 1 and s(l, c) for c* <= c <= mu_l - 1,
    c* = min(mu_k, mu_l). It is also the exponent set of lem:leading-monomial. -/
def rowSupport (N k l : ℕ) : Finset ℕ :=
  let cs := min (mu N k) (mu N l)
  ((Finset.Ico k l).image fun j => posE j cs) ∪
    ((Finset.Ico cs (mu N k)).image fun c => posS k c) ∪
    ((Finset.Ico cs (mu N l)).image fun c => posS l c)

/-- The weight eq:weight, w_e = K + pos(e) with K = C(N,2)^2 + 1 > C(N,2)^2, of an exponent vector on the moves. -/
def weight {E : ℕ} (N : ℕ) (m : Fin E →₀ ℕ) : ℕ :=
  m.sum fun e c => c * ((N.choose 2) ^ 2 + 1 + (e.val + 1))

/-- The pairs 1 <= k < l <= N in lexicographic order. -/
def pairList (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun a => ((List.range N).filter (a < ·)).map fun b => (a + 1, b + 1)

/-- The leading matrix L of prop:leading-matrix: rows the pairs in lexicographic order, columns the moves. -/
def leadingMatrix (N : ℕ) : Matrix (Fin (N.choose 2)) (Fin (N.choose 2)) ℤ :=
  Matrix.of fun r c =>
    let kl := (pairList N).getD r.val (0, 0)
    if c.val + 1 ∈ rowSupport N kl.1 kl.2 then 1 else 0

/-- v = sum over the labels of mu_p. -/
def vCount (N : ℕ) : ℕ := ∑ p ∈ Finset.Icc 1 N, mu N p

/-- x and y are joined in G without the edge e. -/
def ReachWithout {N : ℕ} (G : BGraph N) (e : Fin G.edgeCount) :
    Fin G.vertexCount → Fin G.vertexCount → Prop :=
  Relation.ReflTransGen fun x y => ∃ f, f ≠ e ∧ (G.ends f = (x, y) ∨ G.ends f = (y, x))

def IsBridge {N : ℕ} (G : BGraph N) (e : Fin G.edgeCount) : Prop :=
  ¬ ReachWithout G e (G.ends e).1 (G.ends e).2

/-- The degree of a vertex; a loop counts twice. -/
def degree {N : ℕ} (G : BGraph N) (v : Fin G.vertexCount) : ℕ :=
  ∑ f, ((if (G.ends f).1 = v then 1 else 0) + (if (G.ends f).2 = v then 1 else 0))

/-! Definitions used only by the controls. -/

/-- A mutated row: every edge of the row taken at level 0 instead of c*. -/
def rowSupportLevel0 (N k l : ℕ) : Finset ℕ :=
  let cs := min (mu N k) (mu N l)
  ((Finset.Ico k l).image fun j => posE j 0) ∪
    ((Finset.Ico cs (mu N k)).image fun c => posS k c) ∪
    ((Finset.Ico cs (mu N l)).image fun c => posS l c)

def leadingMatrixLevel0 (N : ℕ) : Matrix (Fin (N.choose 2)) (Fin (N.choose 2)) ℤ :=
  Matrix.of fun r c =>
    let kl := (pairList N).getD r.val (0, 0)
    if c.val + 1 ∈ rowSupportLevel0 N kl.1 kl.2 then 1 else 0

end OG.L4
