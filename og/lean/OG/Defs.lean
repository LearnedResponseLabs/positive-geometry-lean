/- SPDX-License-Identifier: Apache-2.0
   Conventions: pinned main.tex (2026-10-14), ogcanon-conventions/1.
   Rank N means N pairs, ambient size 2*N. Labels in Lean are zero-based.
   Raw enumeration extends the Apache-2.0 scope's OGProbe2 algorithm.
   The normalized lift uses the scope's OGProbe1 product indexing. -/
import TP.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation

open Matrix BigOperators
namespace OG

/-- A matching is exactly a fixed-point-free involution, including the empty one. -/
structure Matching (N : ℕ) where
  partner : Fin (2 * N) → Fin (2 * N)
  involutive : Function.Involutive partner
  noFixed : ∀ i, partner i ≠ i

namespace Raw
abbrev Partner := List ℕ

def chordsAux : ℕ → List ℕ → List (List (ℕ × ℕ))
  | 0, _ => [[]]
  | _, [] => [[]]
  | k + 1, a :: rest => rest.flatMap fun b =>
      (chordsAux k (rest.erase b)).map ((a, b) :: ·)

def partner (m : ℕ) (cs : List (ℕ × ℕ)) : Partner :=
  (List.range m).map fun i =>
    match cs.find? (fun c => c.1 == i || c.2 == i) with
    | some (a, b) => if a == i then b else a
    | none => i

def matchings (N : ℕ) : List Partner :=
  (chordsAux N (List.range (2 * N))).map (partner (2 * N))

def chords (p : Partner) : List (ℕ × ℕ) :=
  ((List.range p.length).filter fun a => a < p.getD a 0).map fun a => (a, p.getD a 0)

def crosses (c d : ℕ × ℕ) : Bool :=
  let a := min c.1 c.2; let b := max c.1 c.2
  let x := min d.1 d.2; let y := max d.1 d.2
  (a < x && x < b && b < y) || (x < a && a < y && y < b)

def xing (p : Partner) : ℕ :=
  let cs := chords p
  (cs.flatMap fun c => cs.filter fun d => c.1 < d.1 && crosses c d).length

def setPair (p : Partner) (u v : ℕ) : Partner := (p.set u v).set v u

def resolutions (p : Partner) : List Partner :=
  let cs := chords p
  (cs.flatMap fun c => (cs.filter fun d => c.1 < d.1 && crosses c d).flatMap fun d =>
    [setPair (setPair p c.1 d.1) c.2 d.2,
     setPair (setPair p c.1 d.2) d.1 c.2]).dedup

def lowerCovers (p : Partner) : List Partner :=
  (resolutions p).filter fun q => xing q + 1 == xing p

def top (N : ℕ) : Partner := (List.range (2 * N)).map fun i => (i + N) % (2 * N)

def step (m j k : ℕ) : ℕ := (k + m - j) % m

def interval (m j len : ℕ) : List ℕ :=
  (List.range m).filter fun k => step m j k < len

def necklace (p : Partner) (j : ℕ) : List ℕ :=
  (List.range p.length).filter fun k => step p.length j k < step p.length j (p.getD k 0)

def stateC (p : Partner) (i : ℕ) : Bool := p.getD i 0 == (i + 1) % p.length

def stateB (p : Partner) (i : ℕ) : Bool :=
  let q := (i + 1) % p.length
  !stateC p i && crosses (i, p.getD i 0) (q, p.getD q 0)

def liftable (p : Partner) (i : ℕ) : Bool := !stateC p i && !stateB p i

def exchange (p : Partner) (i : ℕ) : Partner :=
  if stateC p i then p else
    let q := (i + 1) % p.length
    setPair (setPair p i (p.getD q 0)) q (p.getD i 0)

def pivot (p : Partner) (i removed : ℕ) : List ℕ :=
  let b := p.getD ((i + 1) % p.length) 0
  (List.range p.length).filter fun k => (k != removed && (necklace p i).contains k) || k == b

def fPivotP (p : Partner) (i : ℕ) := pivot p i ((i + 1) % p.length)
def fPivotQ (p : Partner) (i : ℕ) := pivot p i i

def sameShape (p : Partner) (i j : ℕ) : Bool :=
  let W := interval p.length (2 * i + 1) (2 * step (p.length / 2) i j)
  W.all fun k => W.contains (p.getD k 0)

def shape (p : Partner) : List ℕ :=
  (List.range (p.length / 2)).map fun i =>
    ((List.range (p.length / 2)).find? fun j => sameShape p i j).getD i

def isBasis (p : Partner) (I : List ℕ) : Bool :=
  I.length == p.length / 2 && I.Nodup &&
  I.all (· < p.length) && (List.range p.length).all fun j =>
    (List.range (p.length + 1)).all fun k =>
      let W := interval p.length j k
      (I.filter W.contains).length ≤ ((chords p).filter fun c => W.contains c.1 || W.contains c.2).length

/-- Fuel-bounded reflexive reachability, used only in finite certificates. -/
def down (next : Partner → List Partner) : ℕ → Partner → List Partner
  | 0, p => [p]
  | k + 1, p => (p :: (next p).flatMap (down next k)).dedup

def coverCount (N : ℕ) := ((matchings N).map fun p => (lowerCovers p).length).sum

def rankTwo (N : ℕ) : List ℕ :=
  (matchings N).flatMap fun t =>
    let mids := lowerCovers t
    let bottoms := (mids.flatMap lowerCovers).dedup
    bottoms.map fun s => (mids.filter fun m => (lowerCovers m).contains s).length

end Raw

def Matching.encode {N : ℕ} (p : Matching N) : Raw.Partner :=
  (List.finRange (2 * N)).map fun i => (p.partner i).val

def fromList (N : ℕ) (p : Raw.Partner) : Option (Matching N) :=
  let f : Fin (2 * N) → Fin (2 * N) := fun i =>
    ⟨p.getD i.val i.val % (2 * N), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  if p.length = 2 * N ∧ p.all (· < 2 * N) then
    if h : (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) then some ⟨f, h.1, h.2⟩ else none
  else none

def matchings (N : ℕ) : List (Matching N) := (Raw.matchings N).filterMap (fromList N)

def crosses {N : ℕ} (a b c d : Fin (2 * N)) : Prop :=
  Raw.crosses (a.val, b.val) (c.val, d.val) = true

def xing {N : ℕ} (p : Matching N) := Raw.xing p.encode

def resolutions {N : ℕ} (p : Matching N) : List (Matching N) :=
  (Raw.resolutions p.encode).filterMap (fromList N)

def Resolves {N : ℕ} (s t : Matching N) : Prop :=
  s.encode ∈ Raw.resolutions t.encode

def Covers {N : ℕ} (s t : Matching N) : Prop := Resolves s t ∧ xing s + 1 = xing t

def UncrossLE {N : ℕ} : Matching N → Matching N → Prop := Relation.ReflTransGen Resolves

def cycInterval (N j len : ℕ) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun k => Raw.step (2 * N) j k.val < len

def necklace {N : ℕ} (p : Matching N) (j : Fin (2 * N)) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun k => Raw.step (2 * N) j.val k.val < Raw.step (2 * N) j.val (p.partner k).val

def cyclicRank {N : ℕ} (p : Matching N) (W : Finset (Fin (2 * N))) : ℕ :=
  (Finset.univ.filter fun a => a < p.partner a ∧ (a ∈ W ∨ p.partner a ∈ W)).card

/-- The cyclic-rank criterion is the definition; no geometric positroid theorem is assumed. -/
def IsBasis {N : ℕ} (p : Matching N) (I : Finset (Fin (2 * N))) : Prop :=
  I.card = N ∧ ∀ j : Fin (2 * N), ∀ k : Fin (2 * N + 1),
    (I ∩ cycInterval N j.val k.val).card ≤ cyclicRank p (cycInterval N j.val k.val)

def top (N : ℕ) : Matching N where
  partner i := ⟨if i.val < N then i.val + N else i.val - N, by split_ifs <;> omega⟩
  involutive i := by
    apply Fin.ext
    simp only
    split_ifs <;> omega
  noFixed i h := by
    have h' := congrArg Fin.val h
    simp only at h'
    split_ifs at h' <;> omega

def liftable {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Prop := Raw.liftable p.encode i.val = true
def stateB {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Prop := Raw.stateB p.encode i.val = true
def stateC {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Prop := Raw.stateC p.encode i.val = true

/-- Exchange is conjugation by the adjacent transposition; it fixes state C. -/
def exchange {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Matching N :=
  let q : Fin (2 * N) := ⟨(i.val + 1) % (2 * N), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let s := Equiv.swap i q
  { partner := fun x => s (p.partner (s x))
    involutive := by
      intro x
      simp only [s, Equiv.swap_apply_self]
      rw [p.involutive ((Equiv.swap i q) x), Equiv.swap_apply_self]
    noFixed := by
      intro x h
      have h' := congrArg s h
      simp only [s, Equiv.swap_apply_self] at h'
      exact p.noFixed (s x) h' }

def fPivotP {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun k => k.val ∈ Raw.fPivotP p.encode i.val

def fPivotQ {N : ℕ} (p : Matching N) (i : Fin (2 * N)) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun k => k.val ∈ Raw.fPivotQ p.encode i.val

/-- Equality of label-gap side vectors; represented by its equivalence relation. -/
def shape {N : ℕ} (p : Matching N) (i j : Fin N) : Prop := Raw.sameShape p.encode i.val j.val = true

/-- The wrap sign is recorded before the root matrices of layer 1. -/
def wrapSign (N : ℕ) (i : Fin (2 * N)) : ℤ :=
  if i.val + 1 = 2 * N then (-1) ^ (N - 1) else 1

/-- Product indexing: (j,0) is paper column 2j+1; (j,1) is paper column 2j+2. -/
abbrev Col (N : ℕ) := Fin N × Fin 2

def colEquiv (N : ℕ) : Col N ≃ Fin (2 * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N 2))

variable {R : Type*} [CommRing R]

def lift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Col N) R :=
  fun r c => if c.2.val = 0 then (if r = c.1 then 1 else 0) + A r c.1
                         else (if r = c.1 then 1 else 0) - A r c.1

def eta (N : ℕ) : Matrix (Col N) (Col N) R :=
  Matrix.diagonal fun c => if c.2.val = 0 then 1 else -1

def linearLift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin (2 * N)) R :=
  (lift A).submatrix id (colEquiv N).symm

def plucker {N : ℕ} (M : Matrix (Fin N) (Col N) R)
    (I : Finset (Fin (2 * N))) : R :=
  if h : I.card = N then
    ((M.submatrix id (colEquiv N).symm).submatrix id (fun i => (I.orderIsoOfFin h i).val)).det
  else 0

/-- Facets start at j=0,...,N-1. These particular intervals never wrap. -/
def facet {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (j : Fin N) : R :=
  plucker (lift A) (cycInterval N j.val N)

def pairCount (N : ℕ) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin N =>
    (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N ∧
    (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ∈ cycInterval N j.val N).card

abbrev SkewVar (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}

noncomputable def genericSkew (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ) :=
  fun i j => if h : i < j then MvPolynomial.X ⟨(i,j),h⟩
    else if h : j < i then -MvPolynomial.X ⟨(j,i),h⟩ else 0

noncomputable def S (N : ℕ) : MvPolynomial (SkewVar N) ℤ :=
  ∏ j : Fin N, facet (genericSkew N) j

/-- Finite multigraph, edge order built into Fin edgeCount; a loop contributes degree two.
    Boundary labels may share a vertex. No embedding or planarity is asserted. -/
structure BGraph (N : ℕ) where
  vertexCount : ℕ
  edgeCount : ℕ
  ends : Fin edgeCount → Fin vertexCount × Fin vertexCount
  boundary : Fin N → Fin vertexCount

def BGraph.distinctBoundary {N : ℕ} (G : BGraph N) : Prop := Function.Injective G.boundary

def oddVertices {N : ℕ} (G : BGraph N) (F : Finset (Fin G.edgeCount)) : Finset (Fin G.vertexCount) :=
  Finset.univ.filter fun v =>
    (∑ e ∈ F, ((if (G.ends e).1 = v then 1 else 0) +
              (if (G.ends e).2 = v then 1 else 0))) % 2 = 1

noncomputable def Z {N : ℕ} (G : BGraph N) (T : Finset (Fin G.vertexCount)) :
    MvPolynomial (Fin G.edgeCount) ℤ :=
  ∑ F ∈ Finset.univ.powerset.filter (fun F => oddVertices G F = T),
    ∏ e ∈ F, MvPolynomial.X e

/-- Evaluation of Z by its defining sum; this form is executable over exact fields. -/
def ZValue {K : Type*} [CommRing K] {N : ℕ} (G : BGraph N)
    (T : Finset (Fin G.vertexCount)) (t : Fin G.edgeCount → K) : K :=
  ∑ F ∈ Finset.univ.powerset.filter (fun F => oddVertices G F = T), ∏ e ∈ F, t e

/-- Chart in any field, on the open set Z_empty != 0; division is total in Lean.
    The glued branch is explicitly 1, even before imposing this open condition. -/
def chart {K : Type*} [Field K] {N : ℕ} (G : BGraph N)
    (t : Fin G.edgeCount → K) : Matrix (Fin N) (Fin N) K :=
  let corr := fun i j => if G.boundary i = G.boundary j then 1 else
    ZValue G {G.boundary i, G.boundary j} t / ZValue G ∅ t
  fun i j => if i < j then (-1 : K) ^ (i.val + j.val + 1) * corr i j
    else if j < i then -((-1 : K) ^ (j.val + i.val + 1) * corr j i) else 0

end OG

namespace OG.Raw

/-- Finite certificates use indices in the recursively generated matching catalogue. -/
def adjacency (N : ℕ) (coversOnly : Bool) : List (List ℕ) :=
  let ms := matchings N
  ms.map fun p =>
    (if coversOnly then lowerCovers p else resolutions p).map fun q => ms.idxOf q

def closureTable (N : ℕ) (coversOnly : Bool) : List ℕ :=
  let ms := matchings N
  let adj := adjacency N coversOnly
  let initial := (List.range ms.length).map fun i => 1 <<< i
  (List.range (N * (N - 1) / 2 + 1)).foldl (fun table rank =>
    (List.range ms.length).foldl (fun table i =>
      if xing (ms.getD i []) == rank then
        table.set i ((adj.getD i []).foldl (fun bits j => bits ||| table.getD j 0) (1 <<< i))
      else table) table) initial

def closuresAgree (N : ℕ) : Bool := closureTable N true == closureTable N false

/-- Pairwise connectivity: the empty graph (sigma=tau) is accepted vacuously. -/
def connected (vertices : List ℕ) (adj : ℕ → ℕ → Bool) : Bool :=
  match vertices with
  | [] => true
  | a :: _ =>
    let reached := (List.range vertices.length).foldl (fun seen _ =>
      (seen ++ vertices.filter (fun b => seen.any (fun c => adj b c))).dedup) [a]
    vertices.all reached.contains

def gammaConnected (N : ℕ) : Bool :=
  let down := closureTable N true
  let adj := adjacency N true
  let ids := List.range (matchings N).length
  ids.all fun t => ids.all fun s =>
    if (down.getD t 0).testBit s then
      let vertices := (adj.getD t []).filter fun a => (down.getD a 0).testBit s
      connected vertices fun a b =>
        a != b && (adj.getD a []).any fun r =>
          (adj.getD b []).contains r && (down.getD r 0).testBit s
    else true

def liftableExists (N : ℕ) : Bool :=
  (matchings N).all fun p => p == top N || (List.range (2*N)).any (liftable p)

def trivialShapeCount (N : ℕ) : ℕ :=
  ((matchings N).filter fun p => shape p == List.range N).length

/-- This assertion records soundness only; completeness is a separate obligation. -/
def catalogueValid (N : ℕ) : Bool :=
  (matchings N).Nodup && (matchings N).all fun p =>
    p.length == 2*N && (List.range (2*N)).all fun i =>
      p.getD i (2*N) < 2*N && p.getD (p.getD i 0) (2*N) == i && p.getD i 0 != i

end OG.Raw

namespace OG
instance {N : ℕ} (p : Matching N) (I : Finset (Fin (2*N))) : Decidable (IsBasis p I) := by
  unfold IsBasis
  infer_instance
instance {N : ℕ} (p : Matching N) (i j : Fin N) : Decidable (shape p i j) := by
  unfold shape
  infer_instance
end OG

namespace OG

def skewTwo {R : Type*} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => if i < j then a else if j < i then -a else 0

/-- Alternating matrices over arbitrary commutative rings, including characteristic two. -/
def IsSkew {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Prop :=
  Aᵀ = -A ∧ ∀ i, A i i = 0

end OG
