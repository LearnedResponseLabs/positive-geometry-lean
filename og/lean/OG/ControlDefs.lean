/- SPDX-License-Identifier: Apache-2.0
   Deliberately defective constructions, isolated from solution definitions. -/
import OG.Defs
namespace OG.Control
open Matrix BigOperators

def allResolutionCount (N : ℕ) : ℕ := ((Raw.matchings N).map fun p => (Raw.resolutions p).length).sum

def duplicateLift {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Col N) R := fun i c => (if i = c.1 then 1 else 0) + A i c.1

def star : BGraph 4 where
  vertexCount := 4
  edgeCount := 3
  ends := fun e => (⟨e.val, by omega⟩, ⟨3, by decide⟩)
  boundary := fun i => ⟨if i.val = 0 then 0 else i.val - 1, by split_ifs <;> omega⟩

def starValues : Fin 3 → ℚ := fun e => if e.val = 0 then 1/2 else if e.val = 1 then 1/3 else 1/5

def literalChart {N : ℕ} (G : BGraph N) (t : Fin G.edgeCount → ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  fun i j => if i < j then (-1 : ℚ)^(i.val+j.val+1) *
    ZValue G {G.boundary i,G.boundary j} t / ZValue G ∅ t
  else if j < i then -((-1 : ℚ)^(j.val+i.val+1) *
    ZValue G {G.boundary j,G.boundary i} t / ZValue G ∅ t) else 0

def starIndex : Finset (Fin 8) := {⟨1,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩}

/-- Two disjoint chains 0<1<3<5 and 0<2<4<5. -/
def plantAdj : ℕ → List ℕ
  | 5 => [3,4]
  | 3 => [1]
  | 4 => [2]
  | 1 => [0]
  | 2 => [0]
  | _ => []

def plantDown (t : ℕ) : List ℕ :=
  match t with
  | 5 => [0,1,2,3,4,5]
  | 3 => [0,1,3]
  | 4 => [0,2,4]
  | 1 => [0,1]
  | 2 => [0,2]
  | _ => [0]

def plantGamma : Bool :=
  let vertices := (plantAdj 5).filter fun a => (plantDown a).contains 0
  Raw.connected vertices fun a b => a != b && (plantAdj a).any fun r =>
    (plantAdj b).contains r && (plantDown r).contains 0
end OG.Control
