/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSevenPath
import Laminar.RealizeSevenStar

noncomputable section
open Classical
namespace Laminar

def realizeAttach7 (G : Finset (Fin 6)) : Finset (Finset (Fin 7)) :=
  insert (insert (Fin.last 6) (G.map Fin.castSuccEmb)) (realizeBook6.image (Finset.map Fin.castSuccEmb))

def realizeNorm7_0 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![1,0,2,3,4,6,5] (by decide +kernel)
def realizeNorm7_1 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![1,3,4,0,2,6,5] (by decide +kernel)
def realizeNorm7_2 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![1,0,5,4,3,6,2] (by decide +kernel)
def realizeNorm7_3 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![0,1,2,3,4,6,5] (by decide +kernel)
def realizeNorm7_4 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![0,3,4,1,2,6,5] (by decide +kernel)
def realizeNorm7_5 : Equiv.Perm (Fin 7) := Equiv.ofBijective ![0,1,5,4,3,6,2] (by decide +kernel)

def realizeNorm7 : Fin 6 → Equiv.Perm (Fin 7) := ![realizeNorm7_0,realizeNorm7_1,realizeNorm7_2,realizeNorm7_3,realizeNorm7_4,realizeNorm7_5]

lemma realize_normal7 (G : Finset (Fin 6)) (hG : G.card = 3)
    (hu : ∃! T, T ∈ realizeBook6 ∧ G ⊆ T) (hn : ¬ ∃ a b, IsSpine (realizeAttach7 G) a b) :
    ∃ j : Fin 6, realizeAttach7 G = relabelTiles (realizeNorm7 j) realizePath7Tiles ∨
      realizeAttach7 G = relabelTiles (realizeNorm7 j) realizeStar7Tiles := by
  exact (by
    unfold ExistsUnique IsSpine realizeAttach7 realizeBook6 relabelTiles realizeNorm7
      realizePath7Tiles realizeStar7Tiles realizeNorm7_0 realizeNorm7_1 realizeNorm7_2 realizeNorm7_3 realizeNorm7_4 realizeNorm7_5
    decide +kernel : ∀ G : Finset (Fin 6), G.card = 3 →
      (∃! T, T ∈ realizeBook6 ∧ G ⊆ T) → (¬ ∃ a b, IsSpine (realizeAttach7 G) a b) →
      ∃ j : Fin 6, realizeAttach7 G = relabelTiles (realizeNorm7 j) realizePath7Tiles ∨
        realizeAttach7 G = relabelTiles (realizeNorm7 j) realizeStar7Tiles) G hG hu hn

end Laminar
