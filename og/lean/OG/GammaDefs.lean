/- SPDX-License-Identifier: Apache-2.0
   Additive semantic specification; the original layer-0 freeze is unchanged. -/
import OG.Defs
namespace OG

def GammaVertex {N : ℕ} (sigma tau rho : Matching N) : Prop :=
  Covers rho tau ∧ UncrossLE sigma rho

def GammaEdge {N : ℕ} (sigma a b : Matching N) : Prop :=
  a ≠ b ∧ ∃ rho, Covers rho a ∧ Covers rho b ∧ UncrossLE sigma rho

/-- Pairwise connectivity on the interval's coatoms; empty graphs are vacuous. -/
def GammaConnected {N : ℕ} (sigma tau : Matching N) : Prop :=
  ∀ a, GammaVertex sigma tau a → ∀ b, GammaVertex sigma tau b →
    Relation.ReflTransGen (fun x y =>
      GammaVertex sigma tau x ∧ GammaVertex sigma tau y ∧ GammaEdge sigma x y) a b
end OG
