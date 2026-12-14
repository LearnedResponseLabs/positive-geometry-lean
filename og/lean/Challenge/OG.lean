/- SPDX-License-Identifier: Apache-2.0
   Frozen layer_0 statements. Only this Challenge file may contain proof placeholders.
   Tests precede this freeze. The rank-one coatom claim is preserved as refuted.
   Finite catalogue checks do not by themselves prove completeness or closure semantics. -/
import OG.Defs

open Matrix BigOperators
namespace OG
variable {R : Type*} [CommRing R]

theorem lift_eta_lift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    lift A * eta N * (lift A)ᵀ = (2 : R) • (A + Aᵀ) := by sorry

theorem lift_isotropic {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (hA : Aᵀ = -A) :
    lift A * eta N * (lift A)ᵀ = (0 : Matrix (Fin N) (Fin N) R) := by sorry

theorem facets_two {K : Type*} [Field K] [CharZero K] (a : K) :
    facet (skewTwo a) ⟨0, by decide⟩ = 2*a ∧
    facet (skewTwo a) ⟨1, by decide⟩ = 1-a^2 ∧
    facet (skewTwo a) ⟨1, by decide⟩ + (a/2)*facet (skewTwo a) ⟨0, by decide⟩ = 1 := by sorry

theorem pair_count_sum (N : ℕ) : ∑ j : Fin N, pairCount N j = N.choose 2 := by sorry

theorem plucker_compl {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (hA : IsSkew A)
    (I : TP.Subset (2*N) N) : plucker (lift A) I.val = plucker (lift A) I.valᶜ := by sorry

theorem top_uniform (N : ℕ) (I : TP.Subset (2*N) N) : IsBasis (top N) I.val := by sorry

theorem plucker_eq_maxMinor {N : ℕ} (M : Matrix (Fin N) (Col N) R)
    (I : Finset (Fin (2*N))) :
    plucker M I = TP.maxMinor (M.submatrix id (colEquiv N).symm) I := by sorry

theorem eval_Z {K : Type*} [CommRing K] {N : ℕ} (G : BGraph N)
    (T : Finset (Fin G.vertexCount)) (t : Fin G.edgeCount → K) :
    MvPolynomial.eval₂ (Int.castRingHom K) t (Z G T) = ZValue G T t := by sorry

theorem catalogue_complete_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (p : Matching N) : p.encode ∈ Raw.matchings N := by sorry

theorem matching_counts : (matchings 1).length = 1 ∧ (matchings 2).length = 3 ∧
    (matchings 3).length = 15 ∧ (matchings 4).length = 105 := by sorry

theorem cover_counts : Raw.coverCount 1 = 0 ∧ Raw.coverCount 2 = 2 ∧
    Raw.coverCount 3 = 27 ∧ Raw.coverCount 4 = 344 := by sorry

theorem rank_two_small :
    (Raw.rankTwo 1).isEmpty = true ∧ (Raw.rankTwo 2).isEmpty = true ∧
    (Raw.rankTwo 3).length = 18 ∧ (Raw.rankTwo 3).all (· == 2) = true ∧
    (Raw.rankTwo 4).length = 502 ∧ (Raw.rankTwo 4).all (· == 2) = true := by sorry

theorem closure_tables_small :
    Raw.closuresAgree 1 = true ∧ Raw.closuresAgree 2 = true ∧
    Raw.closuresAgree 3 = true ∧ Raw.closuresAgree 4 = true := by sorry

/-- Semantic target, separate from the executable closure-table check. -/
theorem closures_agree_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (s t : Matching N) : Relation.ReflTransGen Covers s t ↔ UncrossLE s t := by sorry

theorem gamma_small : Raw.gammaConnected 1 = true ∧ Raw.gammaConnected 2 = true ∧
    Raw.gammaConnected 3 = true ∧ Raw.gammaConnected 4 = true := by sorry

/-- Original task wording, REFUTED at N=1. Never selected for a solution replay. -/
theorem top_coatoms_original : ∀ N : ℕ, 1 ≤ N → N ≤ 4 →
    (Raw.lowerCovers (Raw.top N)).length = N := by sorry

/-- Corrected statement is frozen beside the original, not substituted for it. -/
theorem top_coatoms_corrected : ∀ N : ℕ, 2 ≤ N → N ≤ 4 →
    (Raw.lowerCovers (Raw.top N)).length = N := by sorry

theorem top_coatoms_one : (Raw.lowerCovers (Raw.top 1)).length = 0 := by sorry

theorem liftable_small : Raw.liftableExists 1 = true ∧ Raw.liftableExists 2 = true ∧
    Raw.liftableExists 3 = true ∧ Raw.liftableExists 4 = true := by sorry

theorem shape_counts : Raw.trivialShapeCount 1 = 1 ∧ Raw.trivialShapeCount 2 = 2 ∧
    Raw.trivialShapeCount 3 = 8 ∧ Raw.trivialShapeCount 4 = 52 := by sorry

theorem catalogue_valid_small : Raw.catalogueValid 1 = true ∧ Raw.catalogueValid 2 = true ∧
    Raw.catalogueValid 3 = true ∧ Raw.catalogueValid 4 = true := by sorry

/- Definition equations ensure the Comparator reaches the project vocabulary.
   The complete Defs source is additionally frozen by SHA-256. -/
example (N : ℕ) (p : Matching N) : xing p = Raw.xing p.encode := rfl
example (N : ℕ) (s t : Matching N) : Covers s t ↔ Resolves s t ∧ xing s + 1 = xing t := Iff.rfl
example (N : ℕ) : @UncrossLE N = Relation.ReflTransGen Resolves := rfl
example (N : ℕ) (A : Matrix (Fin N) (Fin N) R) (r : Fin N) (c : Col N) :
    lift A r c = if c.2.val = 0 then (if r = c.1 then 1 else 0) + A r c.1
      else (if r = c.1 then 1 else 0) - A r c.1 := rfl
example (N : ℕ) : eta N (R := R) = Matrix.diagonal (fun c : Col N => if c.2.val = 0 then 1 else -1) := rfl
example (N : ℕ) (i : Fin (2*N)) : wrapSign N i =
    if i.val + 1 = 2*N then (-1 : ℤ)^(N-1) else 1 := rfl
example (N : ℕ) : S N = ∏ j : Fin N, facet (genericSkew N) j := rfl
example (N : ℕ) (G : BGraph N) (T : Finset (Fin G.vertexCount)) :
    Z G T = ∑ F ∈ Finset.univ.powerset.filter (fun F => oddVertices G F = T),
      ∏ e ∈ F, MvPolynomial.X e := rfl
end OG

/- Layer 1, 2026-10-14. Test receipts precede statement freeze. -/

namespace OG.L1

def next {N : ℕ} (i : Fin (2*N)) : Fin (2*N) :=
  ⟨(i.val+1) % (2*N), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def before {N : ℕ} (p a b : Fin (2*N)) : Prop :=
  Raw.step (2*N) p.val a.val < Raw.step (2*N) p.val b.val

def arc {N : ℕ} (a b : Fin (2*N)) : Finset (Fin (2*N)) :=
  Finset.univ.filter fun x => 0 < Raw.step (2*N) a.val x.val ∧
    Raw.step (2*N) a.val x.val < Raw.step (2*N) a.val b.val

def joins {N : ℕ} (t : Matching N) (U V : Finset (Fin (2*N))) : ℕ :=
  (Finset.univ.filter fun a => a < t.partner a ∧
    ((a ∈ U ∧ t.partner a ∈ V) ∨ (a ∈ V ∧ t.partner a ∈ U))).card

def Adjacent {N : ℕ} (s t : Matching N) : Prop :=
  ∃ i, liftable s i ∧ t = exchange s i

/-- Choices are allowed only before an adjacent cover is reached. -/
def ValidRaises {N : ℕ} (s t : Matching N) : List (Fin (2*N)) → Prop
  | [] => True
  | i :: rest => ¬ Adjacent s t ∧ liftable s i ∧
      ValidRaises (exchange s i) (exchange t i) rest

def raised {N : ℕ} (s : Matching N) (is : List (Fin (2*N))) : Matching N :=
  is.foldl exchange s

/-- Endpoints are in the same crossing component if they can be joined by
    same-chord or crossing-chord steps. -/
def CrossingStep {N : ℕ} (t : Matching N) (a b : Fin (2*N)) : Prop :=
  t.partner a = b ∨ crosses a (t.partner a) b (t.partner b)

def CrossingReach {N : ℕ} (t : Matching N) := Relation.ReflTransGen (CrossingStep t)
def CrossingConnected {N : ℕ} (t : Matching N) : Prop := ∀ a b, CrossingReach t a b

noncomputable def component {N : ℕ} (t : Matching N) (a : Fin (2*N)) :
    Finset (Fin (2*N)) := by
  classical
  exact Finset.univ.filter (CrossingReach t a)
noncomputable def componentCount {N : ℕ} (t : Matching N) : ℕ := by
  classical
  exact (Finset.univ.image (component t)).card

/-- Sign for sorting the column word sorted(K) ++ [a,b]. Its inversion
    count is #{z in K : a<z} + #{z in K : b<z} + [b<a]. -/
def pairSign {m : ℕ} (K : Finset (Fin m)) (a b : Fin m) : ℤ :=
  (-1) ^ ((K.filter (a < ·)).card + (K.filter (b < ·)).card + if b < a then 1 else 0)

noncomputable def orientedMinor {R : Type*} [CommRing R] {k m : ℕ}
    (X : Matrix (Fin k) (Fin m) R) (K : Finset (Fin m)) (a b : Fin m) : R :=
  (pairSign K a b : R) * TP.maxMinor X (insert a (insert b K))

/-- Certificate includes every cardinality, membership and distinctness condition. -/
def SyncCertificate {N : ℕ} (s t : Matching N) (i : Fin (2*N)) : Prop :=
  fPivotP t i = fPivotP s i ∨
  ∃ (K : Finset (Fin (2*N))) (x y : Fin (2*N)),
    K.card + 2 = N ∧ i ≠ next i ∧ i ≠ x ∧ i ≠ y ∧
    next i ≠ x ∧ next i ≠ y ∧ x ≠ y ∧
    i ∉ K ∧ next i ∉ K ∧ x ∉ K ∧ y ∉ K ∧
    fPivotP t i = insert i (insert x K) ∧ fPivotP s i = insert i (insert y K) ∧
    (¬ IsBasis (exchange t i) (insert i (insert (next i) K)) ∨
     ¬ IsBasis (exchange t i) (insert x (insert y K)))

/-- Concrete controls decode checked partner lists, with a total default. -/
def decoded (N : ℕ) (xs : List ℕ) : Matching N := (fromList N xs).getD (top N)

def pRho : Matching 6 := decoded 6 [3,4,5,0,1,2,9,10,11,6,7,8]
def pTau : Matching 6 := decoded 6 [3,7,5,0,10,2,9,1,11,6,4,8]

end OG.L1

namespace OG
open L1

/-- lem:r4-resolution, the displayed smoothing in the fixed linear order. -/
theorem resolution_drop {N : ℕ} (s t : Matching N) (x y z w : Fin (2*N))
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (htx : t.partner x = z) (hty : t.partner y = w)
    (hsx : s.partner x = y) (hsz : s.partner z = w)
    (hrest : ∀ v, v ∉ ({x,y,z,w} : Finset (Fin (2*N))) → s.partner v = t.partner v) :
    xing t - xing s = 1 + 2 * joins t (arc y z) (arc w x) := by sorry

theorem trichotomy {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    (liftable t i → before i (next i) (t.partner (next i)) ∧
      before i (t.partner (next i)) (t.partner i) ∧
      xing (exchange t i) = xing t + 1 ∧ Covers t (exchange t i)) ∧
    (stateB t i → before i (next i) (t.partner i) ∧
      before i (t.partner i) (t.partner (next i)) ∧
      xing (exchange t i) + 1 = xing t ∧ Covers (exchange t i) t) ∧
    (liftable t i ↔ stateB (exchange t i) i) := by sorry

theorem liftable_exists {N : ℕ} (t : Matching N) (h : t ≠ top N) :
    ∃ i, liftable t i := by sorry

theorem necklace_liftable {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hi : liftable t i) :
    i ∈ necklace t i ∧ next i ∈ necklace t i ∧
    t.partner i ∉ necklace t i ∧ t.partner (next i) ∉ necklace t i ∧
    necklace t (next i) = insert (t.partner i) ((necklace t i).erase i) ∧
    necklace t (next (next i)) =
      insert (t.partner i) (insert (t.partner (next i)) (((necklace t i).erase i).erase (next i))) := by sorry

/-- Only IsBasis of the matching positroid is asserted; arbitrary matroids and
    positroid envelopes are outside the layer-0 interface. -/
theorem forced_pivot {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    IsBasis t (fPivotP t i) ∧ ¬ IsBasis t (fPivotQ t i) ∧
    fPivotQ t i = necklace (exchange t i) (next i) ∧
    IsBasis (exchange t i) (fPivotP t i) := by sorry

theorem bc_nonbasis {N : ℕ} (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i) :
    ¬ IsBasis t (fPivotQ s i) := by sorry

theorem sync_certificate {N : ℕ} (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i) :
    SyncCertificate s t i := by sorry

/-- The signs are pairSign(K,a,b)*pairSign(K,c,d), minus the analogous
    (a,c)(b,d) product, plus the (a,d)(b,c) product. -/
theorem plucker_three_term {R : Type*} [CommRing R] {k m : ℕ}
    (X : Matrix (Fin k) (Fin m) R) (K : Finset (Fin m)) (a b c d : Fin m)
    (hK : K.card + 2 = k) (ha : a ∉ K) (hb : b ∉ K) (hc : c ∉ K) (hd : d ∉ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orientedMinor X K a b * orientedMinor X K c d -
      orientedMinor X K a c * orientedMinor X K b d +
      orientedMinor X K a d * orientedMinor X K b c = 0 := by sorry

/-- Matrices only: no stratum, closure, saturation or descent is asserted. -/
theorem bc_chart_i {R : Type*} [CommRing R] {N : ℕ}
    (X : Matrix (Fin N) (Fin (2*N)) R) (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i)
    (hvan : ∀ I : Finset (Fin (2*N)), ¬ IsBasis (exchange t i) I → TP.maxMinor X I = 0) :
    TP.maxMinor X (fPivotQ t i) * TP.maxMinor X (fPivotP s i) =
      TP.maxMinor X (fPivotP t i) * TP.maxMinor X (fPivotQ s i) := by sorry

/-- Availability, all choices preserve covers, universal path bound, and
    existence of a terminal adjacent cover. -/
theorem cover_lifting {N : ℕ} (s t : Matching N) (hst : Covers s t) :
    (¬ Adjacent s t → (∃ i, liftable s i) ∧
      ∀ i, liftable s i → liftable t i ∧ Covers (exchange s i) (exchange t i)) ∧
    (∀ is, ValidRaises s t is → Covers (raised s is) (raised t is) ∧
      is.length ≤ N.choose 2 - 1 - xing s) ∧
    (∃ is, ValidRaises s t is ∧ Adjacent (raised s is) (raised t is)) := by sorry

theorem adjacent_crossing {N : ℕ} (t : Matching N) (hN : 2 ≤ N)
    (hc : CrossingConnected t) : ∃ i, stateB t i := by sorry

theorem A_empty_iff_top {N : ℕ} (t : Matching N) :
    (∀ i, ¬ liftable t i) ↔ t = top N := by sorry

theorem lowering_components {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hc : CrossingConnected t) (hi : stateB t i) :
    (componentCount (exchange t i) = 1 ∨ componentCount (exchange t i) = 2) ∧
    (componentCount (exchange t i) = 2 → ¬ CrossingReach (exchange t i) i (next i)) := by sorry

/-- Finite regression for the failed criterion (P), on the original IsBasis. -/
theorem P_refutation :
    Covers L1.pRho L1.pTau ∧
    liftable L1.pRho (5 : Fin 12) ∧ liftable L1.pTau (5 : Fin 12) ∧
    liftable L1.pRho (11 : Fin 12) ∧ liftable L1.pTau (11 : Fin 12) ∧
    ¬ IsBasis L1.pRho (fPivotP L1.pTau (5 : Fin 12)) ∧
    ¬ IsBasis L1.pRho (fPivotP L1.pTau (11 : Fin 12)) := by sorry

/-- Rank-two base case, with arbitrary column labels in increasing order. -/
theorem plucker_three_term_rank_two {R : Type*} [CommRing R] {m : ℕ}
    (X : Matrix (Fin 2) (Fin m) R) (a b c d : Fin m)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    TP.maxMinor X {a,b} * TP.maxMinor X {c,d} -
    TP.maxMinor X {a,c} * TP.maxMinor X {b,d} +
    TP.maxMinor X {a,d} * TP.maxMinor X {b,c} = 0 := by sorry

/-- The cover hypothesis cannot be weakened to comparability. -/
theorem nonbasis_comparability_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [3,5,4,0,2,1]
    UncrossLE s t ∧ ¬ Covers s t ∧ liftable s (1 : Fin 6) ∧
      liftable t (1 : Fin 6) ∧ IsBasis t (fPivotQ s (1 : Fin 6)) := by sorry

theorem forced_pivot_stateB_control :
    stateB (top 2) (0 : Fin 4) ∧ IsBasis (top 2) (fPivotQ (top 2) (0 : Fin 4)) := by sorry

/-- At a genuine cover, distinct P pivots defeat the uniform certificate:
    every candidate residual n-set is a basis of the top matching. -/
theorem sync_uniform_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      fPivotP t (0 : Fin 6) ≠ fPivotP s (0 : Fin 6) ∧
      (∀ I : Finset (Fin 6), I.card = 3 → IsBasis (top 3) I) := by sorry

/-- The middle-minus-sign mutant fails with value 8. -/
theorem plucker_sign_control :
    let X : Matrix (Fin 2) (Fin 4) ℤ := ![![1,1,1,1], ![1,2,3,4]]
    TP.maxMinor X {0,1} * TP.maxMinor X {2,3} +
    TP.maxMinor X {0,2} * TP.maxMinor X {1,3} +
    TP.maxMinor X {0,3} * TP.maxMinor X {1,2} = 8 := by sorry

/-- No nonbasis-vanishing hypothesis: the two products are 32 and 36. -/
theorem bc_chart_unconstrained_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![1,1,1,1,1,1], ![1,2,3,4,5,6], ![1,4,9,16,25,36]]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) = 32 ∧
      TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) = 36 := by sorry

end OG

/- Layer-1 additive clause export, 2026-10-14. No stronger forced-pivot claim. -/
namespace OG
theorem forced_pivot_basis {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    IsBasis t (fPivotP t i) := by sorry
end OG

/- Layer-1 additive algebra target, 2026-10-14. Ordered row replacement form.
   This does not discharge the sorted-minor sign transport in plucker_three_term. -/
namespace OG
theorem plucker_three_term_rows {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i j : Fin k) (hij : i ≠ j)
    (a b c d : Fin k → R) :
    ((M.updateRow i a).updateRow j b).det * ((M.updateRow i c).updateRow j d).det -
    ((M.updateRow i a).updateRow j c).det * ((M.updateRow i b).updateRow j d).det +
    ((M.updateRow i a).updateRow j d).det * ((M.updateRow i b).updateRow j c).det = 0 := by sorry
end OG

/- Layer-1B control statements, 2026-10-14. -/
namespace OG
open L1
theorem sorted_sign_control :
    let X : Matrix (Fin 3) (Fin 5) ℤ :=
      ![![1,1,1,1,1], ![1,2,3,4,5], ![1,4,9,16,25]]
    TP.maxMinor X {0,2,3} * TP.maxMinor X {1,2,4} -
      TP.maxMinor X {0,1,2} * TP.maxMinor X {2,3,4} +
      TP.maxMinor X {0,2,4} * TP.maxMinor X {1,2,3} = 64 := by sorry

theorem resolution_spectator_control :
    xing (L1.decoded 3 [3,4,5,0,1,2]) - xing (L1.decoded 3 [1,0,5,4,3,2]) = 3 := by sorry

theorem trichotomy_direction_control :
    xing (exchange (top 2) (0 : Fin 4)) = 0 ∧ xing (top 2) = 1 := by sorry

theorem liftable_top_control : ∀ i : Fin 4, ¬ liftable (top 2) i := by sorry

theorem A_empty_nontop_control : liftable (L1.decoded 2 [1,0,3,2]) (1 : Fin 4) := by sorry

theorem adjacent_rank_one_control : CrossingConnected (top 1) ∧ ∀ i : Fin 2, ¬ stateB (top 1) i := by sorry

theorem lowering_split_control : componentCount (exchange (top 2) (0 : Fin 4)) = 2 := by sorry

end OG

/- Additional layer-1B controls, 2026-10-14. -/
namespace OG
theorem bc_upper_liftable_control :
    let s := L1.decoded 2 [3,2,1,0]
    Covers s (top 2) ∧ liftable s (0 : Fin 4) ∧
      ¬ liftable (top 2) (0 : Fin 4) ∧ IsBasis (top 2) (fPivotQ s (0 : Fin 4)) := by sorry

theorem sync_residual_branch_control :
    IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6)) {0,1,2} ∧
    ¬ IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6)) {2,3,4} ∧
    ¬ IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (4 : Fin 6)) {0,4,5} ∧
    IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (4 : Fin 6)) {0,1,2} := by sorry

theorem bc_chart_scaled_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![2,1,1,1,1,1], ![2,2,3,4,5,6], ![2,4,9,16,25,36]]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) = 64 ∧
      TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) = 72 := by sorry

end OG

/- Layer-1B R4 control, 2026-10-14. -/
namespace OG
open L1
theorem r4_stop_control :
    let s := decoded 2 [3,2,1,0]
    Covers s (top 2) ∧ Adjacent s (top 2) ∧ liftable s (0 : Fin 4) ∧
      ¬ liftable (top 2) (0 : Fin 4) ∧
      ¬ Covers (exchange s (0 : Fin 4)) (exchange (top 2) (0 : Fin 4)) := by sorry
end OG

/- Layer-1B complementary-minor control, 2026-10-14. -/
namespace OG
theorem complement_skew_control :
    let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
    plucker (lift A) {0} = 3 ∧ plucker (lift A) {1} = -1 := by sorry
end OG
