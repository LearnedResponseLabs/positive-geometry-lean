/- Ordered-minor and network interfaces. Mathematical sources: Postnikov §§2–5,
   Lusztig §2. LeanLGV definitions are reused through the pinned source link;
   its original Apache-2.0 notices are preserved at that source.
   PaperLib rebase, stage C1: `index`, `minor`, `TotallyNonneg`, `TotallyPos` and `maxMinor` are
   Mathlib's and PaperLib's definitions under the old names; `Subset` is Mathlib's
   `Set.powersetCard (Fin n) k` up to `rfl`. Each equals its former
   definition (frozen as `TP.Old.X` in `TP/Old/Defs.lean`; `TP.X_eq_old` in `TP/DefsEqOld.lean`).
   Stage C2: `jacobiX` and `jacobiY` are PaperLib's elementary bidiagonal matrices; `pivotSchur`
   stays lean_tp's own (PaperLib's Schur complement is over `ℝ` only), with its bridge lemmas in
   `TP/C2DefsEqOld.lean`.
   Stage C6: `Network.pathMatrix` (and `TP.pathTotal`, `TP/LeInversePaths.lean`) are TauCeti's
   `totalPathWeight` under the old names, with the acyclicity proof `quiver_isAcyclic_of_rank`; each
   equals its former definition (frozen in `TP/Old/C6Defs.lean`; `X_eq_old` in `TP/C6DefsEqOld.lean`). -/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Hom.PowersetCard
import PaperLib.LinearAlgebra.Determinant.CauchyBinet
import PaperLib.Analysis.TotalPositivity.Basic
import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.BidiagonalFactorization
import LGV.Quiver.Network
import PaperLib.Combinatorics.Network.GesselViennot

noncomputable section
open scoped BigOperators
namespace TP

/-- The `k`-subsets of `Fin n`: definitionally Mathlib's `Set.powersetCard (Fin n) k` as a type
(`Subset_eq_powersetCard`). Spelled as the subtype, so that the membership proof is the card
equation: written as `Set.powersetCard`, membership proofs inside frozen challenge definitions
no longer elaborate (stage C1, finding F1). -/
abbrev Subset (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

theorem Subset_eq_powersetCard (n k : ℕ) : Subset n k = ↥(Set.powersetCard (Fin n) k) := rfl

/-- The increasing enumeration of a `k`-subset: Mathlib's `Set.powersetCard.ofFinEmbEquiv.symm`. -/
def index {n k : ℕ} (s : Subset n k) (i : Fin k) : Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm s i

/-- The minor on sorted rows `I` and sorted columns `J`: PaperLib's `submatrixPowersetCard`. -/
def minor {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Subset m k) (J : Subset n k) : R :=
  (A.submatrixPowersetCard I J).det

/-- Total nonnegativity: PaperLib's `Matrix.IsTotallyNonnegRect`. -/
def TotallyNonneg {R : Type*} [CommRing R] [PartialOrder R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  A.IsTotallyNonnegRect

/-- Total positivity: PaperLib's `Matrix.IsTotallyPositive`. -/
def TotallyPos {R : Type*} [CommRing R] [PartialOrder R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  A.IsTotallyPositive

/-! Stage C1: the former bodies of the definitions above, over the current names. -/

theorem index_eq_old_body {n k : ℕ} (s : Subset n k) (i : Fin k) :
    index s i = s.1.orderIsoOfFin s.2 i := rfl

/-- Inside `namespace TP`, `simp` takes the new enumeration to the former body of `index`. -/
@[scoped simp] theorem ofFinEmbEquiv_symm_apply_old_body {n k : ℕ} (s : Subset n k) (i : Fin k) :
    Set.powersetCard.ofFinEmbEquiv.symm s i = s.1.orderIsoOfFin s.2 i :=
  rfl

theorem minor_eq_old_body {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Subset m k) (J : Subset n k) :
    minor A I J = (A.submatrix (index I) (index J)).det := rfl

theorem totallyNonneg_iff_old_body {R : Type*} [CommRing R] [PartialOrder R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    TotallyNonneg A ↔ ∀ k (I : Subset m k) (J : Subset n k), 0 ≤ minor A I J := by
  constructor
  · intro h k I J
    exact h (Set.powersetCard.ofFinEmbEquiv.symm I).strictMono
      (Set.powersetCard.ofFinEmbEquiv.symm J).strictMono
  · intro h k rows cols hr hc
    have := h k (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono rows hr))
      (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono cols hc))
    simpa [minor, Matrix.submatrixPowersetCard] using this

theorem totallyPos_iff_old_body {R : Type*} [CommRing R] [PartialOrder R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    TotallyPos A ↔ ∀ k (I : Subset m k) (J : Subset n k), 0 < minor A I J := by
  constructor
  · intro h k I J
    exact h (Set.powersetCard.ofFinEmbEquiv.symm I).strictMono
      (Set.powersetCard.ofFinEmbEquiv.symm J).strictMono
  · intro h k rows cols hr hc
    have := h k (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono rows hr))
      (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono cols hc))
    simpa [minor, Matrix.submatrixPowersetCard] using this

/-- The elementary upper bidiagonal generator `1 + a E_{i, i+1}`: PaperLib's `upperBidiagElem`. -/
def jacobiX {R : Type*} [DecidableEq R] [CommRing R] {n : ℕ}
    (i : Fin n) (a : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  PaperLib.Matrix.upperBidiagElem (n+1) i a

/-- The elementary lower bidiagonal generator `1 + a E_{i+1, i}`: PaperLib's `lowerBidiagElem`. -/
def jacobiY {R : Type*} [DecidableEq R] [CommRing R] {n : ℕ}
    (i : Fin n) (a : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  PaperLib.Matrix.lowerBidiagElem (n+1) i a

/-! Stage C2: the former bodies of `jacobiX` and `jacobiY`, over the current names. -/

theorem jacobiX_eq_transvection {R : Type*} [DecidableEq R] [CommRing R] {n : ℕ}
    (i : Fin n) (a : R) : jacobiX i a = Matrix.transvection i.castSucc i.succ a := by
  rw [jacobiX, PaperLib.Matrix.upperBidiagElem_of_lt (by omega)]
  rfl

theorem jacobiX_eq_old_body {R : Type*} [DecidableEq R] [CommRing R] {n : ℕ}
    (i : Fin n) (a : R) :
    jacobiX i a = 1 + Matrix.of (fun r c => if r = i.castSucc ∧ c = i.succ then a else 0) := by
  rw [jacobiX_eq_transvection]
  ext r c
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.of_apply, Matrix.single_apply]
  congr 1
  by_cases h1 : r = i.castSucc <;> by_cases h2 : c = i.succ <;> simp [h1, h2, eq_comm]

theorem jacobiY_eq_old_body {R : Type*} [DecidableEq R] [CommRing R] {n : ℕ}
    (i : Fin n) (a : R) : jacobiY i a = (jacobiX i a).transpose := by
  rw [jacobiY, jacobiX, PaperLib.Matrix.upperBidiagElem_transpose]

def IsGenerator {R : Type*} [DecidableEq R] [CommRing R] [PartialOrder R]
    {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Prop :=
  (∃ i a, 0 ≤ a ∧ A = jacobiX i a) ∨
  (∃ i a, 0 ≤ a ∧ A = jacobiY i a) ∨
  (∃ d : Fin (n+1) → R, (∀ i, 0 < d i) ∧ A = Matrix.diagonal d)

/-- The decreasing rank is an explicit acyclicity witness. Parallel arrows allowed. -/
structure Network (R V : Type*) [Quiver V] where
  rank : V → ℕ
  decreases : ∀ {a b : V}, (a ⟶ b) → rank b < rank a
  weight : ∀ {a b : V}, (a ⟶ b) → R

def Network.endpoints {R V : Type*} [Quiver V] (N : Network R V)
    {k : ℕ} (s t : Fin k → V) : LGV.RankedQuiverNetwork R V (Fin k) where
  source := s
  sink := t
  rank := N.rank
  rank_decreases := N.decreases
  edgeWeight := N.weight

def Nonpermutable {R V : Type*} [CommRing R] [Quiver V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {k : ℕ}
    (N : LGV.RankedQuiverNetwork R V (Fin k)) : Prop :=
  ∀ f : N.toFinitePathNetwork.SignedPathFamily, N.SignedVertexDisjoint f → f.1 = 1

/-- Stage C6: a quiver whose arrows strictly decrease a natural-valued rank is acyclic, in TauCeti's sense
(`TauCeti.Quiver.IsAcyclic`, for the arrow family `fun x y => x ⟶ y` of the quiver), at any arrow universe. It is
the acyclicity proof TauCeti's `totalPathWeight` takes in `Network.pathMatrix` and `pathTotal`. -/
theorem quiver_isAcyclic_of_rank {V : Type*} [Quiver V] (rank : V → ℕ)
    (h : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) :
    @TauCeti.Quiver.IsAcyclic V ⟨fun x y : V => x ⟶ y⟩ := by
  intro a p
  have hl := Quiver.Path.length_add_rank_le (V := V) rank h p
  exact (Quiver.Path.length_eq_zero_iff p).1 (by omega)

/-- Stage C6: the path sum of a ranked quiver network over a commutative semiring is TauCeti's `totalPathWeight`
from the source to the sink, for any acyclicity proof (stage A's `bridge_lgv_pathSum`, proved again here). -/
theorem pathSum_eq_totalPathWeight {R V ι : Type*} [CommSemiring R] [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (N : LGV.RankedQuiverNetwork R V ι)
    (hacyc : @TauCeti.Quiver.IsAcyclic V ⟨fun x y : V => x ⟶ y⟩) (i j : ι) :
    N.pathSum i j =
      TauCeti.totalPathWeight hacyc (fun x y (e : x ⟶ y) => N.edgeWeight e) (N.source i) (N.sink j) := by
  rw [TauCeti.totalPathWeight_def, TauCeti.arrowWalkFinset_def]
  unfold LGV.RankedQuiverNetwork.pathSum
  simp only
  congr 1
  · congr 1; exact Subsingleton.elim _ _
  · funext p
    exact (TauCeti.pathWeight_eq_quiverWeight (fun x y (e : x ⟶ y) => N.edgeWeight e) p).symm

/-- The path matrix: entry `(i, j)` is TauCeti's `totalPathWeight` from `s i` to `t j` (stage C6). -/
def Network.pathMatrix {R V : Type*} [CommRing R] [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (N : Network R V)
    {m n : ℕ} (s : Fin m → V) (t : Fin n → V) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j =>
    TauCeti.totalPathWeight (quiver_isAcyclic_of_rank N.rank N.decreases) (fun x y (e : x ⟶ y) => N.weight e)
      (s i) (t j)

/-- Stage C6: the former body of `Network.pathMatrix`, entrywise path sums of one-source, one-sink networks. -/
theorem Network.pathMatrix_eq_old_body {R V : Type*} [CommRing R] [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (N : Network R V)
    {m n : ℕ} (s : Fin m → V) (t : Fin n → V) :
    N.pathMatrix s t = fun i j => (N.endpoints (fun _ : Fin 1 => s i) (fun _ => t j)).pathSum 0 0 := by
  funext i j
  exact (pathSum_eq_totalPathWeight (N.endpoints (fun _ : Fin 1 => s i) (fun _ => t j))
    (quiver_isAcyclic_of_rank N.rank N.decreases) 0 0).symm

/-- All ordered endpoint restrictions are nonpermutable. This is a combinatorial
    hypothesis, not a formal topological planarity assertion. -/
def OrderedNonpermutable {R V : Type*} [CommRing R] [Quiver V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] (N : Network R V)
    {m n : ℕ} (s : Fin m → V) (t : Fin n → V) : Prop :=
  ∀ k (I : Subset m k) (J : Subset n k),
    Nonpermutable (N.endpoints (s ∘ index I) (t ∘ index J))

/-- Alternation of two chords in the cyclic order induced by the finite line. -/
def Crosses {n : ℕ} (a b c d : Fin n) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

instance {n : ℕ} (a b c d : Fin n) : Decidable (Crosses a b c d) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

structure BoundaryNetwork (R V : Type*) [Quiver V] (n k : ℕ) extends Network R V where
  boundary : Fin n → V
  boundary_injective : Function.Injective boundary
  sources : Subset n k
  no_incoming : ∀ i ∈ sources.1, ∀ v, IsEmpty (v ⟶ boundary i)
  no_outgoing : ∀ i ∉ sources.1, ∀ v, IsEmpty (boundary i ⟶ v)

/-- Chords with alternating endpoints force an intersection of directed paths. -/
def BoundaryNetwork.CrossingObstruction {R V : Type*} [Quiver V] [DecidableEq V]
    {n k : ℕ} (N : BoundaryNetwork R V n k) : Prop :=
  ∀ a ∈ N.sources.1, ∀ c ∈ N.sources.1, ∀ b ∉ N.sources.1, ∀ d ∉ N.sources.1,
    Crosses a b c d → ∀ (p : Quiver.Path (N.boundary a) (N.boundary b))
      (q : Quiver.Path (N.boundary c) (N.boundary d)),
        ¬ LGV.RankedQuiverNetwork.VertexDisjoint p q

/-- Number of sources strictly between the two boundary labels in the linear order. -/
def sourceBetween {n k : ℕ} (I : Subset n k) (a b : Fin n) : ℕ :=
  (I.1.filter fun x => min a b < x ∧ x < max a b).card

/-- Source columns are the identity; remaining entries carry the boundary sign. -/
def boundaryMatrix {R V : Type*} [CommRing R] [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {n k : ℕ} (N : BoundaryNetwork R V n k) :
    Matrix (Fin k) (Fin n) R := fun r j =>
  if j ∈ N.sources.1 then (if index N.sources r = j then 1 else 0)
  else (-1 : R) ^ sourceBetween N.sources (index N.sources r) j *
    N.toNetwork.pathMatrix (N.boundary ∘ index N.sources) N.boundary r j

/-- The maximal minor on columns `J`: PaperLib's `Matrix.pluckerMinor` along the increasing
enumeration of `J`, and the junk value `0` off cardinality `k`. -/
def maxMinor {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (J : Finset (Fin n)) : R :=
  if h : J.card = k then A.pluckerMinor (J.orderEmbOfFin h) else 0

theorem maxMinor_eq_old_body {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (J : Finset (Fin n)) :
    maxMinor A J = if h : J.card = k then (A.submatrix id (index ⟨J,h⟩)).det else 0 := rfl

/-- Inside `namespace TP`, `simp` takes the Plücker minor along the increasing enumeration to the
former body of `maxMinor`. -/
@[scoped simp] theorem pluckerMinor_orderEmbOfFin_old_body {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (J : Finset (Fin n)) (h : J.card = k) :
    A.pluckerMinor (J.orderEmbOfFin h) = (A.submatrix id (index ⟨J,h⟩)).det := rfl

def crossingNumber {n r : ℕ} (K L : Subset n r) (σ : Equiv.Perm (Fin r)) : ℕ :=
  (Finset.univ.filter fun ij : Fin r × Fin r => ij.1 < ij.2 ∧
    Crosses (index K ij.1) (index L (σ ij.1)) (index K ij.2) (index L (σ ij.2))).card

/-- Schur complement of the leading 1-by-1 block, with residual indices in order. Over `ℝ` it is
PaperLib's `WeightedGauss.schurComplement` (`TP.pivotSchur_eq_schurComplement`). -/
def pivotSchur {R : Type*} [Field R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ
end TP
