/- SPDX-License-Identifier: Apache-2.0
   Layer 1 additions; layer-0 definitions remain unchanged. -/
import OG.Defs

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
