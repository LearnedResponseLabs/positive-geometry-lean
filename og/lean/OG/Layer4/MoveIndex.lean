/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.GridBridges
import OG.Layer4.MatrixElimination
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

@[ext] structure GridMove (N : ℕ) where
  p : ℕ
  c : ℕ
  spike : Bool
  hp : 1 ≤ p
  bounds : if spike then p ≤ N ∧ c < mu N p else p+1 ≤ N ∧ c ≤ min (N-1-p) (p-1)
  deriving DecidableEq

lemma move_bounds {N : ℕ} (m : GridMove N) : m.p ≤ N ∧ m.c < N := by
  have := m.hp
  have hh := m.bounds
  cases hs : m.spike <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hh
  all_goals unfold mu at *; omega

instance (N : ℕ) : Finite (GridMove N) := by
  apply Finite.of_injective (f := fun m : GridMove N =>
    ((⟨m.p,by have := move_bounds m; omega⟩ : Fin (N+1)),
     (⟨m.c,by have := move_bounds m; omega⟩ : Fin (N+1)),m.spike))
  intro a b he
  have h1 := congrArg (fun x => x.1.val) he
  have h2 := congrArg (fun x => x.2.1.val) he
  have h3 := congrArg (fun x => x.2.2) he
  exact GridMove.ext h1 h2 h3

instance (N : ℕ) : Fintype (GridMove N) := Fintype.ofFinite _

def moveE (N p c : ℕ) (hp : 1 ≤ p) (hpN : p+1 ≤ N) (hc : c ≤ min (N-1-p) (p-1)) : GridMove N :=
  ⟨p,c,false,hp,by simpa using And.intro hpN hc⟩
def moveS (N p c : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c < mu N p) : GridMove N :=
  ⟨p,c,true,hp,by simpa using And.intro hpN hc⟩

lemma move_cases {N : ℕ} (m : GridMove N) :
    (∃ hp hpN hc, m=moveE N m.p m.c hp hpN hc) ∨
    (∃ hp hpN hc, m=moveS N m.p m.c hp hpN hc) := by
  have hh := m.bounds
  cases hs : m.spike
  · simp only [hs,Bool.false_eq_true,↓reduceIte] at hh
    exact Or.inl ⟨m.hp,hh.1,hh.2,GridMove.ext rfl rfl hs⟩
  · simp only [hs,↓reduceIte] at hh
    exact Or.inr ⟨m.hp,hh.1,hh.2,GridMove.ext rfl rfl hs⟩

@[ext] structure GridPair (N : ℕ) where
  k : ℕ
  l : ℕ
  hk : 1 ≤ k
  hkl : k < l
  hl : l ≤ N
  deriving DecidableEq

instance (N : ℕ) : Finite (GridPair N) := by
  apply Finite.of_injective (f := fun r : GridPair N =>
    ((⟨r.k,by have := r.hkl; have := r.hl; omega⟩ : Fin (N+1)),
     (⟨r.l,by have := r.hl; omega⟩ : Fin (N+1))))
  intro a b he
  exact GridPair.ext (congrArg (fun x => x.1.val) he) (congrArg (fun x => x.2.val) he)

instance (N : ℕ) : Fintype (GridPair N) := Fintype.ofFinite _

lemma pair_level {N : ℕ} (r : GridPair N) : min (mu N r.k) (mu N r.l)=min (r.k-1) (N-r.l) := by
  have := r.hk; have := r.hkl; have := r.hl
  unfold mu
  omega

lemma moveE_bounds {N : ℕ} (m : GridMove N) (hs : m.spike=false) :
    m.p+1 ≤ N ∧ m.c ≤ min (N-1-m.p) (m.p-1) := by simpa [hs] using m.bounds
lemma moveS_bounds {N : ℕ} (m : GridMove N) (hs : m.spike=true) :
    m.p ≤ N ∧ m.c < mu N m.p := by simpa [hs] using m.bounds

def moveRow {N : ℕ} (m : GridMove N) : GridPair N :=
  if hs : m.spike=true then
    ⟨m.p,N-m.c,m.hp,by have hh := moveS_bounds m hs; unfold mu at hh; omega, Nat.sub_le _ _⟩
  else
    have hf : m.spike=false := by cases hh : m.spike <;> simp_all
    ⟨m.c+1,m.p+1,by omega,by have hh := moveE_bounds m hf; have hp := m.hp; omega,
      (moveE_bounds m hf).1⟩

def rowMove {N : ℕ} (r : GridPair N) : GridMove N :=
  if h : r.k-1 ≤ N-r.l then
    moveE N (r.l-1) (r.k-1) (by have := r.hk; have := r.hkl; omega)
      (by have := r.hl; have := r.hkl; omega) (by have := r.hk; have := r.hkl; have := r.hl; omega)
  else
    moveS N r.k (N-r.l) r.hk (by have := r.hkl; have := r.hl; omega)
      (by have := r.hk; have := r.hkl; have := r.hl; unfold mu; omega)

lemma rowMove_moveRow {N : ℕ} (m : GridMove N) : rowMove (moveRow m)=m := by
  have hp := m.hp
  have hh := m.bounds
  cases hs : m.spike
  · have hb := moveE_bounds m hs
    have hcond : m.c+1-1 ≤ N-(m.p+1) := by omega
    simp only [moveRow,hs,Bool.false_eq_true,↓reduceDIte,rowMove,hcond,↓reduceIte]
    apply GridMove.ext <;> dsimp only [moveE] <;> (first | exact hs.symm | omega)
  · have hb := moveS_bounds m hs
    have hcond : ¬ m.p-1 ≤ N-(N-m.c) := by unfold mu at hb; omega
    simp only [moveRow,hs,↓reduceDIte,rowMove,hcond,↓reduceIte]
    apply GridMove.ext <;> dsimp only [moveS] <;> (first | exact hs.symm | unfold mu at hb; omega)

lemma moveRow_rowMove {N : ℕ} (r : GridPair N) : moveRow (rowMove r)=r := by
  have hk := r.hk; have hkl := r.hkl; have hl := r.hl
  unfold rowMove
  split_ifs <;> apply GridPair.ext <;> simp only [moveRow,moveE,moveS,Bool.false_eq_true,↓reduceDIte,↓reduceIte]
  all_goals omega

def moveRowEquiv (N : ℕ) : GridMove N ≃ GridPair N :=
  ⟨moveRow,rowMove,rowMove_moveRow,moveRow_rowMove⟩

end OG.L4
