/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.MoveIndex
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

def movePos {N : ℕ} (m : GridMove N) : ℕ := if m.spike then posS m.p m.c else posE m.p m.c

def moveEndP {N : ℕ} (m : GridMove N) : ℕ := m.p + if m.spike then 0 else 1
def moveEndC {N : ℕ} (m : GridMove N) : ℕ := m.c + if m.spike then 1 else 0

lemma move_vertex_bounds {N : ℕ} (m : GridMove N) :
    1 ≤ m.p ∧ m.p ≤ N ∧ m.c ≤ mu N m.p ∧
    1 ≤ moveEndP m ∧ moveEndP m ≤ N ∧ moveEndC m ≤ mu N (moveEndP m) := by
  have hp := m.hp
  have hh := m.bounds
  cases hs : m.spike <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hh
  all_goals simp only [moveEndP,moveEndC,hs,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  all_goals unfold mu at *; omega

lemma movePos_bound {N : ℕ} (hN : 3 ≤ N) (m : GridMove N) :
    1 ≤ movePos m ∧ movePos m-1 < (stGraph N).edgeCount := by
  have hp := m.hp
  cases hs : m.spike
  · have hh := moveE_bounds m hs
    have hb := ((staircase_positions_candidate N hN).1 m.p m.c hp hh.1 hh.2).choose
    simp only [movePos,hs,Bool.false_eq_true,↓reduceIte]
    constructor
    · unfold posE; omega
    · rw [st_edges,← staircase_length]; exact hb
  · have hh := moveS_bounds m hs
    have hb := ((staircase_positions_candidate N hN).2.1 m.p m.c hp hh.1 hh.2).choose
    simp only [movePos,hs,↓reduceIte]
    constructor
    · unfold posS; omega
    · rw [st_edges,← staircase_length]; exact hb

def moveEdge {N : ℕ} (hN : 3 ≤ N) (m : GridMove N) : Fin (stGraph N).edgeCount :=
  ⟨movePos m-1,(movePos_bound hN m).2⟩

lemma moveEdge_pos {N : ℕ} (hN : 3 ≤ N) (m : GridMove N) : (moveEdge hN m).val+1=movePos m := by
  change movePos m-1+1=movePos m
  have := (movePos_bound hN m).1
  omega

lemma moveEdge_ends {N : ℕ} (hN : 3 ≤ N) (m : GridMove N) :
    (stGraph N).ends (moveEdge hN m) = (gridV N m.p m.c,gridV N (moveEndP m) (moveEndC m)) := by
  have hp := m.hp
  have hpos := moveEdge_pos hN m
  cases hs : m.spike
  · have hh := moveE_bounds m hs
    obtain ⟨e,he,hends⟩ := edgeE_exists N m.p m.c hN hp hh.1 hh.2
    have heq : moveEdge hN m=e := by apply Fin.ext; simp only [movePos,hs,Bool.false_eq_true,↓reduceIte] at hpos; omega
    rw [heq,hends]
    simp [moveEndP,moveEndC,hs]
  · have hh := moveS_bounds m hs
    obtain ⟨e,he,hends⟩ := edgeS_exists N m.p m.c hN hp hh.1 hh.2
    have heq : moveEdge hN m=e := by apply Fin.ext; simp only [movePos,hs,↓reduceIte] at hpos; omega
    rw [heq,hends]
    simp [moveEndP,moveEndC,hs]

lemma moveEdge_injective {N : ℕ} (hN : 3 ≤ N) : Function.Injective (moveEdge hN) := by
  intro a b he
  have he1 := congrArg (fun e => ((stGraph N).ends e).1) he
  have he2 := congrArg (fun e => ((stGraph N).ends e).2) he
  rw [moveEdge_ends,moveEdge_ends] at he1 he2
  have ha := move_vertex_bounds a
  have hb := move_vertex_bounds b
  have hi := gridV_injective N a.p a.c b.p b.c ha.1 ha.2.1 ha.2.2.1 hb.1 hb.2.1 hb.2.2.1 he1
  have hj := gridV_injective N (moveEndP a) (moveEndC a) (moveEndP b) (moveEndC b)
    ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 he2
  apply GridMove.ext hi.1 hi.2
  cases hs : a.spike <;> cases ht : b.spike <;> simp only [moveEndP,hs,ht,Bool.false_eq_true,↓reduceIte] at hj
  all_goals first | rfl | omega

lemma moveEdge_surjective {N : ℕ} (hN : 3 ≤ N) : Function.Surjective (moveEdge hN) := by
  intro e
  rcases edge_grid_cases N hN e with ⟨p,c,hp,hpN,hc,hpos,hends⟩ | ⟨p,c,hp,hpN,hc,hpos,hends⟩
  · refine ⟨moveE N p c hp hpN hc,?_⟩
    apply Fin.ext
    change movePos (moveE N p c hp hpN hc)-1=e.val
    simp only [movePos,moveE,Bool.false_eq_true,↓reduceIte]
    omega
  · refine ⟨moveS N p c hp hpN hc,?_⟩
    apply Fin.ext
    change movePos (moveS N p c hp hpN hc)-1=e.val
    simp only [movePos,moveS,↓reduceIte]
    omega

def moveEdgeEquiv (N : ℕ) (hN : 3 ≤ N) : GridMove N ≃ Fin (stGraph N).edgeCount :=
  Equiv.ofBijective (moveEdge hN) ⟨moveEdge_injective hN,moveEdge_surjective hN⟩

def moveIndexEquiv (N : ℕ) (hN : 3 ≤ N) : GridMove N ≃ Fin (N.choose 2) :=
  (moveEdgeEquiv N hN).trans (finCongr (st_edges N))

end OG.L4
