/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.LayeredState
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L4

lemma vCount_mono {h H : ℕ} (hle : h ≤ H) : vCount h ≤ vCount H := by
  induction hle with
  | refl => rfl
  | @step H hle ih => rw [vCount_succ]; omega

lemma spike_index_injective (h c H C : ℕ) (hc : c < h/2) (hC : C < H/2)
    (he : vCount h+c = vCount H+C) : h=H ∧ c=C := by
  by_cases hh : h < H
  · have hm := vCount_mono (show h+1 ≤ H by omega)
    rw [vCount_succ] at hm
    omega
  · by_cases hH : H < h
    · have hm := vCount_mono (show H+1 ≤ h by omega)
      rw [vCount_succ] at hm
      omega
    · have hh' : h = H := by omega
      subst H
      exact ⟨rfl,by omega⟩

lemma vertexId_injective (N p c q d : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p)
    (hq : 1 ≤ q) (hqN : q ≤ N) (hd : d ≤ mu N q)
    (he : vertexId N p c = vertexId N q d) : p=q ∧ c=d := by
  unfold vertexId at he
  unfold mu at hc hd
  split_ifs at he with hc0 hd0 hd0
  · exact ⟨by omega,by omega⟩
  · omega
  · omega
  · have hi : vCount (p+c-1)+(c-1) = vCount (q+d-1)+(d-1) := by omega
    obtain ⟨hh,hcd⟩ := spike_index_injective (p+c-1) (c-1) (q+d-1) (d-1) (by omega) (by omega) hi
    exact ⟨by omega,by omega⟩

lemma vertexId_bound (N p c : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p) :
    vertexId N p c < N+vCount N := by
  unfold vertexId
  split_ifs with hc0
  · omega
  · have hcp : c ≤ p-1 := le_trans hc (min_le_right _ _)
    have hcN : c ≤ N-p := le_trans hc (min_le_left _ _)
    have hh : p+c ≤ N := by omega
    have hm := vCount_mono hh
    rw [show p+c = (p+c-1)+1 by omega,vCount_succ] at hm
    omega

def newEnds {N : ℕ} (s : BuildState N) (g : Fin (2*N)) : ℕ × ℕ :=
  if g.val%2=0 then
    (s.bd ⟨g.val/2,by have := g.isLt; omega⟩,s.vertexCount)
  else
    (s.bd ⟨(g.val-1)/2,by have := g.isLt; omega⟩,
      s.bd ⟨((g.val+1)/2)%N,Nat.mod_lt _ (by have := g.isLt; omega)⟩)

lemma step_ends {N : ℕ} (s : BuildState N) (g : Fin (2*N)) :
    (stepState s g).ends = s.ends++[newEnds s g] := by
  unfold stepState newEnds; split_ifs <;> rfl

lemma fold_ends_append {N : ℕ} (gs : List (Fin (2*N))) (s : BuildState N) :
    ∃ tail, (gs.foldl stepState s).ends = s.ends++tail := by
  induction gs generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨tail,he⟩ := ih (stepState s g)
    exact ⟨[newEnds s g]++tail,by simpa only [List.foldl_cons,step_ends,List.append_assoc] using he⟩

lemma build_edge_lookup {N : ℕ} (gs : List (Fin (2*N))) (m : ℕ) (hm : m < gs.length) :
    (buildState N gs).ends.getD m (0,0) = newEnds (buildState N (gs.take m)) gs[m] := by
  have hprefix : (buildState N (gs.take m)).ends.length = m := by
    simpa [buildState,startState,List.length_take_of_le hm.le] using fold_ends_length (gs.take m) (startState N)
  have hprefix' : (buildState N (gs.take (m+1))).ends.length = m+1 := by
    simpa [buildState,startState,List.length_take_of_le (by omega : m+1 ≤ gs.length)] using fold_ends_length (gs.take (m+1)) (startState N)
  have hsplit : buildState N gs = (gs.drop (m+1)).foldl stepState (buildState N (gs.take (m+1))) := by
    simp only [buildState,← List.foldl_append,List.take_append_drop]
  obtain ⟨tail,htail⟩ := fold_ends_append (gs.drop (m+1)) (buildState N (gs.take (m+1)))
  rw [hsplit,htail,List.getD_append _ _ _ _ (by omega)]
  rw [prefix_state_step gs m hm,step_ends,List.getD_append_right _ _ _ _ (by omega)]
  simp [hprefix]

lemma levelAt_edge_left (j c : ℕ) (hj : 1 ≤ j) (hc : c ≤ j-1) : levelAt (j+c) (2*c) j = c := by
  unfold levelAt; split_ifs <;> omega

lemma levelAt_edge_right (j c : ℕ) (hj : 1 ≤ j) (hc : c ≤ j-1) : levelAt (j+c) (2*c) (j+1) = c := by
  unfold levelAt; split_ifs <;> omega

lemma levelAt_spike (p c : ℕ) (hp : 1 ≤ p) (hc : c < p-1) : levelAt (p+c) (2*c+1) p = c := by
  unfold levelAt; split_ifs <;> omega

lemma staircase_endsE (N j c : ℕ) (hj : 1 ≤ j) (hjN : j+1 ≤ N)
    (hc : c ≤ min (N-1-j) (j-1)) :
    (buildState N (staircase N)).ends.getD (posE j c-1) (0,0) =
      (vertexId N j c,vertexId N (j+1) c) := by
  obtain ⟨hm,hg⟩ := staircase_lookup N (j+c) (2*c) (by omega) (by omega)
  have he : posE j c-1 = (j+c).choose 2+2*c := by unfold posE; omega
  rw [he,build_edge_lookup _ _ hm]
  have hs := block_state N (j+c) (by omega) (by omega) (staircase_state_start N (j+c) (by omega)) (2*c) (by omega)
  have hgo : ¬ ((staircase N)[(j+c).choose 2+2*c]).val%2=0 := by rw [hg]; omega
  unfold newEnds
  rw [if_neg hgo,hs.2,hs.2]
  have ha : (((staircase N)[(j+c).choose 2+2*c]).val-1)/2+1 = j := by rw [hg]; omega
  have hb : (((staircase N)[(j+c).choose 2+2*c]).val+1)/2%N+1 = j+1 := by
    rw [hg]
    have heq : (2*(j+c)-1-2*c+1)/2 = j := by omega
    rw [heq,Nat.mod_eq_of_lt (by omega)]
  simp only [ha,hb,levelAt_edge_left j c hj (by omega),levelAt_edge_right j c hj (by omega)]

lemma staircase_endsS (N p c : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c < mu N p) :
    (buildState N (staircase N)).ends.getD (posS p c-1) (0,0) =
      (vertexId N p c,vertexId N p (c+1)) := by
  have hc1 : c < p-1 := lt_of_lt_of_le hc (min_le_right _ _)
  have hc2 : c < N-p := lt_of_lt_of_le hc (min_le_left _ _)
  obtain ⟨hm,hg⟩ := staircase_lookup N (p+c) (2*c+1) (by omega) (by omega)
  have he : posS p c-1 = (p+c).choose 2+(2*c+1) := by unfold posS; omega
  rw [he,build_edge_lookup _ _ hm]
  have hs := block_state N (p+c) (by omega) (by omega) (staircase_state_start N (p+c) (by omega)) (2*c+1) (by omega)
  have hgo : ((staircase N)[(p+c).choose 2+(2*c+1)]).val%2=0 := by rw [hg]; omega
  unfold newEnds
  rw [if_pos hgo,hs.2,hs.1]
  have ha : ((staircase N)[(p+c).choose 2+(2*c+1)]).val/2+1 = p := by rw [hg]; omega
  rw [ha,levelAt_spike p c hp hc1]
  congr 1
  unfold vertexId
  rw [if_neg (by omega)]
  simp
  omega

end OG.L4
