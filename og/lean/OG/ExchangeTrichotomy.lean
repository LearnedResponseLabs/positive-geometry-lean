/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ExchangeOrder
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

theorem normChord_ne {N : ℕ} (a b c d : Fin (2*N))
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    normChord a b ≠ normChord c d := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  simp only [normChord,min_def,max_def] at h1 h2
  split_ifs at * <;> omega

theorem xing_exchange {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hp : t.partner i ≠ next i) :
    xing (exchange t i) + crossWeight (i.val,(t.partner i).val) ((next i).val,(t.partner (next i)).val) =
      xing t + crossWeight (i.val,(t.partner (next i)).val) ((next i).val,(t.partner i).val) := by
  let F : Finset (Fin (2*N)) := {i,t.partner i,next i,t.partner (next i)}
  let C := outsideChords t F
  have hpi : t.partner (next i) ≠ i := by
    intro h
    apply hp
    simpa only [t.involutive (next i)] using (congrArg t.partner h).symm
  have hab : t.partner i ≠ t.partner (next i) := fun h => next_ne i (t.involutive.injective h).symm
  have hrest (v) (hv : v ∉ F) : (exchange t i).partner v = t.partner v := by
    have hn : v ≠ i ∧ v ≠ t.partner i ∧ v ≠ next i ∧ v ≠ t.partner (next i) := by
      simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or] using hv
    apply exchange_other t i v hn.1 hn.2.2.1
    · intro h; exact hn.2.1 (by simpa only [t.involutive v] using congrArg t.partner h)
    · intro h; exact hn.2.2.2 (by simpa only [t.involutive v] using congrArg t.partner h)
  have hT := chordSet_two t i (next i)
  change chordSet t = insert _ (insert _ C) at hT
  have hE : chordSet (exchange t i) =
      insert (normChord i (t.partner (next i))) (insert (normChord (next i) (t.partner i)) C) := by
    rw [chordSet_two (exchange t i) i (next i),exchange_self t i hp,exchange_next t i hp]
    have hF : ({i,t.partner (next i),next i,t.partner i} : Finset _) = F := by
      ext v; simp only [F,Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [hF,outsideChords_eq (exchange t i) t F hrest]
  have hn (a b : Fin (2*N)) (ha : a ∈ F) (hb : b ∈ F) : normChord a b ∉ C :=
    normChord_notMem t F a b ha hb
  have hct := xing_double t
  have hce := xing_double (exchange t i)
  rw [hT, doubleCross_pair C _ _ (hn _ _ (by simp [F]) (by simp [F]))
    (hn _ _ (by simp [F]) (by simp [F]))
    (normChord_ne _ _ _ _ (next_ne i).symm hpi.symm hp hab)] at hct
  rw [hE, doubleCross_pair C _ _ (hn _ _ (by simp [F]) (by simp [F]))
    (hn _ _ (by simp [F]) (by simp [F]))
    (normChord_ne _ _ _ _ (next_ne i).symm (t.noFixed i).symm (t.noFixed (next i)) hab.symm)] at hce
  simp_rw [crossWeight_norm_left,crossWeight_norm_right] at hct hce
  have hs : (∑ c ∈ C, (crossWeight (i.val,(t.partner i).val) c + crossWeight ((next i).val,(t.partner (next i)).val) c)) =
      ∑ c ∈ C, (crossWeight (i.val,(t.partner (next i)).val) c + crossWeight ((next i).val,(t.partner i).val) c) := by
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨u,rfl,hu,_⟩ := (mem_outsideChords t F c).mp hc
    have hu' : u ≠ i ∧ u ≠ next i := by
      simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
      exact ⟨hu.1,hu.2.2.1⟩
    have hv' : t.partner u ≠ i ∧ t.partner u ≠ next i := by
      simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
      constructor
      · intro h; exact hu.2.1 (by simpa only [t.involutive u] using congrArg t.partner h)
      · intro h; exact hu.2.2.2 (by simpa only [t.involutive u] using congrArg t.partner h)
    rw [adjacent_spectator i (t.partner i) u (t.partner u) hu' hv',
      adjacent_spectator i (t.partner (next i)) u (t.partner u) hu' hv']
    omega
  omega

end OG.L1
