/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.SpikeCard
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

lemma pairList_mem (N k l : ℕ) : (k,l) ∈ pairList N ↔ 1 ≤ k ∧ k < l ∧ l ≤ N := by
  unfold pairList
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,hab⟩,he⟩
    have hk := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    dsimp only at hk hl
    omega
  · rintro ⟨hk,hkl,hl⟩
    exact ⟨k-1,by omega,l-1,⟨by omega,by omega⟩,by apply Prod.ext <;> dsimp only <;> omega⟩

lemma pairList_nodup (N : ℕ) : (pairList N).Nodup := by
  unfold pairList
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    apply List.Nodup.map
    · intro b c he
      have := congrArg Prod.snd he
      dsimp only at this
      omega
    · exact (List.nodup_range : (List.range N).Nodup).filter _
  · exact (List.nodup_range : (List.range N).Nodup).imp (fun {a b} hn x hx hy => by
      obtain ⟨c,hc,he⟩ := List.mem_map.mp hx
      obtain ⟨d,hd,hf⟩ := List.mem_map.mp hy
      have hh := congrArg Prod.fst (he.trans hf.symm)
      dsimp only at hh
      exact hn (by omega))

def pairAt (N : ℕ) (i : Fin (pairList N).length) : GridPair N :=
  let kl := (pairList N).get i
  have hh : 1 ≤ kl.1 ∧ kl.1 < kl.2 ∧ kl.2 ≤ N := (pairList_mem N kl.1 kl.2).mp (by
    change (pairList N)[i.val] ∈ pairList N
    exact List.getElem_mem i.isLt)
  ⟨kl.1,kl.2,hh.1,hh.2.1,hh.2.2⟩

lemma pairAt_injective (N : ℕ) : Function.Injective (pairAt N) := by
  intro a b he
  apply (pairList_nodup N).injective_get
  exact congrArg (fun r : GridPair N => (r.k,r.l)) he

lemma pairAt_surjective (N : ℕ) : Function.Surjective (pairAt N) := by
  intro r
  have hm : (r.k,r.l) ∈ pairList N := (pairList_mem N r.k r.l).mpr ⟨r.hk,r.hkl,r.hl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i,?_⟩
  apply GridPair.ext
  · exact congrArg Prod.fst hi
  · exact congrArg Prod.snd hi

def pairAtEquiv (N : ℕ) : Fin (pairList N).length ≃ GridPair N :=
  Equiv.ofBijective (pairAt N) ⟨pairAt_injective N,pairAt_surjective N⟩

lemma pairList_length (N : ℕ) (hN : 3 ≤ N) : (pairList N).length=N.choose 2 := by
  have he := Fintype.card_congr (((pairAtEquiv N).trans (moveRowEquiv N).symm).trans (moveIndexEquiv N hN))
  simpa only [Fintype.card_fin] using he

def pairIndexEquiv (N : ℕ) (hN : 3 ≤ N) : Fin (N.choose 2) ≃ GridPair N :=
  (finCongr (pairList_length N hN).symm).trans (pairAtEquiv N)

lemma pairIndex_getD (N : ℕ) (hN : 3 ≤ N) (i : Fin (N.choose 2)) :
    (pairList N).getD i.val (0,0)=((pairIndexEquiv N hN i).k,(pairIndexEquiv N hN i).l) := by
  have hi : i.val < (pairList N).length := by rw [pairList_length N hN]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  rfl

end OG.L4
