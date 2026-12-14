/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCycleStep

noncomputable section
namespace Laminar
open Equiv Equiv.Perm
variable {n : ℕ}

lemma disk_pair_eq {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a,b} : Finset α) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← Finset.coe_inj]
  simp only [Finset.coe_insert,Finset.coe_singleton]
  exact Set.pair_eq_pair_iff

lemma disk_mixed_pair_exists {K : Finset (Finset (Fin n))} {c : Fin n → Bool}
    {e : Finset (Fin n)} (he : e ∈ mixedEdges K c) :
    ∃ a b, e = {a,b} ∧ c a = true ∧ c b = false ∧ ∃ T ∈ K, a ∈ T ∧ b ∈ T := by
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp he.1
  have hh := disk_mixed_pair.mp (heq ▸ he)
  cases ha : c a <;> cases hb : c b
  · exact False.elim (hh.2.2 (ha.trans hb.symm))
  · exact ⟨b,a,heq.trans (Finset.pair_comm _ _),hb,ha,by
      obtain ⟨T,hT,haT,hbT⟩ := hh.2.1; exact ⟨T,hT,hbT,haT⟩⟩
  · exact ⟨a,b,heq,ha,hb,hh.2.1⟩
  · exact False.elim (hh.2.2 (ha.trans hb.symm))

lemma disk_boundary_singleton (T : Finset (Fin n)) :
    boundaryFaces {T} = (T.powersetCard 3 : Set (Finset (Fin n))) := by
  ext F
  simp only [boundaryFaces,Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_powersetCard,
    Finset.mem_singleton,ExistsUnique]
  aesop

lemma disk_cycle_base_explicit {c : Fin n → Bool} {a b d e : Fin n}
    (hab : a ≠ b) (hde : d ≠ e) (ha : c a = true) (hb : c b = true)
    (hd : c d = false) (he : c e = false) : DiskCycleData {{a,b,d,e}} c := by
  classical
  have had : a ≠ d := by intro h; rw [h,hd] at ha; contradiction
  have hae : a ≠ e := by intro h; rw [h,he] at ha; contradiction
  have hbd : b ≠ d := by intro h; rw [h,hd] at hb; contradiction
  have hbe : b ≠ e := by intro h; rw [h,he] at hb; contradiction
  let A : Finset (Fin n) := {a,d}
  let B : Finset (Fin n) := {a,e}
  let C : Finset (Fin n) := {b,e}
  let D : Finset (Fin n) := {b,d}
  let l := [A,B,C,D]
  have hn : l.Nodup := by
    simp [l,A,B,C,D,List.nodup_cons,disk_pair_eq,hab,hab.symm,hde,hde.symm,
      had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm]
  have hmix : mixedEdges {{a,b,d,e}} c = {x | x ∈ l} := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,v,rfl,hu,hv,T,hT,huT,hvT⟩ := disk_mixed_pair_exists hx
      simp only [Finset.mem_singleton] at hT
      subst T
      have hup : u = a ∨ u = b := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hd] at hu; contradiction
        · rw [he] at hu; contradiction
      have hvn : v = d ∨ v = e := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl | rfl
        · rw [ha] at hv; contradiction
        · rw [hb] at hv; contradiction
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hup with rfl | rfl <;> rcases hvn with rfl | rfl <;> simp [l,A,B,C,D]
    · intro hx
      simp only [Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false,l] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [A,B,C,D,disk_mixed_pair,ha,hb,hd,he,had,hae,hbd,hbe]
  let f := l.formPerm
  have hfA : f A = B := List.formPerm_apply_head _ _ _ hn
  have hfB : f B = C := List.formPerm_apply_lt_getElem l hn 1 (by simp [l])
  have hfC : f C = D := List.formPerm_apply_lt_getElem l hn 2 (by simp [l])
  have hfD : f D = A := List.formPerm_cons_concat_apply_last A D [B,C]
  refine ⟨f,hmix ▸ hn.isCycleOn_formPerm,?_,?_⟩
  · intro x hx
    exact List.formPerm_apply_of_notMem (by simpa only [hmix,Set.mem_setOf_eq] using hx)
  · have hm : Set.MapsTo (fun x => x ∪ f x) (mixedEdges {{a,b,d,e}} c)
        (boundaryFaces {{a,b,d,e}}) := by
      intro x hx
      rw [hmix] at hx
      simp only [Set.mem_setOf_eq,l,List.mem_cons,List.not_mem_nil,or_false] at hx
      rw [disk_boundary_singleton]
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [hfA,hfB,hfC,hfD,A,B,C,D,Finset.mem_powersetCard,
          hab,hab.symm,hde,hde.symm,had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm,
          Finset.insert_subset_iff,Finset.singleton_subset_iff]
    have hinj : Set.InjOn (fun x => x ∪ f x) (mixedEdges {{a,b,d,e}} c) := by
      intro x hx y hy hxy
      rw [hmix] at hx hy
      simp only [Set.mem_setOf_eq,l,List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | rfl | skip
      all_goals simp only [hfA,hfB,hfC,hfD] at hxy
      all_goals solve
        | have hh := congrArg (fun t : Finset (Fin n) => a ∈ t) hxy
          simp [A,B,C,D,hab,hab.symm,hde,hde.symm,had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm] at hh
        | have hh := congrArg (fun t : Finset (Fin n) => b ∈ t) hxy
          simp [A,B,C,D,hab,hab.symm,hde,hde.symm,had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm] at hh
        | have hh := congrArg (fun t : Finset (Fin n) => d ∈ t) hxy
          simp [A,B,C,D,hab,hab.symm,hde,hde.symm,had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm] at hh
        | have hh := congrArg (fun t : Finset (Fin n) => e ∈ t) hxy
          simp [A,B,C,D,hab,hab.symm,hde,hde.symm,had,had.symm,hae,hae.symm,hbd,hbd.symm,hbe,hbe.symm] at hh
    have hcard : (mixedEdges {{a,b,d,e}} c).ncard = (boundaryFaces {{a,b,d,e}}).ncard := by
      rw [hmix,disk_boundary_singleton,Set.ncard_coe_finset,Finset.card_powersetCard]
      have hset : {x | x ∈ l} = (l.toFinset : Set (Finset (Fin n))) := by ext x; simp
      rw [hset,Set.ncard_coe_finset,List.toFinset_card_of_nodup hn]
      simp [l,hab,had,hae,hbd,hbe,hde,Nat.choose]
    have himage : (fun x => x ∪ f x) '' mixedEdges {{a,b,d,e}} c = boundaryFaces {{a,b,d,e}} :=
      Set.eq_of_subset_of_ncard_le hm.image_subset (by rw [hinj.ncard_image]; exact hcard.ge) (Set.toFinite _)
    exact ⟨hm,hinj,himage.symm.subset⟩

end Laminar
