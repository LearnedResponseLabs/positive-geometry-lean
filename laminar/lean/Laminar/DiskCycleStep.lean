/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskSurgery

set_option maxHeartbeats 400000
noncomputable section
namespace Laminar
open Equiv Equiv.Perm
variable {n : ℕ}

def DiskCycleData (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Prop :=
  ∃ f : Perm (Finset (Fin n)), f.IsCycleOn (mixedEdges K c) ∧
    (∀ e ∉ mixedEdges K c, f e = e) ∧
    Set.BijOn (fun e => e ∪ f e) (mixedEdges K c) (boundaryFaces K)

lemma disk_cycle_step {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    {p : Fin n} (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3)
    (hu : ∃! T, T ∈ K ∧ F ⊆ T) {c : Fin n → Bool}
    (hc : Balanced (insert (insert p F) K) c) (ih : DiskCycleData K c) :
    DiskCycleData (insert (insert p F) K) c := by
  classical
  obtain ⟨f,hcy,hfix,hbij⟩ := ih
  have hFb : F ∈ boundaryFaces K := ⟨hF,hu⟩
  obtain ⟨A,hAm,hAF⟩ := hbij.surjOn hFb
  change A ∪ f A = F at hAF
  have hBm := hcy.1.mapsTo hAm
  obtain ⟨u,a,b,hua,hub,hab,hA,hB,hFF⟩ := disk_pair_decompose hAm.1 hBm.1 hF hAF
  have hU : ∃ U ∈ K, ({u,a,b} : Finset (Fin n)) ⊆ U := by
    obtain ⟨U,hU,_⟩ := hu
    exact ⟨U,hU.1,hFF ▸ hU.2⟩
  have hpn (x) (hx : x ∈ ({u,a,b} : Finset (Fin n))) : p ≠ x := by
    obtain ⟨U,hU,hFU⟩ := hU
    intro he
    exact hp (he.symm ▸ h.tile_subset U hU (hFU hx))
  have hpu := hpn u (by simp)
  have hpa := hpn a (by simp)
  have hpb := hpn b (by simp)
  have hca : c u ≠ c a := (disk_mixed_pair.mp (hA ▸ hAm)).2.2
  have hcb : c u ≠ c b := (disk_mixed_pair.mp (hB ▸ hBm)).2.2
  have hcol := disk_stack_colours hpu hpa hpb hua hub hab hca hcb
    (show (({p,u,a,b} : Finset (Fin n)).filter fun x => c x = true).card = 2 by
      simpa only [hFF] using hc (insert p F) (Finset.mem_insert_self _ _))
  let C : Finset (Fin n) := {p,a}
  let D : Finset (Fin n) := {p,b}
  have hfresh (e : Finset (Fin n)) (hpe : p ∈ e) : e ∉ mixedEdges K c := by
    rintro ⟨_,⟨T,hT,heT⟩,_⟩
    exact hp (h.tile_subset T hT (heT hpe))
  have hCn : C ∉ mixedEdges K c := hfresh C (by simp [C])
  have hDn : D ∉ mixedEdges K c := hfresh D (by simp [D])
  have hCD : C ≠ D := by
    intro he
    have hh : a ∈ D := he ▸ (show a ∈ C by simp [C])
    simpa [D,hpa.symm,hab] using hh
  have hCA : C ≠ A := fun he => hCn (he.symm ▸ hAm)
  have hDA : D ≠ A := fun he => hDn (he.symm ▸ hAm)
  have hCB : C ≠ f A := fun he => hCn (he.symm ▸ hBm)
  have hDB : D ≠ f A := fun he => hDn (he.symm ▸ hBm)
  let g := Equiv.swap C (f A) * f
  let r := Equiv.swap D (f A) * g
  have hgA : g A = C := by simp [g,Equiv.Perm.mul_apply]
  have hgC : g C = f A := by simp [g,Equiv.Perm.mul_apply,hfix C hCn]
  have hgD : g D = D := by simp [g,Equiv.Perm.mul_apply,hfix D hDn,Equiv.swap_apply_of_ne_of_ne hCD.symm hDB]
  have hrA : r A = C := by simp [r,Equiv.Perm.mul_apply,hgA,Equiv.swap_apply_of_ne_of_ne hCD hCB]
  have hrC : r C = D := by simp [r,Equiv.Perm.mul_apply,hgC]
  have hrD : r D = f A := by simp [r,Equiv.Perm.mul_apply,hgD]
  have hrother {e : Finset (Fin n)} (heC : e ≠ C) (heD : e ≠ D) (heA : e ≠ A) : r e = f e := by
    have hefc : f e ≠ C := fun he => heC (f.injective (he.trans (hfix C hCn).symm))
    have hefd : f e ≠ D := fun he => heD (f.injective (he.trans (hfix D hDn).symm))
    have hefB : f e ≠ f A := fun he => heA (f.injective he)
    simp [r,g,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hefc hefB,
      Equiv.swap_apply_of_ne_of_ne hefd hefB]
  have hnew : mixedEdges (insert (insert p F) K) c = insert C (insert D (mixedEdges K c)) := by
    rw [hFF]
    exact disk_mixed_stack h hp hU hcol.1 (hcol.1 ▸ hca) (hcol.1 ▸ hcb)
  have hgc : g.IsCycleOn (insert C (mixedEdges K c)) :=
    disk_cycle_insert hcy hCn (hfix C hCn) hAm
  have hrc : r.IsCycleOn (insert C (insert D (mixedEdges K c))) := by
    have hh := disk_cycle_insert hgc (show D ∉ insert C (mixedEdges K c) by simp [hCD.symm,hDn])
      hgD (Set.mem_insert C (mixedEdges K c))
    simpa only [hgC,Set.insert_comm] using hh
  refine ⟨r, hnew ▸ hrc, ?_, ?_⟩
  · intro e he
    rw [hnew] at he
    have heC : e ≠ C := by intro heq; exact he (heq ▸ Set.mem_insert _ _)
    have heD : e ≠ D := by intro heq; exact he (heq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hen : e ∉ mixedEdges K c := fun hm => he (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hm))
    rw [hrother heC heD (fun heq => hen (heq.symm ▸ hAm)),hfix e hen]
  · let F1 : Finset (Fin n) := {p,u,a}
    let F2 : Finset (Fin n) := {p,a,b}
    let F3 : Finset (Fin n) := {p,u,b}
    have hrAF : A ∪ r A = F1 := by rw [hrA,hA]; ext z; simp [C,F1,or_comm,or_left_comm,or_assoc]
    have hrCF : C ∪ r C = F2 := by rw [hrC]; ext z; simp [C,D,F2]
    have hrDF : D ∪ r D = F3 := by rw [hrD,hB]; ext z; simp [D,F3,or_comm,or_left_comm,or_assoc]
    have hF12 : F1 ≠ F2 := by
      intro he
      have hh : u ∈ F2 := he ▸ (show u ∈ F1 by simp [F1])
      simpa [F2,hpu.symm,hua,hub] using hh
    have hF13 : F1 ≠ F3 := by
      intro he
      have hh : a ∈ F3 := he ▸ (show a ∈ F1 by simp [F1])
      simpa [F3,hpa.symm,hua.symm,hab] using hh
    have hF23 : F2 ≠ F3 := by
      intro he
      have hh : a ∈ F3 := he ▸ (show a ∈ F2 by simp [F2])
      simpa [F3,hpa.symm,hua.symm,hab] using hh
    have hfbfresh {G : Finset (Fin n)} (hpG : p ∈ G) : G ∉ boundaryFaces K := by
      rintro ⟨_,T,⟨hT,hGT⟩,_⟩
      exact hp (h.tile_subset T hT (hGT hpG))
    have hF1n : F1 ∉ boundaryFaces K := hfbfresh (by simp [F1])
    have hF2n : F2 ∉ boundaryFaces K := hfbfresh (by simp [F2])
    have hF3n : F3 ∉ boundaryFaces K := hfbfresh (by simp [F3])
    have hbase : Set.BijOn (fun e => e ∪ r e) (mixedEdges K c \ {A}) (boundaryFaces K \ {F}) := by
      have hh := hbij.sdiff_singleton hAm
      rw [hAF] at hh
      apply hh.congr
      intro e he
      change e ∪ f e = e ∪ r e
      rw [hrother (fun heq => hCn (heq ▸ he.1)) (fun heq => hDn (heq ▸ he.1)) he.2]
    have h3 := hbase.insert (a := D) (show D ∪ r D ∉ boundaryFaces K \ {F} by
      rw [hrDF]; exact fun hh => hF3n hh.1)
    have h2 := h3.insert (a := C) (show C ∪ r C ∉ insert (D ∪ r D) (boundaryFaces K \ {F}) by
      rw [hrCF,hrDF]; simp only [Set.mem_insert_iff,not_or]; exact ⟨hF23,fun hh => hF2n hh.1⟩)
    have h1 := h2.insert (a := A) (show A ∪ r A ∉ insert (C ∪ r C) (insert (D ∪ r D) (boundaryFaces K \ {F})) by
      rw [hrAF,hrCF,hrDF]; simp only [Set.mem_insert_iff,not_or]; exact ⟨hF12,hF13,fun hh => hF1n hh.1⟩)
    rw [hrAF,hrCF,hrDF] at h1
    have hdom : insert A (insert C (insert D (mixedEdges K c \ {A}))) = mixedEdges (insert (insert p F) K) c := by
      rw [hnew]
      ext e
      simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      by_cases heA : e = A
      · subst e; simp [hAm]
      · simp [heA,or_comm,or_left_comm,or_assoc]
    have hcod : insert F1 (insert F2 (insert F3 (boundaryFaces K \ {F}))) = boundaryFaces (insert (insert p F) K) := by
      ext G
      rw [disk_boundary_iff,colourBoundary_stack h hp hF hu,hFF,disk_new_faces hua hub hab]
      simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,Finset.mem_union,
        Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton,mem_colourBoundary]
      change G = F1 ∨ G = F2 ∨ G = F3 ∨ (G ∈ boundaryFaces K ∧ G ≠ {u,a,b}) ↔
        (G ≠ {u,a,b} ∧ G ∈ boundaryFaces K) ∨ G = F1 ∨ G = F3 ∨ G = F2
      simp only [or_comm,or_left_comm,or_assoc,and_comm]
    rw [hdom,hcod] at h1
    exact h1

end Laminar
