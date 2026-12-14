/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionSeparation
import Laminar.ColourFrame

noncomputable section
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

def sectionBookTiles (e : Fin 6 → Fin n) : Finset (Finset (Fin n)) :=
  {{e 0,e 1,e 2,e 3},{e 0,e 1,e 3,e 4},{e 0,e 1,e 4,e 5}}

lemma section_tetStack_four {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hc : S.card = 4) : K = {S} := by
  cases h with
  | tile _ => rfl
  | @stack S F K p h hp hF hu =>
    have hh := h.card_lower
    rw [Finset.card_insert_of_notMem hp] at hc
    omega

lemma section_tetStack_five {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hc : S.card = 5) :
    ∃ H : Finset (Fin n), ∃ d v : Fin n, H.card = 3 ∧ d ∉ H ∧ v ∉ insert d H ∧
      S = insert v (insert d H) ∧ K = {insert d H,insert v H} := by
  classical
  cases h with
  | tile ht => omega
  | @stack S F K p h hp hF hu =>
    have hc4 : S.card = 4 := by rw [Finset.card_insert_of_notMem hp] at hc; omega
    have hK := section_tetStack_four h hc4
    subst K
    obtain ⟨T,⟨hT,hFT⟩,_⟩ := hu
    have hTS := Finset.mem_singleton.mp hT
    subst T
    obtain ⟨d,hdS,hdF,he⟩ := colour_face_missing hc4 hF hFT
    refine ⟨F,d,p,hF,hdF,he.symm ▸ hp,by rw [he],?_⟩
    rw [he]
    exact Finset.pair_comm _ _

lemma section_book_of_two_faces (H F : Finset (Fin n)) (d v p : Fin n)
    (hH : H.card = 3) (hd : d ∉ H) (hv : v ∉ insert d H) (hp : p ∉ insert v (insert d H))
    (hF : F.card = 3) (hFQ : F ⊆ insert d H) (hFH : F ≠ H) :
    ∃ e : Fin 6 ↪ Fin n,
      insert p (insert v (insert d H)) = Finset.univ.image e ∧
      insert (insert p F) {insert d H,insert v H} = sectionBookTiles e := by
  classical
  have hdF : d ∈ F := by
    by_contra hn
    have hsub : F ⊆ H := by
      intro a ha
      exact (Finset.mem_insert.mp (hFQ ha)).resolve_left (fun he => hn (he ▸ ha))
    exact hFH (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hQ : (insert d H).card = 4 := by simp [hd,hH]
  obtain ⟨c,hcQ,hcF,hcEq⟩ := colour_face_missing hQ hF hFQ
  have hcd : c ≠ d := fun he => hcF (he.symm ▸ hdF)
  have hcH : c ∈ H := (Finset.mem_insert.mp hcQ).resolve_left hcd
  have hE : (H.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcH,hH]
  obtain ⟨a,b,hab,hEeq⟩ := Finset.card_eq_two.mp hE
  have hac : a ≠ c := (Finset.mem_erase.mp (show a ∈ H.erase c by rw [hEeq]; simp)).1
  have hbc : b ≠ c := (Finset.mem_erase.mp (show b ∈ H.erase c by rw [hEeq]; simp)).1
  have hHeq : H = {a,b,c} := by
    have hh := Finset.insert_erase hcH
    rw [hEeq] at hh
    rw [← hh]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hFeq : F = {a,b,d} := by
    have he : F = (insert d H).erase c := by
      rw [← hcEq,Finset.erase_insert hcF]
    rw [he,hHeq]
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    simp_all only [ne_eq]
    grind
  have hd' : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [hHeq] using hd
  have hv' : v ≠ d ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by simpa [hHeq] using hv
  have hp' : p ≠ v ∧ p ≠ d ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by simpa [hHeq] using hp
  let e : Fin 6 → Fin n := ![a,b,v,c,d,p]
  have hi : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [e] at hij ⊢ <;> omega
  refine ⟨⟨e,hi⟩,?_,?_⟩
  · rw [hHeq]
    ext x
    simp [Finset.mem_image,Fin.exists_fin_succ,e]
    tauto
  · rw [hHeq,hFeq]
    change {{p,a,b,d},{d,a,b,c},{v,a,b,c}} = {{a,b,v,c},{a,b,c,d},{a,b,d,p}}
    have h1 : ({v,a,b,c} : Finset (Fin n)) = {a,b,v,c} := by
      ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have h2 : ({d,a,b,c} : Finset (Fin n)) = {a,b,c,d} := by
      ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have h3 : ({p,a,b,d} : Finset (Fin n)) = {a,b,d,p} := by
      ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [h1,h2,h3]
    ext T; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto


lemma section_tetStack_six {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hc : S.card = 6) :
    ∃ e : Fin 6 ↪ Fin n, S = Finset.univ.image e ∧ K = sectionBookTiles e := by
  classical
  cases h with
  | tile ht => omega
  | @stack S F K p h hp hF hu =>
    have hc5 : S.card = 5 := by rw [Finset.card_insert_of_notMem hp] at hc; omega
    obtain ⟨H,d,v,hH,hd,hv,hS,hK⟩ := section_tetStack_five h hc5
    subst S K
    have hneq : insert d H ≠ insert v H := by
      intro he
      have hm : v ∈ insert d H := he ▸ Finset.mem_insert_self _ _
      exact hv hm
    have hFH : F ≠ H := by
      intro he
      subst F
      obtain ⟨T,hT,hu⟩ := hu
      have h1 := hu (insert d H) ⟨by simp,Finset.subset_insert _ _⟩
      have h2 := hu (insert v H) ⟨by simp,Finset.subset_insert _ _⟩
      exact hneq (h1.trans h2.symm)
    obtain ⟨T,⟨hT,hFT⟩,_⟩ := hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact section_book_of_two_faces H F d v p hH hd hv hp hF hFT hFH
    · have hvH : v ∉ H := fun hm => hv (Finset.mem_insert_of_mem hm)
      have hdv : d ∉ insert v H := by
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun he => hv (he ▸ Finset.mem_insert_self _ _),hd⟩
      have hp' : p ∉ insert d (insert v H) := by simpa only [Finset.insert_comm] using hp
      obtain ⟨e,heS,heK⟩ := section_book_of_two_faces H F v d p hH hvH hdv hp' hF hFT hFH
      refine ⟨e,?_,?_⟩
      · simpa only [Finset.insert_comm] using heS
      · simpa only [Finset.pair_comm] using heK

end Laminar
