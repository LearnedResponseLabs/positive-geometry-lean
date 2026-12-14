/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCyclePerm
import Laminar.ColourExtend

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma disk_mixed_pair {K : Finset (Finset (Fin n))} {c : Fin n → Bool} {a b : Fin n} :
    ({a,b} : Finset (Fin n)) ∈ mixedEdges K c ↔
      a ≠ b ∧ (∃ T ∈ K, a ∈ T ∧ b ∈ T) ∧ c a ≠ c b := by
  classical
  constructor
  · rintro ⟨hcard, ⟨T,hT,hs⟩, x,hx,y,hy,hxy⟩
    have hab : a ≠ b := by intro he; subst b; simp at hcard
    refine ⟨hab, ⟨T,hT,hs (by simp),hs (by simp)⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hxy
    · exact hxy.symm
    · exact False.elim (hxy rfl)
  · rintro ⟨hab,⟨T,hT,ha,hb⟩,hc⟩
    exact ⟨by simp [hab],⟨T,hT,by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha hb⟩,a,by simp,b,by simp,hc⟩

lemma disk_pair_decompose {A B F : Finset (Fin n)} (hA : A.card = 2)
    (hB : B.card = 2) (hF : F.card = 3) (hU : A ∪ B = F) :
    ∃ u a b, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ A = {u,a} ∧ B = {u,b} ∧ F = {u,a,b} := by
  classical
  have hI : (A ∩ B).card = 1 := by
    have hh := Finset.card_union_add_card_inter A B
    rw [hU, hF, hA, hB] at hh
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hI
  have huAB : u ∈ A ∧ u ∈ B := by
    have hh : u ∈ A ∩ B := hu.symm ▸ (by simp)
    exact Finset.mem_inter.mp hh
  have hAe : (A.erase u).card = 1 := by rw [Finset.card_erase_of_mem huAB.1, hA]
  have hBe : (B.erase u).card = 1 := by rw [Finset.card_erase_of_mem huAB.2, hB]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hAe
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBe
  have hua : u ≠ a := by
    intro he
    have hm : a ∈ A.erase u := ha.symm ▸ (by simp)
    simpa [he] using hm
  have hub : u ≠ b := by
    intro he
    have hm : b ∈ B.erase u := hb.symm ▸ (by simp)
    simpa [he] using hm
  have hAA : A = {u,a} := by rw [← Finset.insert_erase huAB.1, ha]
  have hBB : B = {u,b} := by rw [← Finset.insert_erase huAB.2, hb]
  have hFF : F = {u,a,b} := by rw [← hU,hAA,hBB]; ext z; simp
  have hab : a ≠ b := by
    intro he
    rw [hFF,he] at hF
    simp [hub] at hF
  exact ⟨u,a,b,hua,hub,hab,hAA,hBB,hFF⟩

lemma disk_stack_colours {c : Fin n → Bool} {p u a b : Fin n}
    (hpu : p ≠ u) (hpa : p ≠ a) (hpb : p ≠ b)
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (hcua : c u ≠ c a) (hcub : c u ≠ c b)
    (hc : (({p,u,a,b} : Finset (Fin n)).filter fun x => c x = true).card = 2) :
    c p = c u ∧ c a = c b := by
  cases hp : c p <;> cases hu : c u <;> cases ha : c a <;> cases hb : c b <;>
    simp_all [Finset.filter_insert,Finset.filter_singleton]

lemma disk_new_faces {u a b p : Fin n} (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) :
    colourNewFaces 2 {u,a,b} p = {{p,u,a},{p,u,b},{p,a,b}} := by
  classical
  unfold colourNewFaces
  rw [Finset.powersetCard_succ_insert (by simp [hua,hub]) 1]
  rw [Finset.powersetCard_succ_insert (by simp [hab]) 1]
  simp [Finset.powersetCard_one,Finset.powersetCard_eq_empty.mpr (by simp : ({b} : Finset (Fin n)).card < 2),
    Finset.image_union,Finset.union_comm,Finset.union_left_comm,Finset.union_assoc]

lemma disk_pair_of_mem {e : Finset (Fin n)} (he : e.card = 2) {p : Fin n} (hp : p ∈ e) :
    ∃ x, p ≠ x ∧ e = {p,x} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp he
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

lemma disk_mixed_stack {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {p u a b : Fin n} (hp : p ∉ S)
    (hF : ∃ U ∈ K, ({u,a,b} : Finset (Fin n)) ⊆ U)
    {c : Fin n → Bool} (hpu : c p = c u) (hpa : c p ≠ c a) (hpb : c p ≠ c b) :
    mixedEdges (insert {p,u,a,b} K) c =
      insert {p,a} (insert {p,b} (mixedEdges K c)) := by
  classical
  obtain ⟨U,hU,hFU⟩ := hF
  have hpn (x) (hx : x ∈ ({u,a,b} : Finset (Fin n))) : p ≠ x := by
    intro he
    exact hp (he.symm ▸ h.tile_subset U hU (hFU hx))
  have hnewa : ({p,a} : Finset (Fin n)) ∈ mixedEdges (insert {p,u,a,b} K) c :=
    disk_mixed_pair.mpr ⟨hpn a (by simp),⟨{p,u,a,b},by simp,by simp,by simp⟩,hpa⟩
  have hnewb : ({p,b} : Finset (Fin n)) ∈ mixedEdges (insert {p,u,a,b} K) c :=
    disk_mixed_pair.mpr ⟨hpn b (by simp),⟨{p,u,a,b},by simp,by simp,by simp⟩,hpb⟩
  ext e
  constructor
  · rintro ⟨he,⟨T,hT,heT⟩,hcol⟩
    rcases Finset.mem_insert.mp hT with rfl | hT
    · by_cases hpe : p ∈ e
      · obtain ⟨x,hpx,rfl⟩ := disk_pair_of_mem he hpe
        have hx : x = u ∨ x = a ∨ x = b := by
          have hx := heT (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          simpa only [Finset.mem_insert,Finset.mem_singleton, hpx.symm, false_or] using hx
        have hdiff : c p ≠ c x := (disk_mixed_pair (K := insert {p,u,a,b} K) (c := c)).mp ⟨he,⟨{p,u,a,b},by simp,heT⟩,hcol⟩ |>.2.2
        rcases hx with rfl | rfl | rfl
        · exact False.elim (hdiff hpu)
        · simp
        · simp
      · apply Set.mem_insert_of_mem
        apply Set.mem_insert_of_mem
        refine ⟨he,⟨U,hU,?_⟩,hcol⟩
        intro x hx
        apply hFU
        exact (Finset.mem_insert.mp (heT hx)).resolve_left (fun he => hpe (he ▸ hx))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨he,⟨T,hT,heT⟩,hcol⟩)
  · intro he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact hnewa
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact hnewb
    obtain ⟨he,⟨T,hT,heT⟩,hcol⟩ := he
    exact ⟨he,⟨T,Finset.mem_insert_of_mem hT,heT⟩,hcol⟩

end Laminar
