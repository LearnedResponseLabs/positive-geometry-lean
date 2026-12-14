/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.GridGraph
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma incidentE (N j c p : ℕ) (hj : 1 ≤ j) (hjN : j+1 ≤ N)
    (hc : c ≤ min (N-1-j) (j-1)) (hp : 1 ≤ p) (hpN : p ≤ N) :
    (gridV N j c = gridV N p (mu N p) ∨ gridV N (j+1) c = gridV N p (mu N p)) ↔
      (j=p ∨ j+1=p) ∧ c=mu N p := by
  constructor
  · rintro (he | he)
    · obtain ⟨rfl,rfl⟩ := gridV_injective N j c p (mu N p) hj (by omega)
        (by unfold mu; omega) hp hpN (le_refl _) he
      exact ⟨Or.inl rfl,rfl⟩
    · obtain ⟨he1,he2⟩ := gridV_injective N (j+1) c p (mu N p) (by omega) hjN
        (by unfold mu; omega) hp hpN (le_refl _) he
      exact ⟨Or.inr he1,he2⟩
  · rintro ⟨he | he,rfl⟩ <;> simp [he]

lemma incidentS (N j c p : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N)
    (hc : c < mu N j) (hp : 1 ≤ p) (hpN : p ≤ N) :
    (gridV N j c = gridV N p (mu N p) ∨ gridV N j (c+1) = gridV N p (mu N p)) ↔
      j=p ∧ c+1=mu N p := by
  constructor
  · rintro (he | he)
    · obtain ⟨rfl,he2⟩ := gridV_injective N j c p (mu N p) hj hjN hc.le hp hpN (le_refl _) he
      omega
    · exact gridV_injective N j (c+1) p (mu N p) hj hjN (by omega) hp hpN (le_refl _) he
  · rintro ⟨rfl,he⟩; exact Or.inr (congrArg (gridV N j) he)

lemma st_no_loop (N : ℕ) (hN : 3 ≤ N) (e : Fin (stGraph N).edgeCount) :
    ((stGraph N).ends e).1 ≠ ((stGraph N).ends e).2 := by
  rcases edge_grid_cases N hN e with hh | hh
  · obtain ⟨j,c,hj,hjN,hc,hpos,he⟩ := hh
    rw [he]
    intro heq
    have := gridV_injective N j c (j+1) c hj (by omega) (by unfold mu; omega)
      (by omega) hjN (by unfold mu; omega) heq
    omega
  · obtain ⟨p,c,hp,hpN,hc,hpos,he⟩ := hh
    rw [he]
    intro heq
    have := gridV_injective N p c p (c+1) hp hpN hc.le hp hpN (by omega) heq
    omega

def pendantPosition (N p : ℕ) : ℕ :=
  if p=1 then posE 1 0 else if p=N then posE (N-1) 0 else posS p (mu N p-1)

lemma special_incident_position (N p : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N)
    (hs : p=1 ∨ p=N ∨ N+1=2*p) (e : Fin (stGraph N).edgeCount)
    (he : ((stGraph N).ends e).1 = gridV N p (mu N p) ∨
      ((stGraph N).ends e).2 = gridV N p (mu N p)) : e.val+1=pendantPosition N p := by
  rcases edge_grid_cases N hN e with hh | hh
  · obtain ⟨j,c,hj,hjN,hc,hpos,hends⟩ := hh
    rw [hends] at he
    obtain ⟨he1,he2⟩ := (incidentE N j c p hj hjN hc hp hpN).mp he
    rcases hs with hs | hs | hs
    · subst p
      have hj1 : j=1 := by omega
      have hc0 : c=0 := by simpa [mu] using he2
      rw [hj1,hc0] at hpos
      simpa [pendantPosition] using hpos
    · subst p
      have hj1 : j=N-1 := by omega
      have hc0 : c=0 := by simpa [mu] using he2
      rw [hj1,hc0] at hpos
      simpa [pendantPosition,show N ≠ 1 by omega] using hpos
    · unfold mu at he2
      omega
  · obtain ⟨j,c,hj,hjN,hc,hpos,hends⟩ := hh
    rw [hends] at he
    obtain ⟨hjp,he2⟩ := (incidentS N j c p hj hjN hc hp hpN).mp he
    subst j
    have hp1 : p ≠ 1 := by intro hh; subst p; simp [mu] at hc
    have hpNN : p ≠ N := by intro hh; subst p; simp [mu] at hc
    have hec : c=mu N p-1 := by omega
    simpa [pendantPosition,hp1,hpNN,hec] using hpos

lemma special_degree_one (N p : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N)
    (hs : p=1 ∨ p=N ∨ N+1=2*p) (e : Fin (stGraph N).edgeCount)
    (he : ((stGraph N).ends e).1 = gridV N p (mu N p) ∨
      ((stGraph N).ends e).2 = gridV N p (mu N p)) :
    degree (stGraph N) (gridV N p (mu N p)) = 1 := by
  have hu : ∀ f : Fin (stGraph N).edgeCount,
      (((stGraph N).ends f).1 = gridV N p (mu N p) ∨
       ((stGraph N).ends f).2 = gridV N p (mu N p)) → f=e := by
    intro f hf
    have hh := special_incident_position N p hN hp hpN hs f hf
    have hh' := special_incident_position N p hN hp hpN hs e he
    apply Fin.ext; omega
  unfold degree
  rw [Finset.sum_eq_single e]
  · have hn := st_no_loop N hN e
    rcases he with he | he <;> simp [he,show ((stGraph N).ends e).1 ≠ gridV N p (mu N p) ∨
      ((stGraph N).ends e).2 ≠ gridV N p (mu N p) by grind] <;> grind
  · intro f hf hfe
    have hn : ¬ (((stGraph N).ends f).1 = gridV N p (mu N p) ∨
       ((stGraph N).ends f).2 = gridV N p (mu N p)) := fun hh => hfe (hu f hh)
    simp only [not_or] at hn
    simp [hn.1,hn.2]
  · simp

lemma reach_three {N : ℕ} (G : BGraph N) (e f g h : Fin G.edgeCount)
    (a b c d : Fin G.vertexCount) (hf : f ≠ e) (hg : g ≠ e) (hh : h ≠ e)
    (hef : G.ends f = (a,c) ∨ G.ends f = (c,a))
    (heg : G.ends g = (c,d) ∨ G.ends g = (d,c))
    (heh : G.ends h = (d,b) ∨ G.ends h = (b,d)) : ReachWithout G e a b := by
  exact (Relation.ReflTransGen.single ⟨f,hf,hef⟩).trans
    ((Relation.ReflTransGen.single ⟨g,hg,heg⟩).trans (Relation.ReflTransGen.single ⟨h,hh,heh⟩))

lemma square_not_bridges {N : ℕ} (G : BGraph N) (e f g h : Fin G.edgeCount)
    (a b c d : Fin G.vertexCount) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : G.ends e=(a,b)) (hf : G.ends f=(c,d)) (hg : G.ends g=(a,c)) (hh : G.ends h=(b,d)) :
    ¬ IsBridge G e ∧ ¬ IsBridge G f ∧ ¬ IsBridge G g ∧ ¬ IsBridge G h := by
  have hne : e ≠ f := by intro hh'; have := congrArg (fun q => (G.ends q).1) hh'; simp [he,hf] at this; exact hac this
  have hng : e ≠ g := by intro hh'; have := congrArg (fun q => (G.ends q).2) hh'; simp [he,hg] at this; exact hbc this
  have hnh : e ≠ h := by intro hh'; have := congrArg (fun q => (G.ends q).1) hh'; simp [he,hh] at this; exact hab this
  have hfg : f ≠ g := by intro hh'; have := congrArg (fun q => (G.ends q).1) hh'; simp [hf,hg] at this; exact hac this.symm
  have hfh : f ≠ h := by intro hh'; have := congrArg (fun q => (G.ends q).1) hh'; simp [hf,hh] at this; exact hbc this.symm
  have hgh : g ≠ h := by intro hh'; have := congrArg (fun q => (G.ends q).1) hh'; simp [hg,hh] at this; exact hab this
  refine ⟨?_,?_,?_,?_⟩
  · intro hb; apply hb
    rw [he]
    exact reach_three G e g f h a b c d hng.symm hne.symm hnh.symm (Or.inl hg) (Or.inl hf) (Or.inr hh)
  · intro hb; apply hb
    rw [hf]
    exact reach_three G f g e h c d a b hfg.symm hne hfh.symm (Or.inr hg) (Or.inl he) (Or.inl hh)
  · intro hb; apply hb
    rw [hg]
    exact reach_three G g e h f a c b d hng hgh.symm hfg (Or.inl he) (Or.inl hh) (Or.inr hf)
  · intro hb; apply hb
    rw [hh]
    exact reach_three G h e g f b d a c hnh hgh hfh (Or.inr he) (Or.inl hg) (Or.inl hf)

lemma square_grid (N j c : ℕ) (hN : 3 ≤ N) (hj : 1 ≤ j) (hjN : j+1 ≤ N)
    (hc : c+1 ≤ min (N-1-j) (j-1)) :
    ∃ e f g h : Fin (stGraph N).edgeCount,
      (stGraph N).ends e=(gridV N j c,gridV N (j+1) c) ∧
      (stGraph N).ends f=(gridV N j (c+1),gridV N (j+1) (c+1)) ∧
      (stGraph N).ends g=(gridV N j c,gridV N j (c+1)) ∧
      (stGraph N).ends h=(gridV N (j+1) c,gridV N (j+1) (c+1)) ∧
      ¬ IsBridge (stGraph N) e ∧ ¬ IsBridge (stGraph N) f ∧
      ¬ IsBridge (stGraph N) g ∧ ¬ IsBridge (stGraph N) h := by
  obtain ⟨e,he,hee⟩ := edgeE_exists N j c hN hj hjN (by omega)
  obtain ⟨f,hf,hef⟩ := edgeE_exists N j (c+1) hN hj hjN hc
  obtain ⟨g,hg,heg⟩ := edgeS_exists N j c hN hj (by omega) (by unfold mu; omega)
  obtain ⟨h,hh,heh⟩ := edgeS_exists N (j+1) c hN (by omega) hjN (by unfold mu; omega)
  refine ⟨e,f,g,h,hee,hef,heg,heh,?_⟩
  apply square_not_bridges _ e f g h _ _ _ _ _ _ _ hee hef heg heh
  · intro heq
    have hi := gridV_injective N j c (j+1) c hj (by omega) (by unfold mu; omega)
      (by omega) hjN (by unfold mu; omega) heq
    omega
  · intro heq
    have hi := gridV_injective N j c j (c+1) hj (by omega) (by unfold mu; omega)
      hj (by omega) (by unfold mu; omega) heq
    omega
  · intro heq
    have hi := gridV_injective N (j+1) c j (c+1) (by omega) hjN (by unfold mu; omega)
      hj (by omega) (by unfold mu; omega) heq
    omega

lemma gridV_injective_of_eq {N p c q d : ℕ} (he : gridV N p c=gridV N q d)
    (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p)
    (hq : 1 ≤ q) (hqN : q ≤ N) (hd : d ≤ mu N q) : p=q ∧ c=d :=
  gridV_injective N p c q d hp hpN hc hq hqN hd he

lemma same_ends_same_edge (N : ℕ) (hN : 3 ≤ N) (e f : Fin (stGraph N).edgeCount)
    (he : (stGraph N).ends e=(stGraph N).ends f) : e=f := by
  rcases edge_grid_cases N hN e with ⟨p,c,hp,hpN,hc,hpos,hends⟩ | ⟨p,c,hp,hpN,hc,hpos,hends⟩ <;>
    rcases edge_grid_cases N hN f with ⟨q,d,hq,hqN,hd,hpos',hends'⟩ | ⟨q,d,hq,hqN,hd,hpos',hends'⟩
  all_goals
    rw [hends,hends'] at he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp only at he1 he2
    have hi := gridV_injective N p c q d hp (by omega) (by unfold mu at *; omega)
      hq (by omega) (by unfold mu at *; omega) he1
    obtain ⟨rfl,rfl⟩ := hi
    first
    | (apply Fin.ext; omega)
    | (have hi2 := gridV_injective_of_eq he2 (by omega) (by omega) (by unfold mu at *; omega)
        (by omega) (by omega) (by unfold mu at *; omega); omega)

lemma bridge_special (N : ℕ) (hN : 3 ≤ N) (e : Fin (stGraph N).edgeCount)
    (he : IsBridge (stGraph N) e) :
    ∃ p, 1 ≤ p ∧ p ≤ N ∧ (p=1 ∨ p=N ∨ N+1=2*p) ∧
      (((stGraph N).ends e).1 = gridV N p (mu N p) ∨
       ((stGraph N).ends e).2 = gridV N p (mu N p)) := by
  rcases edge_grid_cases N hN e with ⟨j,c,hj,hjN,hc,hpos,hends⟩ | ⟨p,c,hp,hpN,hc,hpos,hends⟩
  · by_cases hc0 : c=0
    · subst c
      by_cases hj1 : j=1
      · refine ⟨1,by omega,by omega,Or.inl rfl,?_⟩
        rw [hends,hj1]
        exact Or.inl (by simp [mu])
      · by_cases hjLast : j+1=N
        · refine ⟨N,by omega,by omega,Or.inr (Or.inl rfl),?_⟩
          rw [hends,hjLast]
          exact Or.inr (by simp [mu])
        · obtain ⟨a,b,f,g,ha,hb,hf,hg,hna,hnb,hnf,hng⟩ := square_grid N j 0 hN hj hjN (by omega)
          have hea : e=a := same_ends_same_edge N hN e a (hends.trans ha.symm)
          subst e
          exact False.elim (hna he)
    · obtain ⟨a,b,f,g,ha,hb,hf,hg,hna,hnb,hnf,hng⟩ := square_grid N j (c-1) hN hj hjN (by omega)
      have heq : c-1+1=c := by omega
      rw [heq] at hb
      have heb : e=b := same_ends_same_edge N hN e b (hends.trans hb.symm)
      subst e
      exact False.elim (hnb he)
  · by_cases hr : c+1 ≤ min (N-1-p) (p-1)
    · obtain ⟨a,b,f,g,ha,hb,hf,hg,hna,hnb,hnf,hng⟩ := square_grid N p c hN hp (by unfold mu at hc; omega) hr
      have hef : e=f := same_ends_same_edge N hN e f (hends.trans hf.symm)
      subst e
      exact False.elim (hnf he)
    · by_cases hl : c+1 ≤ min (N-p) (p-2)
      · obtain ⟨a,b,f,g,ha,hb,hf,hg,hna,hnb,hnf,hng⟩ := square_grid N (p-1) c hN (by unfold mu at hc; omega) (by omega) (by omega)
        have heq : p-1+1=p := by unfold mu at hc; omega
        rw [heq] at hg
        have heg : e=g := same_ends_same_edge N hN e g (hends.trans hg.symm)
        subst e
        exact False.elim (hng he)
      · have hs : N+1=2*p := by unfold mu at hc; omega
        have hct : c+1=mu N p := by unfold mu at *; omega
        refine ⟨p,hp,hpN,Or.inr (Or.inr hs),?_⟩
        rw [hends,hct]
        exact Or.inr rfl

lemma staircase_bridges_pendant_candidate (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (he : IsBridge (buildGraph N (staircase N)) e) :
    ∃ k : Fin N, (((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
        ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k) ∧
      degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1 := by
  obtain ⟨p,hp,hpN,hs,hends⟩ := bridge_special N hN e he
  let k : Fin N := ⟨p-1,by omega⟩
  have hk : k.val+1=p := by dsimp [k]; omega
  refine ⟨k,?_,?_⟩
  · rw [boundary_gridV,hk]; exact hends
  · rw [boundary_gridV,hk]; exact special_degree_one N p hN hp hpN hs e hends

lemma degree_card_incident (N : ℕ) (hN : 3 ≤ N) (v : Fin (stGraph N).vertexCount) :
    degree (stGraph N) v = (Finset.univ.filter fun e : Fin (stGraph N).edgeCount =>
      ((stGraph N).ends e).1=v ∨ ((stGraph N).ends e).2=v).card := by
  rw [Finset.card_eq_sum_ones]; rw [Finset.sum_filter]
  unfold degree
  apply Finset.sum_congr rfl
  intro e he
  have hn := st_no_loop N hN e
  split_ifs <;> grind

lemma degree_one_unique (N : ℕ) (hN : 3 ≤ N) (v : Fin (stGraph N).vertexCount)
    (hdeg : degree (stGraph N) v=1) (e f : Fin (stGraph N).edgeCount)
    (he : ((stGraph N).ends e).1=v ∨ ((stGraph N).ends e).2=v)
    (hf : ((stGraph N).ends f).1=v ∨ ((stGraph N).ends f).2=v) : e=f := by
  rw [degree_card_incident N hN v] at hdeg
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hdeg
  have he' : e ∈ ({a} : Finset (Fin (stGraph N).edgeCount)) := by rw [← ha]; simp [he]
  have hf' : f ∈ ({a} : Finset (Fin (stGraph N).edgeCount)) := by rw [← ha]; simp [hf]
  simp only [Finset.mem_singleton] at he' hf'
  exact he'.trans hf'.symm

lemma degree_one_special (N p : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N)
    (hdeg : degree (stGraph N) (gridV N p (mu N p))=1) : p=1 ∨ p=N ∨ N+1=2*p := by
  by_contra hs
  have hp1 : 2 ≤ p := by omega
  have hpLast : p+1 ≤ N := by omega
  have hmu : 1 ≤ mu N p := by unfold mu; omega
  obtain ⟨e,he,hends⟩ := edgeS_exists N p (mu N p-1) hN hp hpN (by omega)
  have hlev : mu N p-1+1=mu N p := by omega
  have hei : ((stGraph N).ends e).1=gridV N p (mu N p) ∨
      ((stGraph N).ends e).2=gridV N p (mu N p) := by rw [hends,hlev]; exact Or.inr rfl
  by_cases hr : mu N p ≤ min (N-1-p) (p-1)
  · obtain ⟨f,hf,hfends⟩ := edgeE_exists N p (mu N p) hN hp hpLast hr
    have hfi : ((stGraph N).ends f).1=gridV N p (mu N p) ∨
        ((stGraph N).ends f).2=gridV N p (mu N p) := by rw [hfends]; exact Or.inl rfl
    have hef := degree_one_unique N hN _ hdeg e f hei hfi
    have heq := congrArg (fun a => ((stGraph N).ends a).1) hef
    rw [hends,hfends] at heq
    have hi := gridV_injective_of_eq heq hp hpN (by omega) hp hpN (le_refl _)
    omega
  · have hl : mu N p ≤ min (N-p) (p-2) := by unfold mu at *; omega
    obtain ⟨f,hf,hfends⟩ := edgeE_exists N (p-1) (mu N p) hN (by omega) (by omega) (by omega)
    have hpEq : p-1+1=p := by omega
    have hfi : ((stGraph N).ends f).1=gridV N p (mu N p) ∨
        ((stGraph N).ends f).2=gridV N p (mu N p) := by rw [hfends,hpEq]; exact Or.inr rfl
    have hef := degree_one_unique N hN _ hdeg e f hei hfi
    have heq := congrArg (fun a => ((stGraph N).ends a).1) hef
    rw [hends,hfends] at heq
    have hi := gridV_injective_of_eq heq hp hpN (by omega) (by omega) (by omega) (by unfold mu at *; omega)
    omega

end OG.L4
