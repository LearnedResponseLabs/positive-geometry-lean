/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipBridge
import Laminar.FlipSides

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma flip_univ_erase_coe {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ((Finset.univ.erase a : Finset α) : Set α) = {b | b ≠ a} := by
  ext b; simp

lemma flip_inside_avoids_pair (X : Config n k) (C : Finset (Fin n))
    {w x y : Fin n} (hin : X w ∈ convexHull ℝ (X '' ((C.erase w : Finset (Fin n)) : Set (Fin n))))
    (hs : PairSplits X C x y) : w ≠ x ∧ w ≠ y := by
  obtain ⟨g,hz,hp,hn⟩ := hs
  constructor
  · rintro rfl
    have hnon : convexHull ℝ (X '' ((C.erase w : Finset (Fin n)) : Set (Fin n))) ⊆
        g ⁻¹' Set.Iic 0 := by
      apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g)
      rintro _ ⟨c,hc,rfl⟩
      obtain ⟨hcw,hc⟩ := Finset.mem_erase.mp hc
      by_cases hcy : c = y
      · subst c; exact hn.le
      · exact le_of_eq (hz c hc hcw hcy)
    exact hp.not_ge (hnon hin)
  · rintro rfl
    have hnon : convexHull ℝ (X '' ((C.erase w : Finset (Fin n)) : Set (Fin n))) ⊆
        g ⁻¹' Set.Ici 0 := by
      apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
      rintro _ ⟨c,hc,rfl⟩
      obtain ⟨hcw,hc⟩ := Finset.mem_erase.mp hc
      by_cases hcx : c = x
      · subst c; exact hp.le
      · exact le_of_eq (hz c hc hcx hcw).symm
    exact hn.not_ge (hnon hin)

lemma flip_inside_singleton_side (X : Config (k+2) k) (hgp : GeneralPosition X)
    {w : Fin (k+2)}
    (hin : X w ∈ convexHull ℝ (X '' ((Finset.univ.erase w : Finset (Fin (k+2))) : Set (Fin (k+2))))) :
    posSide X = {w} ∨ negSide X = {w} := by
  classical
  rcases lt_or_gt_of_ne (cellCircuit_ne_zero X hgp w) with hn | hp
  · right
    ext i
    simp only [negSide,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hiw
      have hs := (splitPair_iff X hgp (Ne.symm hiw)).mpr (mul_pos_of_neg_of_neg hn hi)
      have hh := flip_inside_avoids_pair X Finset.univ hin
        ((flip_pairSplits_iff X hgp (Ne.symm hiw)).mpr hs)
      exact hh.1 rfl
    · rintro rfl; exact hn
  · left
    ext i
    simp only [posSide,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hiw
      have hs := (splitPair_iff X hgp (Ne.symm hiw)).mpr (mul_pos hp hi)
      have hh := flip_inside_avoids_pair X Finset.univ hin
        ((flip_pairSplits_iff X hgp (Ne.symm hiw)).mpr hs)
      exact hh.1 rfl
    · rintro rfl; exact hp

lemma flip_inside_no_cover (X : Config 4 2) (hgp : GeneralPosition X)
    {w x y : Fin 4} (hxy : x ≠ y)
    (hin : X w ∈ convexHull ℝ (X '' ((Finset.univ.erase w : Finset (Fin 4)) : Set (Fin 4))))
    (hs : SplitPair X hxy) : ¬ PairCovers X Finset.univ x y := by
  intro hc
  have hc' : hull X = convexHull ℝ (X '' {i | i ≠ y}) ∪ convexHull ℝ (X '' {i | i ≠ x}) := by
    simpa only [PairCovers,flip_univ_erase_coe,Finset.coe_univ,Set.image_univ,hull,Set.union_comm] using hc
  have hh := (split_covers_iff X hgp hxy hs).mp hc'
  have ha := flip_sides_card_add X hgp
  have hb := flip_inside_singleton_side X hgp hin
  have hp : ({x,y} : Finset (Fin 4)).card = 2 := Finset.card_pair hxy
  rcases hb with hb | hb <;> rcases hh with hh | hh <;>
    have he := congrArg Finset.card hh <;>
    simp only [hb,Finset.card_singleton] at ha he <;> omega

lemma flip_cell_hull (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k+2) :
    hull (cellConfig X C hC) = convexHull ℝ (X '' (C : Set (Fin n))) := by
  unfold hull cellConfig
  change convexHull ℝ (Set.range (X ∘ C.orderEmbOfFin hC)) = _
  rw [Set.range_comp,Finset.range_orderEmbOfFin]

lemma flip_cell_erase_hull (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k+2)
    (i : Fin (k+2)) :
    convexHull ℝ (cellConfig X C hC '' {j | j ≠ i}) =
      convexHull ℝ (X '' ((C.erase (C.orderEmbOfFin hC i) : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have hP : cellPull C hC (C.erase (C.orderEmbOfFin hC i)) = Finset.univ.erase i := by
    ext j
    simp [cellPull,C.orderEmbOfFin_mem hC,(C.orderEmbOfFin hC).injective.eq_iff]
  have hh := cellPull_hull X C hC (C.erase (C.orderEmbOfFin hC i)) (Finset.erase_subset _ _)
  rw [hP] at hh
  simpa only [flip_univ_erase_coe] using hh

lemma flip_inside_no_cover_cell (X : Config n 2) (hgp : GeneralPosition X)
    (C : Finset (Fin n)) (hC : C.card = 4) {w x y : Fin n}
    (hw : w ∈ C) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hin : X w ∈ convexHull ℝ (X '' ((C.erase w : Finset (Fin n)) : Set (Fin n))))
    (hs : PairSplits X C x y) : ¬ PairCovers X C x y := by
  classical
  obtain ⟨a,ha⟩ : x ∈ Set.range (C.orderEmbOfFin hC) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨b,hb⟩ : y ∈ Set.range (C.orderEmbOfFin hC) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨c,hc⟩ : w ∈ Set.range (C.orderEmbOfFin hC) := by rw [Finset.range_orderEmbOfFin]; exact hw
  have hab : a ≠ b := by intro h; apply hxy; rw [← ha,← hb,h]
  have hgp' := cellConfig_gp X hgp C hC
  have hs' : PairSplits (cellConfig X C hC) Finset.univ a b := by
    obtain ⟨g,hz,hp,hn⟩ := hs
    refine ⟨g,?_,?_,?_⟩
    · intro d _ hda hdb
      exact hz _ (C.orderEmbOfFin_mem hC d)
        (fun h => hda ((C.orderEmbOfFin hC).injective (h.trans ha.symm)))
        (fun h => hdb ((C.orderEmbOfFin hC).injective (h.trans hb.symm)))
    · simpa [cellConfig,ha] using hp
    · simpa [cellConfig,hb] using hn
  have hin' : cellConfig X C hC c ∈ convexHull ℝ
      (cellConfig X C hC '' ((Finset.univ.erase c : Finset (Fin 4)) : Set (Fin 4))) := by
    rw [flip_univ_erase_coe,flip_cell_erase_hull,hc]
    simpa [cellConfig,hc] using hin
  intro hcover
  apply flip_inside_no_cover _ hgp' hab hin' ((flip_pairSplits_iff _ hgp' hab).mp hs')
  unfold PairCovers
  rw [flip_univ_erase_coe,flip_univ_erase_coe,Finset.coe_univ,Set.image_univ]
  change hull (cellConfig X C hC) = _
  rw [flip_cell_hull,flip_cell_erase_hull,flip_cell_erase_hull,ha,hb]
  exact hcover

theorem nonconvex_face (X : Config n 2) (hgp : GeneralPosition X) {T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)} (hf : InteriorFace 2 T t₁ t₂) {w : Fin n}
    (hw : w ∈ t₁ ∪ t₂) (hin : X w ∈ convexHull ℝ (X '' (((t₁ ∪ t₂).erase w : Finset (Fin n)) : Set (Fin n)))) :
    w ∈ t₁ ∩ t₂ ∧ (∀ x y : Fin n, x ≠ y → t₁ ∩ t₂ = {x, y} → ¬ PairSplits X (t₁ ∪ t₂) x y) ∧
      ∀ p ∈ flipPairs X T t₁ t₂, w ∉ p ∧ ∀ x y : Fin n, p = {x, y} → ¬ PairCovers X (t₁ ∪ t₂) x y := by
  classical
  have hC : (t₁ ∪ t₂).card = 4 := by
    have hh := Finset.card_union_add_card_inter t₁ t₂
    rw [hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2] at hh
    omega
  obtain ⟨a,b,ha,hb,hab,hA,hB,_⟩ := flip_face_pair hf
  have hs : PairSplits X (t₁ ∪ t₂) a b :=
    flip_pair_of_complement_disjoint X hgp _ hC ha hb hab (by
      simpa only [← hA,← hB] using tiling_laminar X ht t₁ hf.1 t₂ hf.2.1 hf.2.2.1)
  have hwa := flip_inside_avoids_pair X _ hin hs
  have hwi : w ∈ t₁ ∩ t₂ :=
    Finset.mem_inter.mpr ⟨hA ▸ Finset.mem_erase.mpr ⟨hwa.2,hw⟩,
      hB ▸ Finset.mem_erase.mpr ⟨hwa.1,hw⟩⟩
  refine ⟨hwi,?_,?_⟩
  · intro x y _ he hs
    have hh := flip_inside_avoids_pair X _ hin hs
    rw [he] at hwi
    simpa [hh.1,hh.2] using hwi
  · intro p hp
    obtain ⟨u,hu,v,hv,huv,rfl,_,Sp',ht'⟩ := hp
    have hne : (t₁ ∪ t₂).erase v ≠ (t₁ ∪ t₂).erase u := by
      intro he
      have hm : u ∈ (t₁ ∪ t₂).erase v := by simp [hu,huv]
      rw [he] at hm
      exact Finset.notMem_erase _ _ hm
    have hs' : PairSplits X (t₁ ∪ t₂) u v :=
      flip_pair_of_complement_disjoint X hgp _ hC hu hv huv
        (tiling_laminar X ht' _ (by simp [resplit]) _ (by simp [resplit]) hne)
    have hh := flip_inside_avoids_pair X _ hin hs'
    refine ⟨by simp [hh.1,hh.2],?_⟩
    have hn := flip_inside_no_cover_cell X hgp _ hC hw hu hv huv hin hs'
    intro x y he
    have hu' : u = x ∨ u = y := by
      have hm : u ∈ ({x,y} : Finset (Fin n)) := he ▸ (by simp : u ∈ ({u,v} : Finset (Fin n)))
      simpa using hm
    have hv' : v = x ∨ v = y := by
      have hm : v ∈ ({x,y} : Finset (Fin n)) := he ▸ (by simp : v ∈ ({u,v} : Finset (Fin n)))
      simpa using hm
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hn
    · simpa only [PairCovers,Set.union_comm] using hn
    · exact False.elim (huv rfl)

end Laminar
