/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenGenericPoint
import Laminar.FrozenCapping
noncomputable section
open Classical
namespace Laminar
variable {m n k : ℕ}

lemma frozen_map_capping (X : Config n k) (e : Fin m ↪ Fin n)
    {C S : Finset (Fin m)} {caps : Finset (Finset (Fin m))}
    (hc : Capping (fun i => X (e i)) C S caps) :
    Capping X (C.map e) (S.map e) (caps.image (fun t => t.map e)) := by
  induction hc with
  | core => simpa using (Capping.core (X := X) (C := C.map e))
  | @cap S F caps p hc hp hFC hb ih =>
    simpa only [Finset.map_insert, Finset.image_insert] using
      Capping.cap ih (by simpa) (Finset.map_subset_map.mpr hFC) ((frozen_map_beyond X e S F p).mpr hb)

lemma frozen_append_univ : insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) =
    (Finset.univ : Finset (Fin (n+1))) := by
  ext a
  simp only [Finset.mem_univ, iff_true]
  by_cases he : a = Fin.last n
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a.castPred he, Finset.mem_univ _, by simp⟩)

lemma frozen_cap_empty (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {caps : Finset (Finset (Fin n))} (hc : Capping X C Finset.univ caps) :
    ∃ (m : ℕ) (Y : Config m k) (e : Fin n ↪ Fin m) (caps' : Finset (Finset (Fin m))),
      GeneralPosition Y ∧ (∀ i, Y (e i) = X i) ∧ Capping Y (C.map e) Finset.univ caps' ∧
      (∀ F ∈ (∅ : Finset (Finset (Fin n))), ∃ t ∈ caps', F.map e ⊆ t) ∧
      (∀ t ∈ caps, t.map e ∈ caps') := by
  refine ⟨n,X,Function.Embedding.refl _,caps,hgp,by simp,?_,by simp,?_⟩
  · simpa using hc
  · simpa

lemma frozen_cap_finite (d : ℕ) : ∀ {n : ℕ} (X : Config n k),
    1 ≤ k → GeneralPosition X → k + 1 ≤ n →
    ∀ (C : Finset (Fin n)) (caps todo : Finset (Finset (Fin n))),
    Capping X C Finset.univ caps → todo.card ≤ d →
    (∀ F ∈ todo, SupportingIn X Finset.univ F ∧ F ⊆ C) →
    ∃ (m : ℕ) (Y : Config m k) (e : Fin n ↪ Fin m) (caps' : Finset (Finset (Fin m))),
      GeneralPosition Y ∧ (∀ i, Y (e i) = X i) ∧ Capping Y (C.map e) Finset.univ caps' ∧
      (∀ F ∈ todo, ∃ t ∈ caps', F.map e ⊆ t) ∧
      (∀ t ∈ caps, t.map e ∈ caps') := by
  induction d with
  | zero =>
    intro n X hk hgp hn C caps todo hc hd ht
    have he : todo = ∅ := Finset.card_eq_zero.mp (by omega)
    subst todo
    exact frozen_cap_empty X hgp hc
  | succ d ih =>
    intro n X hk hgp hn C caps todo hc hd ht
    by_cases he : todo = ∅
    · subst todo; exact frozen_cap_empty X hgp hc
    obtain ⟨F,hF⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨y,hgpY,hb⟩ := frozen_add_cap_point X hk hgp hn (ht F hF).1
    let Y := frozenAppend X y
    let e₀ : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
    have heq : (fun i => Y (e₀ i)) = X := by funext i; simp [Y,e₀]
    let caps₁ := insert (insert (Fin.last n) (F.map e₀)) (caps.image (fun t => t.map e₀))
    let todo₁ := (todo.erase F).image (fun G => G.map e₀)
    have hc₀ : Capping Y (C.map e₀) (Finset.univ.map e₀) (caps.image (fun t => t.map e₀)) := by
      apply frozen_map_capping Y e₀
      rwa [heq]
    have hc₁ : Capping Y (C.map e₀) Finset.univ caps₁ := by
      have hh := Capping.cap hc₀ (p := Fin.last n) (by simp [e₀])
        (Finset.map_subset_map.mpr (ht F hF).2) hb
      simpa only [e₀, frozen_append_univ] using hh
    have ht₁ : ∀ G ∈ todo₁, SupportingIn Y Finset.univ G ∧ G ⊆ C.map e₀ := by
      intro G hG
      obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨hneH,hH⟩ := Finset.mem_erase.mp hH
      have hHsup : SupportingIn Y (Finset.univ.map e₀) (H.map e₀) := by
        apply (frozen_map_supporting Y e₀ Finset.univ H).mpr
        simpa only [heq] using (ht H hH).1
      have hh := frozen_uncapped_supporting Y hb hHsup (fun he => hneH (Finset.map_injective e₀ he))
      refine ⟨?_,Finset.map_subset_map.mpr (ht H hH).2⟩
      simpa only [e₀, frozen_append_univ] using hh
    have hd₁ : todo₁.card ≤ d := by
      dsimp [todo₁]
      rw [Finset.card_image_of_injective _ (Finset.map_injective e₀), Finset.card_erase_of_mem hF]
      omega
    obtain ⟨m,Z,e₁,caps₂,hgpZ,hcompat,hcapZ,hcover,hkeep⟩ :=
      ih Y hk hgpY (by omega) (C.map e₀) caps₁ todo₁ hc₁ hd₁ ht₁
    refine ⟨m,Z,e₀.trans e₁,caps₂,hgpZ,?_,?_,?_,?_⟩
    · intro i
      change Z (e₁ (e₀ i)) = X i
      rw [hcompat]
      simp [Y,e₀]
    · simpa only [Finset.map_map] using hcapZ
    · intro G hG
      by_cases heG : G = F
      · subst G
        refine ⟨(insert (Fin.last n) (F.map e₀)).map e₁,
          hkeep _ (Finset.mem_insert_self _ _), ?_⟩
        rw [← Finset.map_map]
        exact Finset.map_subset_map.mpr (Finset.subset_insert _ _)
      · obtain ⟨t,ht,hsub⟩ := hcover (G.map e₀)
          (Finset.mem_image.mpr ⟨G,Finset.mem_erase.mpr ⟨heG,hG⟩,rfl⟩)
        exact ⟨t,ht,by simpa only [Finset.map_map] using hsub⟩
    · intro t ht
      have hh := hkeep (t.map e₀) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,ht,rfl⟩))
      simpa only [Finset.map_map] using hh

end Laminar
