/- SPDX-License-Identifier: Apache-2.0 -/
import OG.GammaDefs
import OG.TableSound
set_option backward.isDefEq.respectTransparency false
namespace OG.TableCertificate

def vertices (N s t : ℕ) := (next N t).filter fun a => bit N s a

def adjacent (N s a b : ℕ) := a != b && (next N a).any fun r =>
  (next N b).contains r && bit N s r

private theorem gamma_extract {N : ℕ} (h : OG.Raw.gammaConnected N = true)
    (s t : Index N) (hst : bit N s.val t.val = true) :
    OG.Raw.connected (vertices N s.val t.val) (adjacent N s.val) = true := by
  change (List.range (OG.Raw.matchings N).length).all (fun t =>
    (List.range (OG.Raw.matchings N).length).all (fun s =>
      if bit N s t then OG.Raw.connected (vertices N s t) (adjacent N s) else true)) = true at h
  have ht := List.all_eq_true.mp h t.val (by simpa using t.isLt)
  have hst' := List.all_eq_true.mp ht s.val (by simpa using s.isLt)
  simpa only [hst,ite_true] using hst'

private theorem adjacent_symm (N s : ℕ) : ∀ a b, adjacent N s a b = true → adjacent N s b a = true := by
  intro a b h
  simp only [adjacent,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,bne_iff_ne] at h ⊢
  obtain ⟨hne,r,hra,hrb,hr⟩ := h
  exact ⟨hne.symm,r,hrb,hra,hr⟩

theorem gamma_of_certificate {N : ℕ} (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (hd : DecodeLaw N) (hc : ClosedLaw N) (hs : StepLaw N)
    (hg : OG.Raw.gammaConnected N = true) (sigma tau : OG.Matching N)
    (hst : OG.UncrossLE sigma tau) : OG.GammaConnected sigma tau := by
  let si := smallIndex N hlo hhi sigma
  let ti := smallIndex N hlo hhi tau
  have ds : decode N si.val = sigma := decode_index hlo hhi hd sigma
  have dt : decode N ti.val = tau := decode_index hlo hhi hd tau
  have bs : bit N si.val ti.val = true := (table_exact hlo hhi hd hc hs si ti).mpr (by simpa only [ds,dt] using hst)
  have graph := gamma_extract hg si ti bs
  have paths := OG.connected_sound (vertices N si.val ti.val) (adjacent N si.val) (adjacent_symm N si.val) graph
  have vertex_map (u : ℕ) (hu : u ∈ vertices N si.val ti.val) : OG.GammaVertex sigma tau (decode N u) := by
    obtain ⟨hun,hub⟩ := List.mem_filter.mp hu
    let ui : Index N := ⟨u,next_bound hc ti hun⟩
    constructor
    · have hh := (covers_iff hd hc ui ti).mpr hun
      simpa only [dt] using hh
    · have hh := (table_exact hlo hhi hd hc hs si ui).mp hub
      simpa only [ds] using hh
  intro a ha b hb
  let ai := smallIndex N hlo hhi a
  let bi := smallIndex N hlo hhi b
  have da : decode N ai.val = a := decode_index hlo hhi hd a
  have db : decode N bi.val = b := decode_index hlo hhi hd b
  have av : ai.val ∈ vertices N si.val ti.val := by
    apply List.mem_filter.mpr
    exact ⟨(covers_iff hd hc ai ti).mp (by simpa only [da,dt] using ha.1),
      (table_exact hlo hhi hd hc hs si ai).mpr (by simpa only [ds,da] using ha.2)⟩
  have bv : bi.val ∈ vertices N si.val ti.val := by
    apply List.mem_filter.mpr
    exact ⟨(covers_iff hd hc bi ti).mp (by simpa only [db,dt] using hb.1),
      (table_exact hlo hhi hd hc hs si bi).mpr (by simpa only [ds,db] using hb.2)⟩
  have path := paths ai.val av bi.val bv
  have edge_map : ∀ x y, (x ∈ vertices N si.val ti.val ∧ y ∈ vertices N si.val ti.val ∧ adjacent N si.val x y = true) →
      OG.GammaVertex sigma tau (decode N x) ∧ OG.GammaVertex sigma tau (decode N y) ∧
        OG.GammaEdge sigma (decode N x) (decode N y) := by
    rintro x y ⟨hx,hy,hxy⟩
    refine ⟨vertex_map x hx,vertex_map y hy,?_⟩
    let xi : Index N := ⟨x,next_bound hc ti (List.mem_filter.mp hx).1⟩
    let yi : Index N := ⟨y,next_bound hc ti (List.mem_filter.mp hy).1⟩
    simp only [adjacent,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,bne_iff_ne] at hxy
    obtain ⟨hne,r,hrx,hry,hr⟩ := hxy
    let ri : Index N := ⟨r,next_bound hc xi hrx⟩
    refine ⟨?_,decode N r,(covers_iff hd hc ri xi).mpr hrx,(covers_iff hd hc ri yi).mpr hry,?_⟩
    · intro he
      have hi := congrArg (@index N) he
      have hix := (hd xi).2
      have hiy := (hd yi).2
      change index (decode N x) = x at hix
      change index (decode N y) = y at hiy
      rw [hix,hiy] at hi
      exact hne hi
    · have hh := (table_exact hlo hhi hd hc hs si ri).mp hr
      simpa only [ds] using hh
  have moved : Relation.ReflTransGen (fun x y : OG.Matching N =>
      OG.GammaVertex sigma tau x ∧ OG.GammaVertex sigma tau y ∧ OG.GammaEdge sigma x y)
      (decode N ai.val) (decode N bi.val) :=
    Relation.ReflTransGen.lift (decode N) edge_map _ _ path
  simpa only [da,db] using moved
end OG.TableCertificate
