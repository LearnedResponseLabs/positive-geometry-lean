/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Reachability
import OG.Completeness
import OG.Order
set_option backward.isDefEq.respectTransparency false
namespace OG.TableCertificate
abbrev Index (N : ℕ) := Fin (OG.Raw.matchings N).length

def rawAt (N i : ℕ) := (OG.Raw.matchings N).getD i []
def decode (N i : ℕ) : OG.Matching N := (OG.fromList N (rawAt N i)).getD (OG.top N)
def index {N : ℕ} (p : OG.Matching N) := (OG.Raw.matchings N).idxOf p.encode
def next (N i : ℕ) := (OG.Raw.adjacency N true).getD i []
def bit (N s t : ℕ) := ((OG.Raw.closureTable N true).getD t 0).testBit s

def DecodeLaw (N : ℕ) : Prop := ∀ i : Index N,
  (decode N i.val).encode = rawAt N i.val ∧ index (decode N i.val) = i.val

def ClosedLaw (N : ℕ) : Prop := ∀ i : Index N,
  (OG.Raw.lowerCovers (rawAt N i.val)).all (OG.Raw.matchings N).contains = true

def StepLaw (N : ℕ) : Prop := ∀ s t : Index N,
  bit N s.val t.val = true ↔ s = t ∨ (next N t.val).any (fun u => bit N s.val u) = true

instance (N : ℕ) : Decidable (DecodeLaw N) := by unfold DecodeLaw; infer_instance
instance (N : ℕ) : Decidable (ClosedLaw N) := by unfold ClosedLaw; infer_instance
instance (N : ℕ) : Decidable (StepLaw N) := by unfold StepLaw; infer_instance

private theorem at_index {N : ℕ} (p : OG.Raw.Partner) (h : p ∈ OG.Raw.matchings N) :
    rawAt N ((OG.Raw.matchings N).idxOf p) = p := by
  have hi := List.idxOf_lt_length_of_mem h
  simp [rawAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem_idxOf]

private theorem next_eq {N : ℕ} (i : Index N) : next N i.val =
    (OG.Raw.lowerCovers (rawAt N i.val)).map (OG.Raw.matchings N).idxOf := by
  simp [next,OG.Raw.adjacency,rawAt,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem i.isLt]

def smallIndex (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4) (p : OG.Matching N) : Index N :=
  ⟨index p,List.idxOf_lt_length_of_mem (OG.catalogue_complete_small N hlo hhi p)⟩

theorem decode_index {N : ℕ} (hlo : 1 ≤ N) (hhi : N ≤ 4) (hd : DecodeLaw N)
    (p : OG.Matching N) : decode N (index p) = p := by
  apply OG.encode_injective N
  have he := (hd (smallIndex N hlo hhi p)).1
  change (decode N (index p)).encode = rawAt N (index p) at he
  rw [he]
  exact at_index p.encode (OG.catalogue_complete_small N hlo hhi p)

theorem next_bound {N : ℕ} (hc : ClosedLaw N) (t : Index N) {u : ℕ}
    (hu : u ∈ next N t.val) : u < (OG.Raw.matchings N).length := by
  rw [next_eq t] at hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  have hp' : p ∈ OG.Raw.matchings N := by simpa using List.all_eq_true.mp (hc t) p hp
  exact List.idxOf_lt_length_of_mem hp'

theorem covers_iff {N : ℕ} (hd : DecodeLaw N) (hc : ClosedLaw N) (s t : Index N) :
    OG.Covers (decode N s.val) (decode N t.val) ↔ s.val ∈ next N t.val := by
  have hm : rawAt N s.val ∈ OG.Raw.lowerCovers (rawAt N t.val) ↔
      OG.Covers (decode N s.val) (decode N t.val) := by
    simp only [OG.Raw.lowerCovers,List.mem_filter,beq_iff_eq]
    simp only [OG.Covers,OG.Resolves,OG.xing,(hd s).1,(hd t).1]
  rw [← hm,next_eq t]
  constructor
  · intro h
    apply List.mem_map.mpr
    refine ⟨rawAt N s.val,h,?_⟩
    have hi := (hd s).2
    simpa only [index,(hd s).1] using hi
  · intro h
    obtain ⟨p,hp,hi⟩ := List.mem_map.mp h
    have hp' : p ∈ OG.Raw.matchings N := by simpa using List.all_eq_true.mp (hc t) p hp
    have heq : p = rawAt N s.val := by rw [←hi,at_index p hp']
    simpa [heq] using hp

end OG.TableCertificate
