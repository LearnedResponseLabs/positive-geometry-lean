/- SPDX-License-Identifier: Apache-2.0 -/
import OG.SortedPlucker
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

theorem wordSign_append {k l m : ℕ} (f : Fin k → Fin m) (g : Fin l → Fin m)
    (hne : ∀ i j, f i ≠ g j) :
    wordSign (Fin.append f g) = wordSign f * wordSign g *
      ∏ j, ∏ i, if g j < f i then (-1 : ℤ) else 1 := by
  have hlt (i j) : (if f i < g j then (1 : ℤ) else -1) = if g j < f i then -1 else 1 := by
    have hh := hne i j
    split_ifs <;> omega
  have hcc (i j : Fin k) : Fin.castAdd l i < Fin.castAdd l j ↔ i < j := Iff.rfl
  have hcn (i : Fin k) (j : Fin l) : Fin.castAdd l i < Fin.natAdd k j := by
    change i.val < k+j.val
    omega
  have hnc (i : Fin l) (j : Fin k) : ¬ Fin.natAdd k i < Fin.castAdd l j := by
    change ¬ k+i.val < j.val
    omega
  simp only [wordSign,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  simp only [hcc,Fin.natAdd_lt_natAdd_iff,hcn,hnc,if_false,if_true,Finset.prod_const_one,mul_one,Finset.prod_mul_distrib,hlt]
  ring

def triangleSign (n : ℕ) : ℤ := ∏ j : Fin n, ∏ i : Fin n, if i < j then -1 else 1

theorem lower_sign_product {m : ℕ} (a : Fin m) :
    (∏ b : Fin m, if b < a then (-1 : ℤ) else 1) = (-1) ^ a.val := by
  rw [← Finset.prod_filter]
  have he : Finset.univ.filter (fun b : Fin m => b < a) = Finset.Iio a := by ext b; simp
  rw [he,Finset.prod_const]
  simp

theorem orderEmb_prod {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) (f : Fin m → ℤ) :
    (∏ j : Fin n, f (I.orderEmbOfFin hI j)) = ∏ a ∈ I, f a := by
  rw [← Finset.prod_attach I f]
  exact Fintype.prod_equiv (I.orderIsoOfFin hI).toEquiv _ _ (fun _ => rfl)

theorem split_word_sign {m n l : ℕ} (I : Finset (Fin m)) (hI : I.card = n) (hC : Iᶜ.card = l) :
    wordSign (Fin.append (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hC)) * triangleSign n =
      ∏ a ∈ I, (-1 : ℤ)^a.val := by
  let f := I.orderEmbOfFin hI
  let g := Iᶜ.orderEmbOfFin hC
  have hne (i j) : f i ≠ g j := by
    intro h
    have hf : f i ∈ I := (I.orderIsoOfFin hI i).property
    have hg : g j ∈ Iᶜ := (Iᶜ.orderIsoOfFin hC j).property
    exact (Finset.mem_compl.mp hg) (h ▸ hf)
  have hfmono := (I.orderEmbOfFin hI).strictMono
  have hgmono := (Iᶜ.orderEmbOfFin hC).strictMono
  rw [wordSign_append _ _ hne,wordSign_mono _ hfmono,wordSign_mono _ hgmono,one_mul,one_mul]
  have hcross : (∏ j : Fin l, ∏ i : Fin n, if g j < f i then (-1 : ℤ) else 1) =
      ∏ a ∈ I, ∏ b ∈ Iᶜ, if b < a then (-1 : ℤ) else 1 := by
    rw [Finset.prod_comm]
    have hgprod (a : Fin m) := orderEmb_prod Iᶜ hC (fun b => if b < a then (-1 : ℤ) else 1)
    dsimp only [f,g]
    simp_rw [hgprod]
    exact orderEmb_prod I hI (fun a => ∏ b ∈ Iᶜ, if b < a then (-1 : ℤ) else 1)
  rw [hcross]
  have hinternal : triangleSign n = ∏ a ∈ I, ∏ b ∈ I, if b < a then (-1 : ℤ) else 1 := by
    unfold triangleSign
    have hh (i j) : (f i < f j) = (i < j) := propext (I.orderEmbOfFin hI).lt_iff_lt
    simp_rw [← hh]
    have hiprod (a : Fin m) := orderEmb_prod I hI (fun b => if b < a then (-1 : ℤ) else 1)
    dsimp only [f]
    simp_rw [hiprod]
    exact orderEmb_prod I hI (fun a => ∏ b ∈ I, if b < a then (-1 : ℤ) else 1)
  rw [hinternal,mul_comm,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  rw [Finset.prod_mul_prod_compl,lower_sign_product]

def evenWord (N : ℕ) : Fin N → Fin (2*N) := fun i => ⟨2*i.val,by omega⟩
def oddWord (N : ℕ) : Fin N → Fin (2*N) := fun i => ⟨2*i.val+1,by omega⟩

theorem even_odd_word_sign (N : ℕ) : wordSign (Fin.append (evenWord N) (oddWord N)) = triangleSign N := by
  have hmE : StrictMono (evenWord N) := by intro i j h; change 2*i.val < 2*j.val; omega
  have hmO : StrictMono (oddWord N) := by intro i j h; change 2*i.val+1 < 2*j.val+1; omega
  have hne (i j) : evenWord N i ≠ oddWord N j := by
    intro h
    have hh := congrArg Fin.val h
    dsimp [evenWord,oddWord] at hh
    omega
  have hlt (i j) : oddWord N j < evenWord N i ↔ j < i := by
    change 2*j.val+1 < 2*i.val ↔ j.val < i.val
    omega
  rw [wordSign_append _ _ hne,wordSign_mono _ hmE,wordSign_mono _ hmO,one_mul,one_mul]
  simp only [hlt,triangleSign]
  rw [Finset.prod_comm]

theorem triangleSign_square (n : ℕ) : triangleSign n * triangleSign n = 1 := by
  have hh (i j : Fin n) : (if i < j then (-1 : ℤ) else 1) * (if i < j then (-1 : ℤ) else 1) = 1 := by
    split_ifs <;> norm_num
  calc
    _ = ∏ j : Fin n, ∏ i : Fin n,
        (if i < j then (-1 : ℤ) else 1) * (if i < j then (-1 : ℤ) else 1) := by
      simp only [triangleSign,Finset.prod_mul_distrib]
    _ = 1 := by simp only [hh,Finset.prod_const_one]

theorem parity_prod_univ (N : ℕ) : (∏ a : Fin (2*N), (-1 : ℤ)^a.val) = (-1)^N := by
  have hc (j : Fin N) (b : Fin 2) : (colEquiv N (j,b)).val = j.val*2+b.val := by
    simp [colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  have heven (j : ℕ) : (-1 : ℤ)^(j*2) = 1 := by rw [Nat.mul_comm,pow_mul]; norm_num
  rw [← (colEquiv N).prod_comp]
  simp only [Fintype.prod_prod_type,hc,Fin.prod_univ_two,Fin.val_zero,Fin.val_one,
    pow_add,heven,pow_zero,pow_one,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem parity_prod_compl {m : ℕ} (I : Finset (Fin m)) :
    (∏ a ∈ I, (-1 : ℤ)^a.val) * (∏ a ∈ Iᶜ, (-1 : ℤ)^a.val) = ∏ a : Fin m, (-1 : ℤ)^a.val :=
  Finset.prod_mul_prod_compl I _

end OG.L1
