/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Interlacing
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma diagonal_values_unique {n : ℕ} (d e : Fin n → ℝ) (hd : Antitone d) (he : Antitone e)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : Bᴴ*B=1)
    (hD : Bᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * B =
      Matrix.diagonal (fun i => (e i : ℂ))) : d = e := by
  have hBt : B*Bᴴ=1 := mul_eq_one_comm.mp hB
  have hE : B * Matrix.diagonal (fun i => (e i : ℂ)) * Bᴴ =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hD]
    calc
      _ = (B*Bᴴ) * Matrix.diagonal (fun i => (d i : ℂ)) * (B*Bᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBt]; simp
  funext j
  apply le_antisymm
  · exact diagonal_compression_interlacing e d he hd Bᴴ
      (by simpa using hBt) (by simpa using hE) j.val j.isLt
  · exact diagonal_compression_interlacing d e hd he B hB hD j.val j.isLt

lemma topEig_of_sorted_frame {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (d : Fin n → ℝ) (hd : Antitone d)
    (hHU : H*U=U*Matrix.diagonal (fun i => (d i : ℂ))) (j : Fin n) :
    topEig hH j.val = d j := by
  obtain ⟨V,hV,hHV⟩ := sorted_spectral_frame H hH
  obtain ⟨hB,hD⟩ := compression_eigenframes H 1 U V d (fun i => topEig hH i.val)
    (by simp) hU hV hHU (by simpa using hHV)
  have he := diagonal_values_unique d (fun i => topEig hH i.val) hd (topEig_antitone hH)
    (Uᴴ*1*V) hB hD
  exact (congrFun he j).symm

end CyclicPoint.Layer8
