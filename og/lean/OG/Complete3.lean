/- SPDX-License-Identifier: Apache-2.0
   Generated exhaustive case proof; the kernel checks every case. -/
import OG.Defs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem catalogue_complete_3 (p : Matching 3) : p.encode ∈ Raw.matchings 3 := by
  have bound : (p.partner (⟨0, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨0, by decide⟩ : Fin 6)).isLt
  have nf : (p.partner (⟨0, by decide⟩ : Fin 6)).val ≠ 0 := by
    intro h; exact p.noFixed (⟨0, by decide⟩ : Fin 6) (Fin.ext h)
  have cases : (p.partner (⟨0, by decide⟩ : Fin 6)).val = 1 ∨ (p.partner (⟨0, by decide⟩ : Fin 6)).val = 2 ∨ (p.partner (⟨0, by decide⟩ : Fin 6)).val = 3 ∨ (p.partner (⟨0, by decide⟩ : Fin 6)).val = 4 ∨ (p.partner (⟨0, by decide⟩ : Fin 6)).val = 5 := by omega
  rcases cases with case1 | case2 | case3 | case4 | case5
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext case1
    have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 6)
    have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
    have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
      intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
    have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
      intro h
      have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
      rw [hval, h1] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 6)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 6)).val = 5 := by omega
    rcases cases with case3 | case4 | case5
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨4, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 6)).val = 5 := by omega
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 6)
      have hp : p.encode = [1, 0, 3, 2, 5, 4] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [1, 0, 3, 2, 5, 4]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 5 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [1, 0, 4, 5, 2, 3] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [1, 0, 4, 5, 2, 3]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 4 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext cases
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [1, 0, 5, 4, 3, 2] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [1, 0, 5, 4, 3, 2]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext case2
    have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 6)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨1, by decide⟩ : Fin 6)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 6) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded2 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 2 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h2] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 6)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 5 := by omega
    rcases cases with case3 | case4 | case5
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨4, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 6)).val = 5 := by omega
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 6)
      have hp : p.encode = [2, 3, 0, 1, 5, 4] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [2, 3, 0, 1, 5, 4]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 5 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [2, 4, 0, 5, 1, 3] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [2, 4, 0, 5, 1, 3]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 4 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext cases
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [2, 5, 0, 4, 3, 1] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [2, 5, 0, 4, 3, 1]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext case3
    have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 6)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨1, by decide⟩ : Fin 6)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 6) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded3 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 3 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h3] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 6)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 5 := by omega
    rcases cases with case2 | case4 | case5
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨4, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 6)).val = 5 := by omega
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 6)
      have hp : p.encode = [3, 2, 1, 0, 5, 4] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [3, 2, 1, 0, 5, 4]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 5 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [3, 4, 5, 0, 1, 2] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [3, 4, 5, 0, 1, 2]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 4 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext cases
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [3, 5, 4, 0, 2, 1] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [3, 5, 4, 0, 2, 1]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext case4
    have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 6)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨1, by decide⟩ : Fin 6)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 6) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded4 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 4 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h4] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 6)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 5 := by omega
    rcases cases with case2 | case3 | case5
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 5 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [4, 2, 1, 5, 0, 3] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [4, 2, 1, 5, 0, 3]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 5 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext cases
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [4, 3, 5, 1, 0, 2] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [4, 3, 5, 1, 0, 2]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 3 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext cases
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [4, 5, 3, 2, 0, 1] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [4, 5, 3, 2, 0, 1]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext case5
    have h5 : p.partner (⟨5, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 6)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨1, by decide⟩ : Fin 6)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 6) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded5 : (p.partner (⟨1, by decide⟩ : Fin 6)).val ≠ 5 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 6)
      rw [hval, h5] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 6)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 6)).val = 4 := by omega
    rcases cases with case2 | case3 | case4
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨3, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 6)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 6)).val = 4 := by omega
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext cases
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 6)
      have hp : p.encode = [5, 2, 1, 4, 3, 0] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [5, 2, 1, 4, 3, 0]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 4 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext cases
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [5, 3, 4, 1, 2, 0] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [5, 3, 4, 1, 2, 0]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 6)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 6)).val < 6 := (p.partner (⟨2, by decide⟩ : Fin 6)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 6) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 6)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 6)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 6)).val = 3 := by omega
      have h2 : p.partner (⟨2, by decide⟩ : Fin 6) = (⟨3, by decide⟩ : Fin 6) := Fin.ext cases
      have h3 : p.partner (⟨3, by decide⟩ : Fin 6) = (⟨2, by decide⟩ : Fin 6) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 6)
      have hp : p.encode = [5, 4, 3, 2, 1, 0] := by
        change [(p.partner (⟨0, by decide⟩ : Fin 6)).val, (p.partner (⟨1, by decide⟩ : Fin 6)).val, (p.partner (⟨2, by decide⟩ : Fin 6)).val, (p.partner (⟨3, by decide⟩ : Fin 6)).val, (p.partner (⟨4, by decide⟩ : Fin 6)).val, (p.partner (⟨5, by decide⟩ : Fin 6)).val] = [5, 4, 3, 2, 1, 0]
        rw [h0, h1, h2, h3, h4, h5]
      rw [hp]
      decide +kernel
end OG
#print axioms OG.catalogue_complete_3
