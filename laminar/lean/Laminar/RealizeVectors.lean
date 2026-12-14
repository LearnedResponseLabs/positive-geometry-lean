/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSevenCore
namespace Laminar
lemma realize_cons_val_five {α : Type*} {m : ℕ} (x : α) (u : Fin (m+5) → α) :
    Matrix.vecCons x u 5 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))) := rfl
lemma realize_cons_val_six {α : Type*} {m : ℕ} (x : α) (u : Fin (m+6) → α) :
    Matrix.vecCons x u 6 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))) := rfl
end Laminar
