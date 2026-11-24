/- SPDX-License-Identifier: Apache-2.0
Executable S1 translation. No proof claim is attached to this evaluator. -/
import Mathlib.Data.Int.Basic
namespace CyclicPoint.Layer1.Finite
/-- All subsets in increasing label order, including the empty subset. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: xs => let t := subsets xs; t ++ t.map (a :: ·)
def signs : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => let t := signs n; t.map ((-1) :: ·) ++ t.map (1 :: ·)
def evenValue (xs ys : List Nat) : Int := Id.run do
  if xs.isEmpty then return 1
  let common := ys.filter (xs.contains ·)
  let mut total : Int := 0
  for es in signs common.length do
    let yy := ys.map fun (y : Nat) => 3 * (Int.ofNat y) +
      if common.contains y then es[common.idxOf y]! else 0
    let q := xs.map fun (x : Nat) => (yy.filter (· < 3 * (Int.ofNat x))).length
    if q == List.range xs.length || q == (List.range xs.length).map (· + 1) then
      total := total + 2^(xs.length-1)
  return total / (2^common.length : Int)
def oddValue (xs ys : List Nat) : Int := Id.run do
  let mut total : Int := 0
  for a in List.range xs.length do
    for b in List.range ys.length do
      total := total + (-1 : Int)^(a+b) * evenValue (xs.eraseIdx a) (ys.eraseIdx b)
  return total
end CyclicPoint.Layer1.Finite
