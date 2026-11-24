/- SPDX-License-Identifier: Apache-2.0
   Statement and kernel comparison driver. Definition holes stay empty.
   When a group's configuration sets `enable_nanoda`, the final phase also runs the independent
   nanoda kernel on the solution export, with the options upstream Comparator gives it. -/
import Lean
import Comparator
import Export.Parse
structure CPCompareConfig where
  theorem_names : Array String
  definition_names : Array String
  permitted_axioms : Array String
  deriving Lean.FromJson

def cpPrimitives : Array Lean.Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
  ``Nat.shiftRight, ``String.ofList]

def readExport (p : System.FilePath) : IO Export.ExportedEnv := do
  IO.FS.withFile p .read fun h => Export.parseStream (IO.FS.Stream.ofHandle h)

/-- `enable_nanoda` from a group's configuration; absent means false. -/
def nanodaEnabled (json : Lean.Json) : Bool :=
  match json.getObjValAs? Bool "enable_nanoda" with
  | .ok b => b
  | .error _ => false

/-- The nanoda kernel on the solution export. The binary is `NANODA_BIN`, else `nanoda_bin` on the
path. A rejection, or a binary that cannot be run, fails the check. -/
def runNanoda (solutionPath : String) (legal : Array Lean.Name) : IO Unit := do
  IO.println "Running nanoda kernel on solution"
  let nanoda := (← IO.getEnv "NANODA_BIN").getD "nanoda_bin"
  let configPath := solutionPath ++ ".nanoda.json"
  IO.FS.writeFile configPath <| Lean.Json.compress <| Lean.Json.mkObj [
    ("export_file_path", .str solutionPath),
    ("use_stdin", false),
    ("permitted_axioms", .arr <| legal.map (.str ∘ Lean.Name.toString)),
    ("unpermitted_axiom_hard_error", true),
    ("nat_extension", true),
    ("string_extension", true)]
  let out ← IO.Process.output { cmd := nanoda, args := #[configPath] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"nanoda kernel rejects the solution (exit {out.exitCode}): {out.stdout}{out.stderr}"
  IO.println "Nanoda kernel accepts the solution"

def main (args : List String) : IO Unit := do
  let [challengePath, solutionPath, configPath, phase] := args
    | throw (IO.userError "Expected challenge export, solution export, config, phase")
  let json ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile configPath)
  let cfg : CPCompareConfig ← IO.ofExcept <| Lean.fromJson? json
  let names := cfg.theorem_names.map String.toName
  let definitions := cfg.definition_names.map String.toName
  let legal := cfg.permitted_axioms.map String.toName
  let challenge ← readExport challengePath
  let solution ← readExport solutionPath
  IO.ofExcept <| Comparator.compareAt challenge solution (names ++ legal) #[] (cpPrimitives ++ definitions)
  if phase == "scaffold" then
    IO.println "SCAFFOLD_STATEMENTS_IDENTICAL; NOT_PROOF_ACCEPTANCE"
    return
  unless phase == "final" do throw (IO.userError "Unknown phase")
  IO.ofExcept <| Comparator.checkAxioms solution names #[] legal
  IO.ofExcept <| (Comparator.Axioms.loop.run
    { solution, legalAxioms := Std.HashSet.ofArray legal }).run'
    { worklist := definitions, checked := {} }
  let env ← Lean.mkEmptyEnvironment
  let constants := solution.constMap.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  discard <| env.replay constants
  IO.println "Lean default kernel accepts the solution"
  if nanodaEnabled json then runNanoda solutionPath legal
  IO.println "Your solution is okay!"
