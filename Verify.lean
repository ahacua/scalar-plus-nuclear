import ScalarPlusNuclear.Proofs.All
import ScalarPlusNuclear.Proofs.CurrentManuscript
import Lean

/-!
# Verification of the final theorems

Build the proofs, then run this file from the repository root:

    lake build ScalarPlusNuclear.Proofs.CurrentManuscript ScalarPlusNuclear.Proofs.All
    lake env lean Verify.lean

The file checks three things.

1. Each final theorem has exactly the type of its statement.
2. Each final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
3. No module of the project declares an axiom, and no declaration of the project
   depends on any other axiom.

It succeeds when Lean exits with status 0. This file is not part of the library.
-/

open Lean Elab Command
open ScalarPlusNuclear ScalarPlusNuclear.Proofs

-- 1. Exact types of the final theorems.
example : ScalarPlusNuclear.Theorem11 ℝ := theorem11Real
example : ScalarPlusNuclear.Theorem11 ℂ := theorem11Complex
example : ScalarPlusNuclear.Theorem12 ℝ := theorem12Real
example : ScalarPlusNuclear.Theorem12 ℂ := theorem12Complex
example : ScalarPlusNuclear.Lemma21 := lemma21
example : ScalarPlusNuclear.NumberedStatements := numberedStatements
example : ScalarPlusNuclear.Current.SectionFiveResults := currentSectionFiveResults
example : ScalarPlusNuclear.Current.NumberedStatements := currentNumberedStatements
example : ScalarPlusNuclear.Current.FurtherAssertions ℝ := currentFurtherAssertionsReal
example : ScalarPlusNuclear.Current.FurtherAssertions ℂ := currentFurtherAssertionsComplex
example : ScalarPlusNuclear.Current.ManuscriptStatements := currentManuscriptStatements

-- 2. Axioms of the final theorems.
#print axioms theorem11Real
#print axioms theorem11Complex
#print axioms theorem12Real
#print axioms theorem12Complex
#print axioms lemma21
#print axioms numberedStatements
#print axioms currentManuscriptStatements

-- 3. Every declaration of every module of the project.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let selected := env.constants.fold (init := #[]) fun acc name info =>
    match env.getModuleIdxFor? name with
    | some i =>
      let moduleName := modules[i.toNat]!
      if `ScalarPlusNuclear |>.isPrefixOf moduleName then
        acc.push (name, moduleName, info.isTheorem, info.isAxiom)
      else acc
    | none => acc
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremCount := 0
  let mut declaredAxioms := #[]
  let mut violations := #[]
  let mut moduleSet : NameSet := {}
  for (name, moduleName, isTheorem, isAxiom) in selected do
    moduleSet := moduleSet.insert moduleName
    if isAxiom then declaredAxioms := declaredAxioms.push name
    let axioms ← Lean.collectAxioms name
    let forbidden := axioms.filter (fun a => !allowed.contains a)
    if isTheorem then theoremCount := theoremCount + 1
    if !forbidden.isEmpty then violations := violations.push (name, forbidden)
  IO.println s!"Project modules in the environment: {moduleSet.size}"
  IO.println s!"Checked {selected.size} declarations, including {theoremCount} theorems"
  IO.println s!"Axioms declared inside the project: {declaredAxioms.toList}"
  IO.println s!"Declarations using other axioms: {violations.size}"
  unless violations.isEmpty && declaredAxioms.isEmpty do
    throwError "Unexpected axioms: {violations.toList.take 20} {declaredAxioms.toList}"
