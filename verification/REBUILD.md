Result: PASS

# Rebuild from source, 18 December 2026

All 225 modules of the project were compiled from source into an empty build directory, and the final theorems were then checked against their statements. The run was made by Claude (Anthropic) in a session separate from the one that wrote the proofs.

## Environment

| | |
|---|---|
| Lean | version 4.35.0, x86_64-w64-windows-gnu, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release |
| Mathlib | tag `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, prebuilt |
| Time | 21:39 to 22:23 local time, 43.6 minutes |

Each module was compiled with `lean -j 2 -o <olean> <source>`, two modules at a time, in dependency order. `LEAN_PATH` held the empty build directory and the prebuilt Mathlib with its dependencies. Lake was not used.

## Result

| Check | Outcome |
|---|---|
| Modules compiled | 225 of 225 with exit status 0 (7 statement modules, 218 proof modules) |
| Errors | 0 |
| Warnings | 9, all from linters (unused tactic or `simp` argument), in `ConstructionTransport`, `MatrixEuclideanOperators` and `MatrixNormalizedCorrection` |
| Sources during the run | hashed before and after, unchanged |
| [`Verify.lean`](../Verify.lean) | exit status 0 |

The hashes of the compiled sources are in [`sources.sha256`](sources.sha256). From the repository root, `sha256sum -c verification/sources.sha256` confirms that a copy of the project has the same sources. The per-module record is in [`build.log`](build.log).

Output of `Verify.lean`:

```text
'ScalarPlusNuclear.Proofs.theorem11Real' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.theorem11Complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.theorem12Real' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.theorem12Complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.lemma21' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.numberedStatements' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScalarPlusNuclear.Proofs.currentManuscriptStatements' depends on axioms: [propext, Classical.choice, Quot.sound]
Project modules in the environment: 224
Checked 3937 declarations, including 2970 theorems
Axioms declared inside the project: []
Declarations using other axioms: 0
```

The file also contains one `example : <statement> := <theorem>` for each of `Theorem11 ℝ`, `Theorem11 ℂ`, `Theorem12 ℝ`, `Theorem12 ℂ`, `Lemma21`, `NumberedStatements`, `Current.SectionFiveResults`, `Current.NumberedStatements`, `Current.FurtherAssertions ℝ`, `Current.FurtherAssertions ℂ` and `Current.ManuscriptStatements`. Each was accepted, so each theorem has exactly the type of its statement.

The count of 224 modules is the number of modules that contain declarations. The remaining module, `ScalarPlusNuclear/Proofs/All.lean`, consists of imports.

A search of the sources found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by` or `extern`. The only options set are three uses of `maxHeartbeats`.

## Not covered

- The standard Lake route (`lake exe cache get`, then `lake build ScalarPlusNuclear.Proofs.CurrentManuscript ScalarPlusNuclear.Proofs.All`) was not run. The compiler and the Mathlib revision are the ones Lake would use.
- Compilation shows that the Lean statements are proved. It does not show that they say what the paper says. That rests on reading the statement modules (`Basic`, `Main`, `Construction`, `Families`, `Consequences`, `Current`) against the paper.
- No independent kernel checker was run. The result relies on the Lean kernel and on Mathlib.
