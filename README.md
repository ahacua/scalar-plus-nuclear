# Banach spaces with the scalar-plus-nuclear property

This repository contains the Lean 4 formalisation of *Banach spaces with the scalar-plus-nuclear property* by Antonio Acuaviva.

**Theorem 1.1.** Over each of the real and complex fields there is a separable infinite-dimensional Banach space $X$ with the Schur property such that every bounded linear operator on $X$ has the form

$$
T = \lambda I_X + N,
$$

where $N$ is nuclear. Both $X$ and $X^*$ have cotype two.

**Theorem 1.2.** There is a family of continuum many such spaces for which every bounded linear operator between distinct members is nuclear.

## Main theorems

[MainTheorems.lean](ScalarPlusNuclear/Proofs/MainTheorems.lean) contains the following proofs.

| Result | Declaration |
|---|---|
| Theorem 1.1 over ℝ | `ScalarPlusNuclear.Proofs.theorem11Real` |
| Theorem 1.1 over ℂ | `ScalarPlusNuclear.Proofs.theorem11Complex` |
| Theorem 1.2 over ℝ | `ScalarPlusNuclear.Proofs.theorem12Real` |
| Theorem 1.2 over ℂ | `ScalarPlusNuclear.Proofs.theorem12Complex` |
| The original 17 numbered results | `ScalarPlusNuclear.Proofs.numberedStatements` |

[CurrentManuscript.lean](ScalarPlusNuclear/Proofs/CurrentManuscript.lean) brings together the proofs of **all 21 numbered results** and the additional assertions in Section 5. To inspect the full theorem in Lean, use

```lean
import ScalarPlusNuclear.Proofs.CurrentManuscript

#check (ScalarPlusNuclear.Proofs.currentManuscriptStatements :
  ScalarPlusNuclear.Current.ManuscriptStatements)
#print axioms ScalarPlusNuclear.Proofs.currentManuscriptStatements
```

The [current index](ScalarPlusNuclear/Current.lean) gives the statements in the order of the paper. The comment in [ScalarPlusNuclear.lean](ScalarPlusNuclear.lean) about the absence of proofs refers to the original statement modules. The proofs are in [ScalarPlusNuclear/Proofs/](ScalarPlusNuclear/Proofs/).

## Verification

The project uses Lean and Mathlib 4.35.0. With Elan installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build ScalarPlusNuclear.Proofs.CurrentManuscript ScalarPlusNuclear.Proofs.All
lake env lean Verify.lean
```

Plain `lake build` compiles only the original statement index and its five dependencies in this project. The two explicit targets above cover all 225 project modules. [Verify.lean](Verify.lean) checks the types of the final theorems and reports their axioms. The expected list is `[propext, Classical.choice, Quot.sound]`.

The [rebuild report](verification/REBUILD.md) describes the independent build from source. To compare your local copies of the 225 modules with the [recorded hashes](verification/sources.sha256), run `sha256sum -c verification/sources.sha256` from the repository root.

## Provenance

Proof found by Astra 6.3, formalisation by AI.

The Lean code is available under the [Apache License 2.0](LICENSE).

## Guide to the source

[Basic.lean](ScalarPlusNuclear/Basic.lean) defines nuclear operators, the absolutely $2$-summing norm bounds, the Schur property and cotype two. [Main.lean](ScalarPlusNuclear/Main.lean) states Theorems 1.1 and 1.2.

[Construction.lean](ScalarPlusNuclear/Construction.lean) retains the numbering of an earlier draft. The names below are the original declarations in the namespace `ScalarPlusNuclear`. The current index also provides aliases with the numbering used in the paper.

| Paper | Original declaration | Proof |
|---|---|---|
| Lemma 2.1 | `Lemma21` | [MainTheorems](ScalarPlusNuclear/Proofs/MainTheorems.lean) |
| Lemma 3.1 | `Lemma31` | [Schur](ScalarPlusNuclear/Proofs/Schur.lean) |
| Lemma 3.2 | `Lemma41` | [LiftingSchedule](ScalarPlusNuclear/Proofs/LiftingSchedule.lean) |
| Lemma 3.3 and Corollary 3.4 | `Lemma51`, `Corollary52` | [TraceEstimate](ScalarPlusNuclear/Proofs/TraceEstimate.lean) |
| Lemma 3.5 and Proposition 3.6 | `Lemma61`, `Proposition62` | [TraceEstimate](ScalarPlusNuclear/Proofs/TraceEstimate.lean) |
| Lemma 3.7 | `Lemma71` | [Cotype](ScalarPlusNuclear/Proofs/Cotype.lean) |
| Lemma 3.8 | `Lemma72` | [TraceEstimate](ScalarPlusNuclear/Proofs/TraceEstimate.lean) |
| Proposition 3.9 | `Proposition73` | [PisierFinite](ScalarPlusNuclear/Proofs/PisierFinite.lean) |

[Families.lean](ScalarPlusNuclear/Families.lean) describes the binary tree construction in Section 4, the estimates for operators between distinct branches and the passage to complex scalars.

### Section 5

The statements below are in the namespace `ScalarPlusNuclear.Current`. Some of the proofs use results from the [original Section 9](ScalarPlusNuclear/Consequences.lean).

| Paper | Statement | Proof |
|---|---|---|
| Proposition 5.1 | `Proposition51` | [Closed ideals and approximation](ScalarPlusNuclear/Proofs/CurrentIdeals.lean) |
| Lemma 5.2 | `Lemma52` | [Summability of eigenvalues](ScalarPlusNuclear/Proofs/SpectralSummability.lean) |
| Theorem 5.3 | `Theorem53` | [Algebraic powers and sharp exponents](ScalarPlusNuclear/Proofs/CurrentSharpPowers.lean) |
| Proposition 5.4 | `Proposition54` | [Number of algebraic ideals](ScalarPlusNuclear/Proofs/CurrentIdealCardinality.lean) |
| Corollary 5.5 | `Corollary55` | [Ideals between successive powers](ScalarPlusNuclear/Proofs/CurrentIdeals.lean) |
| Corollary 5.6 | `Corollary56` | [Point derivations](ScalarPlusNuclear/Proofs/CurrentRepresentations.lean) |
| Corollary 5.7 | `Corollary57` | [Finite-dimensional representations](ScalarPlusNuclear/Proofs/CurrentRepresentations.lean) |
| Proposition 5.8 | `Proposition58` | [Finite-rank sums of commutators](ScalarPlusNuclear/Proofs/CurrentCommutatorSpan.lean) |
| Corollary 5.9 | `Corollary59` | [The commutator span](ScalarPlusNuclear/Proofs/CurrentCommutators.lean) |

`FurtherAssertions` collects the results on finite-dimensional decompositions, Schauder bases, projection estimates, algebraic squares, failure of $H$-unitality, point derivations and the span of commutators.

## Conventions

* All underlying spaces are in Lean's `Type 0`. The main statements are instantiated over both ℝ and ℂ. A branch is a function from ℕ to `Bool`.
* The nuclear series converges in operator norm. `NuclearBound` allows arbitrarily small positive errors in the infimum. The extended norms take values in the nonnegative extended reals.
* Cotype two is stated with the first moment of the Rademacher norm. Signs range over all Boolean vectors. The Gaussian integral in Lemma 2.1 uses Mathlib's standard Gaussian.
* The construction is described by subspaces of the completed space. The quotient norm, the two kinds of list entries and the order of their repetitions are explicit. Stages start at one. Entries in each list and indices of the common sequence start at zero.
* Section 5 assumes a separable infinite-dimensional space with the scalar-plus-nuclear property, except for Lemma 5.2 and Proposition 5.4. Proposition 5.4 needs only an infinite-dimensional separable Banach space. Algebraic powers use finite linear spans of ordered products. For real operators the spectral statements use extension of scalars to ℂ.
