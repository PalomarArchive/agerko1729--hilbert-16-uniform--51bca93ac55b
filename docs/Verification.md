# Checking the degree-uniform bound

The [comparison configuration](../comparator.json) names the theorem `Hilbert16.ODE.degree_uniform` and permits the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. There are no definition holes. The [challenge](../Challenge.lean) defines the three predicates `Orbit`, `LimitCycle` and `Uniform` using only Mathlib. It contains a placeholder for the theorem. The [solution](../Solution.lean) is built in a separate environment without that placeholder.

## Build and audit

Use Lean 4.35.0 and the revisions pinned by [Lake](../lake-manifest.json). From the root of the repository, run

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The [audit](../scripts/Audit.lean) repeats the assertion independently. It checks that the bound is chosen before the polynomials and that the orbit, isolation and counting conventions agree by definitional equality. It requires a theorem with no extra parameters. It then loads the private proof bodies, checks coverage of the project and bundled Dulac modules, and follows constant references from every declaration. An unexpected axiom, including `sorryAx`, fails the audit.

## Compare and replay

On a system with Bubblewrap and the required user namespaces, run

```sh
lake comparator --config comparator.json
```

This compares the types and the definitions on which they depend, checks for forbidden axioms and checks the solution with Lean. The config also enables NanoDa. The [Palomar preflight workflow](../.github/workflows/palomar-preflight.yml) runs the registry's checks on a specific commit. Its [public runs](https://github.com/agerko1729/hilbert-16-uniform/actions/workflows/palomar-preflight.yml) report which checkers ran and their results.

To replay the target and its dependencies without loading project build products into the checkers, first export the proof in a trusted build environment.

```sh
lake env leanexport Solution -- Hilbert16.ODE.degree_uniform > solution.ndjson
leanchecker --from-export solution.ndjson
lean4lean --import solution.ndjson
con-ron --verified --jobs=2 solution.ndjson
```

The export is over a gigabyte. Keep the diagnostics from the exporter separate from the proof file. When replaying it elsewhere, use the same Lean toolchain. A replay checks the exported proof. Comparison against the challenge is a separate check of precisely which statement it proves.

## Release check

The build and audit passed. The audit covered 55,949 declarations, including 30,456 theorems, in 3,240 modules. The two other Lean files in the repository are the challenge and the audit script. For each of `Hilbert16.ODE.degree_uniform`, `Hilbert16.ODE.uniform`, `Hilbert16.theoremA` and `Hilbert16.H_finite`, Lean reported exactly the three permitted axioms.

The Windows export of `Hilbert16.ODE.degree_uniform` with Lean 4.35.0 was 1,273,997,156 bytes. Its SHA-256 was `5fda3ce664ed3a649d1e6d7cfd1840aad490e3b43d158b8e66b477b50525d955`. A different export can be checked by the same commands.

## Scope

The [proof map](ProofMap.md) describes the changes made to the argument in the private manuscript. The formal statement, proof and dependencies are available independently of that manuscript. The checks do not establish a numerical bound for general degree or verify every step of the manuscript.
