# A degree-uniform bound on planar limit cycles

This Lean project proves that **for each positive integer $d$, one finite bound works for every planar polynomial vector field of degree at most $d$**. In the equations

$$
\dot x = P(x,y), \qquad \dot y = Q(x,y),
$$

both polynomials may have arbitrary real coefficients. The bound on the number of limit cycles depends only on the upper bound $d$ on their total degrees.

A periodic orbit is the image in the plane of a nonconstant solution with a positive period. It is a limit cycle if some open neighbourhood of the image contains no other whole periodic orbit. Each image counts once.

This is the finiteness question in the second part of Hilbert’s sixteenth problem. The proof gives no numerical estimate in general degree and does not classify the relative positions of the cycles.

## Read the statement and proof

- [Challenge.lean](Challenge.lean) specifies the Palomar target `Hilbert16.ODE.degree_uniform : Hilbert16.ODE.Uniform` using only Mathlib. It spells out the derivative, period, nonconstancy and isolation conditions.
- [Solution.lean](Solution.lean) supplies the proof under the same name. [Hilbert16/Main.lean](Hilbert16/Main.lean) assembles the argument and proves `Hilbert16.H_finite`, the finiteness of the Hilbert number for every natural number, including zero.
- The [proof map](docs/ProofMap.md) traces the dependencies from planar dynamics and analytic elimination to the uniform bound. It also explains the main adaptations of the manuscript.

The `sorry` in `Challenge.lean` marks the statement to be checked by Palomar. The [comparison configuration](comparator.json) names the two modules and the target. `Solution.lean` does not import `Challenge.lean`.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the package revisions. All required Dulac modules are included.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The first command downloads compiled Mathlib dependencies. The [audit](scripts/Audit.lean) checks the proof’s transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. See [Verification](docs/Verification.md) for the scope and results of the checks.

To inspect the proved declaration in Lean, import only the solution.

```lean
import Solution

#print Hilbert16.ODE.Uniform
#check Hilbert16.ODE.degree_uniform
#print axioms Hilbert16.ODE.degree_uniform
```

## Sources and licence

OpenAI Codex formalized and adapted the proof from an anonymous private manuscript. The manuscript is not distributed here.

The repository includes 31 modules from the [Dulac formalization](Dulac) for the orbit definitions and results on planar dynamics. The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and the Jordan curve theorem from [JordanPick](https://github.com/rkirov/jordan_pick). It is independent of the fixed-field finiteness theorem and the quadratic bound.

Alex Gerko maintains this project. The project code is released under [0BSD](LICENSE).
