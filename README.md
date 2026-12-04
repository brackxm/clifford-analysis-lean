# Clifford Analysis in Lean

A Lean and mathlib formalization of Euclidean Clifford analysis. It develops the Dirac
factorization, Fischer decompositions, Cauchy–Kovalevskaya extension and Fueter polynomials,
and the smooth theory on Euclidean space, the sphere, and the ball. It also covers axial
functions, special polynomials, integral transforms, and Clifford-valued distributions.

The project has two Lean libraries. [`ClassicalAnalysis`](ClassicalAnalysis.lean) develops
the Clifford-free mathematics used by [`CliffordAnalysis`](CliffordAnalysis.lean).

## Build

Install Git and [Lean’s Elan toolchain manager](https://lean-lang.org/install/manual/). Elan
selects the Lean version in [`lean-toolchain`](lean-toolchain), and Lake uses the mathlib revision
in [`lake-manifest.json`](lake-manifest.json).

From the source root, you can run `lake exe cache get` to download available precompiled mathlib
artifacts before building.

```bash
lake build
```

CI checks that the library builds without warnings or `sorry` and uses only the standard
Lean axioms `propext`, `Classical.choice` and `Quot.sound`. On Linux with `bubblewrap` and
unprivileged user namespaces enabled, `lake comparator` checks the separately stated headline
and literature results. See the [verification guide](docs/verification.md) for setup and scope.

## Main results

- [Polynomials and Fischer decompositions](docs/results/polynomials-and-fischer.md)
- [Cauchy–Kovalevskaya extension and Fueter polynomials](docs/results/ck-and-fueter.md)
- [Smooth functions and the local theory](docs/results/smooth-and-local.md)
- [Analysis on the sphere and the ball](docs/results/sphere-and-ball.md)
- [Axial functions and distributions](docs/results/axial-and-distributions.md)

The [results overview](docs/results/README.md) links to theorem statements and module inventories.

## Documentation

- [Mathematical conventions and polynomial model](docs/conventions.md)
- [Source layout and design principles](docs/source-layout.md)
- [Verification, citation caveats, and AI-assisted development](docs/verification.md)
- [Mathematical references](docs/literature.md) and [statement-level source references](docs/references.md)
- [Errors found in the sources](docs/errata.md)

The [reader guide](docs/index.md) and the pages linked here are included in the Zenodo source archive.

## Citing

Cite the library by its Zenodo concept DOI, [10.5281/zenodo.22814355](https://doi.org/10.5281/zenodo.22814355).
Use a version DOI from that record when citing a specific release. [`CITATION.cff`](CITATION.cff)
contains the concept DOI and the archive's version number.

## License

Released under the Apache 2.0 license. See [LICENSE](LICENSE).
