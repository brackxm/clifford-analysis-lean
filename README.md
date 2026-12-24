# Clifford Analysis in Lean

A Lean 4 and mathlib formalization of Euclidean, Hermitean and quaternionic Clifford analysis.
Starting with the factorization `D² = −Δ` for the Dirac operator on `Cl_{0,n}`-valued functions,
the library develops polynomial and smooth function theory, analysis on spheres and domains,
integral transforms, and distributions, and states the numbered results of 174 sources in their own
terms.

[`CliffordAnalysis`](CliffordAnalysis.lean) builds on [`ClassicalAnalysis`](ClassicalAnalysis.lean),
which develops Clifford-free results in harmonic analysis, potential theory, and distribution theory.

## Build

Install Git and [Lean’s Elan toolchain manager](https://lean-lang.org/install/manual/). Elan
selects the Lean version in [`lean-toolchain`](lean-toolchain), and Lake uses the mathlib revision
in [`lake-manifest.json`](lake-manifest.json).

From the source root, you can run `lake exe cache get` to download available precompiled mathlib
artifacts before building.

```bash
lake build
```

## Main results

- The [polynomial theory](docs/results/polynomials-and-fischer.md) includes Fischer and Almansi
  decompositions, monogenic projections, dimension formulas, and the Spin action.
- [Cauchy–Kovalevskaya extension](docs/results/ck-and-fueter.md) recovers monogenic polynomials from
  boundary data and gives the symmetrized Fueter polynomials. The [smooth and local theory](docs/results/smooth-and-local.md)
  develops the Cauchy kernel, inversion, and local monogenicity.
- [Analysis on the sphere and the ball](docs/results/spherical-analysis.md) includes spherical harmonics
  and monogenics, the Funk–Hecke formula, Poisson integrals, and Hardy and Bergman spaces. In every
  ambient dimension at least four, a smooth bounded domain with strictly convex closure has a
  [non-scalar Szegő diagonal](docs/results/sphere-integrals-and-operators.md#the-szegő-diagonal-on-smooth-domains).
- The [axial and distributional theory](docs/results/axial-and-distributions.md) includes the
  Fueter–Sce–Qian map, fundamental solutions of the Dirac operator, and radial distributions and
  signumdistributions in spherical coordinates.
- The [Clifford–Fourier transform](CliffordAnalysis/Transform/CliffordFourierPairCalculus.lean) has
  inversion formulas, and the [continuous wavelet transform](CliffordAnalysis/Transform/CliffordWaveletRotationParseval.lean)
  has Parseval and reconstruction formulas for admissible wavelets. The wavelet theory includes
  Clifford–Hermite, Bessel, Laguerre, Gegenbauer, and Jacobi families.
- [Hermitean Clifford analysis](CliffordAnalysis/Hermitian/) on `ℝ^{2n}` covers the Witt basis,
  the Hermitean Dirac operators and `h`-monogenic functions, Fischer decompositions and the Howe
  dual pair, Cauchy, Martinelli–Bochner and Koppelman integral formulae, Hilbert transforms, the
  Cauchy–Kovalevskaya extension, generalized Taylor series, Hermitean Clifford–Hermite
  polynomials and wavelets, and the Dirichlet type problems of the matrix Dirac operator on the
  unit ball for Sobolev data.
- [Quaternionic Hermitean Clifford analysis](CliffordAnalysis/Quaternionic/) on `ℝ^{4n}` covers the
  quaternionic structure and the splitting of the equations, the Cauchy integral formulae, the
  matrix Cauchy and Hilbert transforms and boundary value problems, and, in
  [`DiracWeyl`](ClassicalAnalysis/DiracWeyl/QuaternionicOsp.lean), `osp(4|2)`-monogenicity and the
  Fischer decompositions in symplectic harmonic analysis and for the symplectic group.
- On [piecewise-smooth](CliffordAnalysis/Harmonic/CauchyPiecewiseSmooth.lean) and
  [Lipschitz domains](CliffordAnalysis/Harmonic/CauchyLipschitz.lean) the library proves the
  divergence theorem, Cauchy's integral formula, Green's formulae and the Hermitean formulae, with
  the area formula on a face and the boundary measure of a Lipschitz graph. On the half-space, the
  [Hardy spaces `Hᵖ`](CliffordAnalysis/Hardy/HardyHpHalfSpace.lean), `1 < p < ∞`, have the Poisson
  representation, `‖P[f]‖_{Hᵖ} = ‖f‖_p` and non-tangential limits.
- Around Fueter's theorem: the Fueter–Sce mapping and Clifford–Appell polynomials,
  [biaxial](CliffordAnalysis/Polyaxial/BiaxialFueter.lean) and
  [two-sided axial](CliffordAnalysis/GeneralizedPower/TwoSidedAxial.lean) monogenic functions,
  [zonal harmonics](CliffordAnalysis/GeneralizedPower/ZonalFueter.lean),
  [inframonogenic functions](CliffordAnalysis/FunctionTheory/CK/CKInframonogenic.lean), and the
  [generalized Moisil–Théodoresco and Hodge–de Rham systems](CliffordAnalysis/Spherical/MoisilTheodorescoHodgeDeRham.lean).
- In [several complex variables](ClassicalAnalysis/SeveralComplex/), the `∂̄`-problem for smooth
  `(0, q)`-forms is solved on polydiscs and on `ℂⁿ`, with Hartogs' extension theorem.
- Every open set of `ℝ^{n+1}` is a [domain of monogenicity](CliffordAnalysis/Literature/DelangheEtAl1985DomainsMonogenicity.lean).
- The library also covers [quaternionic function theory](CliffordAnalysis/Literature/Brackx1976KMonogenic.lean),
  [biregular functions](CliffordAnalysis/FunctionTheory/CK/CKBiregular.lean),
  [discrete Clifford analysis](CliffordAnalysis/Discrete/), and
  [Fischer decompositions for spinors](CliffordAnalysis/Polynomial/SpinorFischer.lean).

The [results catalogue](docs/results/index.md) links to theorem statements and module inventories.

## Verification

CI checks that `ClassicalAnalysis` and `CliffordAnalysis` build without warnings or `sorry` and
that their theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The [literature formalizations](CliffordAnalysis/Literature/) state numbered results in the
notation and setting of their sources. The comparator checks the proofs against separately stated
challenges, where `sorry` serves as a placeholder.

For 0.6.0, batched runs accepted all 12,308 configured theorems, with kernel replay: the 109
headline theorems and the 12,199 statements of the literature formalizations.

See the [verification guide](docs/verification.md) for comparator setup, the scope of the source
review, and AI-assisted development.

## Documentation

- [Mathematical conventions and polynomial model](docs/conventions.md)
- [Source layout and design principles](docs/source-layout.md)
- [Bibliography](docs/bibliography.md), and the [source reading notes and statement-level references](docs/references.md)
- [Errors found in the sources](docs/errata.md)

The [reader guide](docs/index.md) and the pages linked here are included in the Zenodo source archive.

## Citing

Cite the library by its Zenodo concept DOI, [10.5281/zenodo.22814355](https://doi.org/10.5281/zenodo.22814355).
Use a version DOI from that record when citing a specific release. [`CITATION.cff`](CITATION.cff)
contains the concept DOI and the archive's version number.

## License

Released under the Apache 2.0 license. See [LICENSE](LICENSE).
