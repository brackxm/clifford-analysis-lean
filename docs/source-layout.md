# Source layout

[`ClassicalAnalysis.lean`](../ClassicalAnalysis.lean) is the entry point for the Clifford-free
library, which depends on mathlib. [`CliffordAnalysis.lean`](../CliffordAnalysis.lean) is the
entry point for the Clifford analysis library, which builds on it. In this project, use
`import CliffordAnalysis` or `import ClassicalAnalysis` to load the corresponding library.

The [main results catalogue](results/index.md) lists the modules by mathematical topic and
gives a brief description of each. [Worked examples](../CliffordAnalysis/Examples/) exercise
the public API and serve as regression cases.

[Comparator](../Comparator/) contains the standalone statements and the proof wrappers
checked against them. [Literature](../CliffordAnalysis/Literature/) records numbered results
in the terms of their sources. [Open](../Open/) states the numbered results not yet proved, with
`sorry`, outside the default build target. [scripts](../scripts/) holds the checks described in
the [verification guide](verification.md#checks-you-can-run).

## Design principles

The formalization follows a few architectural rules.

**Separate algebra from realization.** The abstract factorization theorem depends only on Clifford-frame relations and commuting coordinate operators. Concrete derivatives are supplied later.

**Prefer finite algebraic models first.** Polynomial Clifford analysis provides finite sums, exact degree control, and a clean setting for decomposition theorems before introducing smooth-function analysis.

**Avoid arbitrary analytic structure.** Smooth Clifford-valued functions are defined through the canonical finite real Clifford basis, rather than by installing a mathematically unmotivated norm on the Clifford algebra merely to satisfy `ContDiff` typeclass requirements. The justification that this is canonical — all norms on a finite-dimensional real space are equivalent, so the notion is basis-independent — is itself formalized, in `CliffordAnalysis/Smooth/BasisIndependence.lean`: `cliffordSmooth_iff_contDiff_basis` for an arbitrary finite basis and `cliffordSmooth_iff_contDiff` for an arbitrary compatible norm. The design claim is therefore a theorem, not a remark.

**Prove fixed-degree statements first.** Fischer decomposition and the constructive CK basis are formalized on finite homogeneous pieces rather than beginning with an infinite graded direct sum.

**Choose coefficients for the theorem.** The core polynomial and smooth constructions use the
real Euclidean Clifford algebra as the coefficient space. The library also develops
[complex Clifford and spinor-valued Fischer decompositions](../CliffordAnalysis/Polynomial/SpinorFischer.lean)
and [forms with coefficients in a left Clifford module](../CliffordAnalysis/Euclidean/SpinorForms/SpinorForms.lean).

**Keep convention-sensitive identities visible.** Quadratic-form sign, left/right action, dimension assumptions, degree conventions, and commutator order are documented at the theorem/module level.
