/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Algebra.InternalDirectSum
import CliffordAnalysis.Operators.Monogenic
import CliffordAnalysis.Euclidean.DiracSquare
import CliffordAnalysis.Euclidean.MonomialProduct
import CliffordAnalysis.Polynomial.Monogenic
import CliffordAnalysis.Polynomial.MonomialBasis
import CliffordAnalysis.Polynomial.HomogeneousBasis
import CliffordAnalysis.Polynomial.HomogeneousDimension
import CliffordAnalysis.Polynomial.DegreeOneBasis
import CliffordAnalysis.Polynomial.HomogeneousDirac
import CliffordAnalysis.Polynomial.DiracIterate
import CliffordAnalysis.Polynomial.DiracTermination
import CliffordAnalysis.Polynomial.PositionDirac
import CliffordAnalysis.Polynomial.HomogeneousComponent
import CliffordAnalysis.Polynomial.Fischer
import CliffordAnalysis.Polynomial.OperatorRelations
import CliffordAnalysis.Polynomial.MonogenicCriterion
import CliffordAnalysis.Polynomial.LinearSubstitution
import CliffordAnalysis.Polynomial.SpinAction
import CliffordAnalysis.Polynomial.Projection
import CliffordAnalysis.Polynomial.ProjectionFormula
import CliffordAnalysis.Polynomial.ProjectionStructure
import CliffordAnalysis.Polynomial.ProjectionFischer
import CliffordAnalysis.Polynomial.MonogenicDimension
import CliffordAnalysis.Polynomial.FischerDirectSum
import CliffordAnalysis.Polynomial.HarmonicDimension
import CliffordAnalysis.Polynomial.RightModule
import CliffordAnalysis.Polynomial.RightDirac
import CliffordAnalysis.Polynomial.RightFischerDirectSum
import CliffordAnalysis.Polynomial.TwoSided
import CliffordAnalysis.Polynomial.PositionPowerDirac
import CliffordAnalysis.Polynomial.CliffordHermite
import CliffordAnalysis.Polynomial.Angular
import CliffordAnalysis.Polynomial.AngularSpectrum
import CliffordAnalysis.Polynomial.FischerInner
import CliffordAnalysis.Polynomial.FischerScalarPart
import CliffordAnalysis.Polynomial.HarmonicScalarPart
import CliffordAnalysis.Polynomial.FischerRadialOrthogonal
import CliffordAnalysis.Polynomial.FischerRadialDirectSum
import CliffordAnalysis.CK.Polynomial
import CliffordAnalysis.CK.Dirac
import CliffordAnalysis.CK.ConjugateDirac
import CliffordAnalysis.CK.ScalarMul
import CliffordAnalysis.CK.Series
import CliffordAnalysis.CK.FiniteSeries
import CliffordAnalysis.CK.Boundary
import CliffordAnalysis.CK.Extension
import CliffordAnalysis.CK.TimeCoefficient
import CliffordAnalysis.CK.CoefficientDirac
import CliffordAnalysis.CK.Uniqueness
import CliffordAnalysis.CK.Equivalence
import CliffordAnalysis.CK.LinearEquivalence
import CliffordAnalysis.CK.Basis
import CliffordAnalysis.CK.Homogeneous
import CliffordAnalysis.CK.HomogeneousExtension
import CliffordAnalysis.CK.HomogeneousEquivalence
import CliffordAnalysis.CK.HomogeneousBasis
import CliffordAnalysis.CK.HomogeneousDimension
import CliffordAnalysis.CK.Fueter
import CliffordAnalysis.CK.FueterBasis
import CliffordAnalysis.CK.FueterMonomial
import CliffordAnalysis.CK.Product
import CliffordAnalysis.CK.Algebra
import CliffordAnalysis.CK.RepeatedProduct
import CliffordAnalysis.CK.Symmetrized
import CliffordAnalysis.CK.SymmetrizedGeneral
import CliffordAnalysis.CK.RightModule
import CliffordAnalysis.CK.RightEquivalence
import CliffordAnalysis.CK.FueterExpansion
import CliffordAnalysis.CK.FueterRightBasis
import CliffordAnalysis.CK.FueterClassical
import CliffordAnalysis.CK.GeneratingFunction
import CliffordAnalysis.CK.HarmonicScalarPart
import CliffordAnalysis.CK.PositionPowerExtension
import CliffordAnalysis.CK.Gegenbauer
import CliffordAnalysis.CK.Polarization.NoncommutativePowerSum
import CliffordAnalysis.CK.Polarization.FueterPairPrelude
import CliffordAnalysis.CK.Polarization.FueterPairContexts
import CliffordAnalysis.CK.Polarization.FueterContextSwapMembership
import CliffordAnalysis.CK.Polarization.FueterContextMultiplicity
import CliffordAnalysis.CK.Polarization.FueterContextRelabel
import CliffordAnalysis.CK.Polarization.FueterPermutationReindex
import CliffordAnalysis.CK.Polarization.InclusionExclusion
import CliffordAnalysis.CK.Polarization.DiracExpansion
import CliffordAnalysis.CK.Polarization.Monogenicity
import CliffordAnalysis.Smooth.Basic
import CliffordAnalysis.Smooth.Derivative
import CliffordAnalysis.Smooth.PolynomialRealization
import CliffordAnalysis.Smooth.Dirac
import CliffordAnalysis.Smooth.FDeriv
import CliffordAnalysis.Smooth.Laplacian
import CliffordAnalysis.Smooth.BasisIndependence
import CliffordAnalysis.Smooth.Local
import CliffordAnalysis.Smooth.RightDirac
import CliffordAnalysis.Smooth.TwoSided
import CliffordAnalysis.Smooth.Position
import CliffordAnalysis.Smooth.CauchyKernel
import CliffordAnalysis.Smooth.LinearSubstitution
import CliffordAnalysis.Smooth.Inversion
import CliffordAnalysis.Smooth.SphereReflection
import CliffordAnalysis.Smooth.Rodrigues
import CliffordAnalysis.Smooth.Euler
import CliffordAnalysis.Smooth.ScaleInvariantHarmonic
import CliffordAnalysis.Distribution.Basic
import CliffordAnalysis.Distribution.Dirac
import CliffordAnalysis.Spherical.Restriction
import CliffordAnalysis.Spherical.Harmonics
import CliffordAnalysis.Spherical.HomogeneousMonogenic
import CliffordAnalysis.Spherical.OuterMonogenic
import CliffordAnalysis.Scalar.FischerDirectSum
import CliffordAnalysis.Scalar.FischerInner
import CliffordAnalysis.Scalar.FischerOrthogonal
import CliffordAnalysis.Scalar.FischerOperator
import CliffordAnalysis.Scalar.Fischer
import CliffordAnalysis.Scalar.Harmonic
import CliffordAnalysis.Examples.Dimension
import CliffordAnalysis.Examples.Fueter
import CliffordAnalysis.Examples.ScalarFischer
import CliffordAnalysis.Examples.DiracSquare
import CliffordAnalysis.Examples.AmbientProduct
import CliffordAnalysis.Examples.CliffordFischer
import CliffordAnalysis.Examples.NonVanishing
import CliffordAnalysis.Examples.RightDirac
import CliffordAnalysis.Examples.TwoSided
import CliffordAnalysis.Examples.CliffordHermite
import CliffordAnalysis.Examples.MonomialProduct
import CliffordAnalysis.Examples.Angular
import CliffordAnalysis.Examples.ConjugateDirac

/-!
# Clifford Analysis

Foundational Clifford analysis in Lean.

The library proves the abstract algebraic identity `D² = -Δ`, constructs the canonical
Euclidean Clifford frame, realizes the Euclidean Dirac and Laplace operators on
Clifford-valued multivariate polynomials, develops their homogeneous graded pieces,
exposes the convention-stable polynomial operator relations among `D`, `X`, `E`, `Δ`,
and `|x|²`, proves the Fischer decomposition and monogenic projection API, and develops
the polynomial Cauchy–Kovalevskaya extension layer through coordinate splitting, CK
Dirac operators, time-coordinate powers, finite-series telescoping, boundary recovery,
polynomial Dirac termination, the finite CK extension, its distinguished-variable
coefficient representation, the coefficient recurrence for the CK Dirac equation,
polynomial CK uniqueness, the resulting boundary-data/CK-monogenic linear equivalence,
an explicit CK-monogenic basis obtained from Clifford and multivariate monomial bases,
the fixed-degree homogeneous CK linear equivalence, an explicit fixed-degree
CK-monogenic basis, its closed real-dimension formula, the degree-one Fueter variables
`xᵢ - x₀ eᵢ`, an explicit degree-one Fueter basis `e_S xᵢ - x₀ eᵢ e_S`, higher
CK/Fueter monomials with a coordinate-wise Dirac lowering recursion, the associative
transported CK/Fueter product satisfying `F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}`, and an
explicit finite repeated-product construction of arbitrary Fueter monomials from the
degree-one generators.

A polarization layer sits beside the symmetrized Fueter theory rather than beneath it.
`CK/NoncommutativePowerSum.lean` expands a power of a finite sum in a semiring over
*words* — functions `Fin d → α` evaluated in order — which is the correct indexing when
the product does not commute, and `CK/PolarizationInclusionExclusion.lean` proves the
alternating superset cancellation that collapses such an expansion onto the surjective
words.  Both are stated for an arbitrary semiring and an arbitrary finite type, with no
Clifford content; they are the reusable part of this layer.  Applied to the Fueter
variables they yield the positional polarization identity, and hence a second,
structurally independent proof that the symmetrized Fueter sum is monogenic — a fact
`CK/SymmetrizedGeneral.lean` already proves by antisymmetry.  Only that terminal
statement is restated, under a name recording its route; the identification
`V_α = CK(x^α)` and its corollaries are not duplicated.

The smooth Euclidean layer uses the canonical finite real Clifford basis instead of choosing
an arbitrary norm on the Clifford algebra. It defines basis-coordinate smoothness and
coordinate derivatives, realizes Clifford polynomials as functions, proves that realization
commutes with coordinate differentiation and with the left Euclidean Dirac operator, and
therefore sends polynomial monogenics to smooth monogenic functions.

The smooth layer is then connected to mathlib's analytic calculus: coordinate derivatives are
identified with directional Fréchet derivatives, so they preserve smoothness and commute, and
the smooth Laplacian is *defined* as mathlib's `InnerProductSpace.laplacian` of the coordinate
representation.  Against it the Dirac-square identity `D² = -Δ` is proved for every smooth
Clifford-valued function, giving that smooth monogenic functions are harmonic in mathlib's
sense and that the polynomial Laplacian of this library is mathlib's Laplacian.

The smooth model is *canonical*: `Smooth/BasisIndependence.lean` proves that smoothness does not
depend on which finite Clifford basis coordinatizes the algebra, and agrees with `ContDiff` for
any compatible norm, so nothing in the layer depends on the chosen coordinates.

`Smooth/Local.lean` localizes the theory to an open set, identifying the global notions with the
case `Ω = univ`, and proves the classical statement that a function monogenic on `Ω` is harmonic
on `Ω` against mathlib's `InnerProductSpace.HarmonicOnNhd`.

`Scalar/` specializes the harmonic Fischer decomposition to ordinary real polynomials, with
uniqueness, non-trivial harmonic submodules, and the identification of its formal Laplacian with
mathlib's, so scalar harmonic polynomials realize as harmonic functions.  `Scalar/HarmonicDimension.lean`
counts them: reading that decomposition as a linear equivalence and telescoping gives the classical
`dim H_k = C(n+k-1,k) - C(n+k-3,k-2)` for `2 ≤ k`, with the two degenerate degrees stated separately.
`Scalar/FischerDirectSum.lean` states the decomposition as one of *submodules*: the radial-harmonic
pieces `|x|^{2j} H_{d-2j}` are independent and span the degree-`d` homogeneous polynomials.
`Scalar/FischerInner.lean` supplies the form the decomposition is named after, the Fischer inner
product `<p,q> = (p(d)q)(0) = sum_a a! (coeff a p)(coeff a q)`: it is a positive definite symmetric
bilinear form in which `X_i` is adjoint to `d_i`, hence multiplication by `|x|^2` is adjoint to the
Laplacian, hence a harmonic polynomial is orthogonal to every multiple of `|x|^2`.  That is the
*orthogonality* of the scalar Fischer decomposition, completed in `Scalar/FischerOrthogonal.lean`:
iterating the adjointness against the radial Laplacian identity `Δ(|x|^{2(m+1)}H) = c·|x|^{2m}H`
makes the radial-harmonic pieces pairwise orthogonal; `Scalar/FischerOperator.lean` constructs
`p(d)` by substituting the coordinate derivations for the variables in the commutative algebra
they generate, and proves `<p,q> = (p(d)q)(0)`.  `Polynomial/FischerInner.lean` then builds
the Clifford-valued form `<a⊗p, b⊗q> = <p,q>·(conj a)b` from the Clifford conjugation: it is
sesquilinear for the right module structure, conjugate-symmetric, `X_i` is adjoint to `d_i` and
each generator is skew-adjoint, so the position operator is adjoint to `-D` and a monogenic
polynomial is orthogonal to every `x`-multiple -- the orthogonality of the monogenic Fischer
decomposition -- and, since `|x|^2 = -x^2` and `D^2 = -Δ`, multiplication by `|x|^2` is adjoint
to `Δ` and a harmonic polynomial is orthogonal to every `|x|^2`-multiple; iterating the
adjointness against `D(x^{m+1}N) = c·x^m N` makes the position-monogenic pieces pairwise
orthogonal (`Polynomial/PositionPowerDirac.lean` writes the constants down:
`D(x^{2j+1}M) = -(2k+n+2j)x^{2j}M`, `D(x^{2j+2}M) = -(2j+2)x^{2j+1}M`), so the monogenic
Fischer decomposition is an orthogonal direct sum, and
`Polynomial/FischerRadialOrthogonal.lean` does the same for the harmonic grading
`|x|^{2j} H_{d-2j}` through the radial Laplacian identity, and `Polynomial/FischerRadialDirectSum.lean`
packages that grading as `iSupIndep` + `iSup` and as `DirectSum.IsInternal`, read off the
assembly map.  Its scalar part is not extracted and not shown positive definite, and no
`InnerProductSpace` instance is installed anywhere.

`Euclidean/MonomialProduct.lean` gives the monomial basis its multiplication table
`e_S e_T = ±e_{S ∆ T}` with an explicit sign, and `Polynomial/FischerScalarPart.lean` draws the
consequence the forms were missing: the conjugation acts on monomials by a known sign,
`⟨ē_S e_T⟩₀ = δ_{ST}`, so the scalar part of `ā a` is `∑ a_S²` and the scalar part of the
Clifford Fischer form is `∑_S ⟨f_S, f_S⟩` over the Clifford coordinates of `f` — a genuine real
inner product, positive definite.  `Examples/MonomialProduct.lean` checks the sign in `Cl_{0,2}`.

`CK/RightModule.lean` carries the same right module structure to the Cauchy-Kovalevskaya layer,
where the Fueter monomials live, and proves the CK extension right Clifford-linear:
`CK(f·a) = CK(f)·a`, hence `F_{a,α} = F_{1,α}·a` -- the coefficient on the right, as the
literature writes it.  `CK/RightEquivalence.lean` upgrades the CK correspondence itself, in both
its global and degreewise forms, from a real-linear equivalence to an isomorphism of right
Clifford modules; the left action would not do, since `ckExtension` is not left Clifford-linear.
`CK/FueterExpansion.lean` then proves the classical expansion itself: a degree-`d` CK-monogenic
polynomial is *uniquely* `∑_α F_{1,α} a_α`, coefficients on the right, where `F_{1,α} = CK(x^α)`
-- which `CK/SymmetrizedGeneral.lean` identifies with the classical symmetrized product `V_α`.
`CK/FueterRightBasis.lean` packages that expansion as a `Module.Basis` over `Cl_{0,n}ᵐᵒᵖ`,
indexed by exponent vectors alone, so the two spaces are free right Clifford modules on the
monomials and on the Fueter monomials respectively.

`Polynomial/RightModule.lean` supplies the classical *right* `Cl_{0,n}`-module structure:
right multiplication by a constant commutes with `D` and `Δ` because both multiply on the left,
so the homogeneous, harmonic and monogenic spaces are right modules — which is why the
literature puts Clifford coefficients on the right.  `Polynomial/RightDirac.lean` adds the right
Dirac operator `f ↦ ∑ᵢ (∂ᵢ f) eᵢ` itself, together with the classical left/right duality: grade
reversion intertwines the two operators, so `D_r² = -Δ` and the right monogenics are the
reversions of the left ones, with the same dimensions.  `Polynomial/RightFischerDirectSum.lean`
transports the Fischer decomposition along the same duality: reversion intertwines the left and
right position operators, so `P_d = ⨁_s M^r_{d-s} x^s` with `x` multiplying on the right, as an
independent spanning family and as `DirectSum.IsInternal`.  `Polynomial/TwoSided.lean` names the
two-sided monogenics, shows reversion preserves them and that scalar-coefficient left monogenics
are two-sided; no decomposition or dimension is proved for them.  `Examples/TwoSided.lean` shows
the inclusion is proper: `x_0 + x_1 e_1 e_0` is left but not right monogenic.

`Polynomial/HarmonicDimension.lean` counts the Clifford-valued harmonic pieces by the same
telescoping, `2 ^ n * (C(n+d+1,d+2) - C(n+d-1,d))`, and uses the monogenic dimension to prove the
Clifford-valued harmonic and monogenic submodules non-trivial for `2 ≤ n`, which the scalar
non-triviality results did not cover.

`Polynomial/FischerDirectSum.lean` states the classical Fischer decomposition as one of
*submodules*: the pieces `Xˢ M_{d-s}` are independent and span the degree-`d` homogeneous
polynomials, which is the graded direct sum the one-step splitting did not give.

`Spherical/Restriction.lean` restricts Clifford polynomials to the unit sphere `S^{n-1}` of
mathlib's Euclidean inner-product model and proves that restriction is injective on each
homogeneous piece — a homogeneous polynomial vanishing on the sphere is zero, while `|x|²` and
`1` show that homogeneity cannot be dropped.  The degree-`d` *spherical monogenics* are defined
as the image of the homogeneous monogenic polynomials, and inherit the classical dimension
`2 ^ n * (n + d - 2).choose d`.  `Spherical/Harmonics.lean` does the same for the scalar theory:
the degree-`k` *spherical harmonics* are the restrictions of the homogeneous harmonic polynomials,
with the classical dimension and the familiar values `2k+1` on `S²` and `2` on `S¹`.
`Spherical/OuterMonogenic.lean` obtains the *outer* spherical monogenics — monogenic on
`ℝⁿ ∖ {0}`, homogeneous of degree `−(k + n − 1)` — as inversions of the inner ones, and for
`n ≥ 2` shows that every outer one arises so: `I*` is a linear isomorphism `M⁺(k) ≃ M⁻(k)`, and
`dim M⁻(k) = 2 ^ n * (n + k - 2).choose k`.  The one analytic input is
`Smooth/ScaleInvariantHarmonic.lean` — a scale-invariant harmonic function on `ℝⁿ ∖ {0}` is
constant for `n ≥ 2` — proved by a single integration by parts on `ℝⁿ` against a radial cut-off;
`Spherical/HomogeneousMonogenic.lean` turns it, by induction on the degree through Euler's
identity, into a removable-singularity theorem for homogeneous monogenics of natural degree.
For `n = 1` the converse fails, and a witness is proved.  Nothing measure-theoretic about the
sphere is formalized: no surface measure, no `L²`, no orthogonality, no Laplace-Beltrami
operator.

`CK/Symmetrized.lean` supplies the *classical* Fueter polynomial — the symmetrized ambient
product of the degree-one Fueter variables — with the ambient-product Leibniz calculus it needs,
and identifies it with `CK(x^α)` for a single repeated coordinate in every degree, in degrees two
and three, and in every real direction.  `CK/SymmetrizedGeneral.lean` proves the general case,
`D V_α = 0` and hence `V_α = CK(x^α)` for every exponent: the permutations of a word are
enumerated by choosing the first letter, which makes the symmetrized sums divided powers for the
coordinate derivatives, and the Dirac image becomes a sum over ordered pairs of distinct
positions that the antisymmetry of the generator commutators cancels.  `CK/FueterClassical.lean`
then restates the Fueter expansion and the right-module basis in terms of the `V_α`, and
`CK/GeneratingFunction.lean` expands the directional generating function,
`(<t,x> - x_0 e_t)^d = ∑_{|k|=d} (d!/k!) t^k V_k`, by the commutative multinomial theorem on the
boundary, since both sides are CK extensions.

`Distribution/` is the first step beyond the smooth theory: Clifford-valued distributions built
on mathlib's `Distribution`, the distributional Dirac operator, and the theorem that it agrees
with the smooth Dirac operator on smooth functions.

In both the abstract and polynomial settings, monogenic vectors are harmonic.
-/
