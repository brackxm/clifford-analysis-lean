/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Algebra.CliffordFrame
public import CliffordAnalysis.Axial.Basic
public import CliffordAnalysis.Axial.CKFischerOrthogonality
public import CliffordAnalysis.Axial.FueterSceHolomorphic
public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.Axial.Realization
public import CliffordAnalysis.Axial.Sommen
public import CliffordAnalysis.Ball.CliffordGegenbauerCompleteness
public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
public import CliffordAnalysis.Hermitian.BallCompletedCalculus
public import CliffordAnalysis.Hermitian.BallMatrixSobolev
public import CliffordAnalysis.Hermitian.MatrixCauchy
public import CliffordAnalysis.CK.Boundary
public import CliffordAnalysis.CK.ConjugateDirac
public import CliffordAnalysis.CK.Dirac
public import CliffordAnalysis.CK.Extension
public import CliffordAnalysis.CK.FueterExpansion
public import CliffordAnalysis.CK.FueterMonomial
public import CliffordAnalysis.CK.FueterSce
public import CliffordAnalysis.CK.HarmonicScalarPart
public import CliffordAnalysis.CK.HomogeneousExtension
public import CliffordAnalysis.CK.Polynomial
public import CliffordAnalysis.CK.PositionPowerExtension
public import CliffordAnalysis.CK.RightModule
public import CliffordAnalysis.CK.Symmetrized
public import CliffordAnalysis.CK.TimeCoefficient
public import CliffordAnalysis.Distribution.Basic
public import CliffordAnalysis.Distribution.Dirac
public import CliffordAnalysis.Distribution.FundamentalSolution
public import CliffordAnalysis.Distribution.RightDirac
public import CliffordAnalysis.Euclidean.Basis
public import CliffordAnalysis.Euclidean.Frame
public import CliffordAnalysis.Euclidean.MonomialProduct
public import CliffordAnalysis.Harmonic.DirichletBall
public import CliffordAnalysis.Harmonic.MonogenicTaylor
public import CliffordAnalysis.Harmonic.PoissonHarmonic
public import CliffordAnalysis.Euclidean.FrameDirac
public import CliffordAnalysis.Polynomial.Almansi
public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Polynomial.Basic
public import CliffordAnalysis.Polynomial.CliffordGegenbauer
public import CliffordAnalysis.Polynomial.CliffordHermite
public import CliffordAnalysis.Polynomial.Dirac
public import CliffordAnalysis.Polynomial.DiracIterate
public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.FischerInner
public import CliffordAnalysis.Polynomial.FischerMonogenic
public import CliffordAnalysis.Polynomial.FischerPositionPower
public import CliffordAnalysis.Polynomial.FischerRadialOrthogonal
public import CliffordAnalysis.Polynomial.HarmonicProjection
public import CliffordAnalysis.Polynomial.Homogeneous
public import CliffordAnalysis.Polynomial.HomogeneousBasis
public import CliffordAnalysis.Polynomial.HomogeneousDirac
public import CliffordAnalysis.Polynomial.Monogenic
public import CliffordAnalysis.Polynomial.Position
public import CliffordAnalysis.Polynomial.PositionDirac
public import ClassicalAnalysis.PolynomialFischer.Fischer
public import ClassicalAnalysis.PolynomialFischer.FischerInner
public import ClassicalAnalysis.PolynomialFischer.FischerOperator
public import CliffordAnalysis.Smooth.Basic
public import CliffordAnalysis.Smooth.BasisIndependence
public import CliffordAnalysis.Smooth.CauchyKernel
public import CliffordAnalysis.Smooth.Derivative
public import CliffordAnalysis.Smooth.Dirac
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Smooth.FDeriv
public import ClassicalAnalysis.Gaussian.GaussianDensity
public import CliffordAnalysis.Smooth.HermiteOrthogonality
public import CliffordAnalysis.Smooth.Inversion
public import CliffordAnalysis.Smooth.Laplacian
public import CliffordAnalysis.Smooth.Local
public import CliffordAnalysis.Smooth.PolynomialRealization
public import CliffordAnalysis.Smooth.TwoSided
public import CliffordAnalysis.Spherical.Completeness
public import CliffordAnalysis.Spherical.HermiteCompleteness
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.HilbertSumActions
public import CliffordAnalysis.Spherical.MeanValue
public import CliffordAnalysis.Spherical.OmegaMultiplication
public import CliffordAnalysis.Spherical.OuterMonogenic
public import CliffordAnalysis.Spherical.Poisson
public import ClassicalAnalysis.Sphere.Polar
public import CliffordAnalysis.Spherical.Restriction
public import CliffordAnalysis.Spherical.Spin.Rotation
public import CliffordAnalysis.Spherical.SphereIntegral
public import ClassicalAnalysis.SphericalHarmonics.Zonal

public import Comparator.Challenge.Brackx1976KMonogenic
public import Comparator.Challenge.Brackx1976NonKMonogenicPoints
public import Comparator.Challenge.Brackx1978BehaviourAtInfinity
public import Comparator.Challenge.Brackx1979QuaternionExponential
public import Comparator.Challenge.BrackxIntegralForms
public import Comparator.Challenge.DelangheBrackx1979RegularAtInfinity
public import Comparator.Challenge.DelangheBrackx1980Duality
public import Comparator.Challenge.DelangheBrackx1980Runge
public import Comparator.Challenge.BrackxQuaternionHilbertModule
public import Comparator.Challenge.Brackx1974QuaternionHilbertSpaces
public import Comparator.Challenge.DelangheBrackx1978HilbertModules
public import Comparator.Challenge.BrackxPincket1982NewtonianPotential
public import Comparator.Challenge.BrackxPincket1985HartogsTheorems
public import Comparator.Challenge.BrackxPincket1986BiregularSeries
public import Comparator.Challenge.BrackxEtAl1984CauchyKowalewski
public import Comparator.Challenge.BrackxPincket1984BochnerMartinelli
public import Comparator.Challenge.BrackxPincket1985BiregularDomains
public import Comparator.Challenge.BrackxPincket1986BiregularSpecialTopics
public import Comparator.Challenge.DelangheEtAl1985DomainsMonogenicity
public import Comparator.Challenge.BrackxEtAl1987GeneralizedInverses
public import Comparator.Challenge.BrackxVanAcker1989HardySpaces
public import Comparator.Challenge.BrackxVanAcker1993ConjugatePoisson
public import Comparator.Challenge.BrackxEtAl1994BergmanKernels
public import Comparator.Challenge.BrackxVanAcker1993BoundaryValues
public import Comparator.Challenge.BrackxEtAl1993ReproducingKernelsSphere
public import Comparator.Challenge.BrackxDeSchepper2004ConjugateHarmonicSpherical
public import Comparator.Challenge.BrackxDeSchepper2004FourierDistributions
public import Comparator.Challenge.BrackxEtAl2004CliffordOrthogonalPolynomialsBall
public import Comparator.Challenge.BrackxEtAl2005CliffordOrthogonalPolynomials

public import Comparator.Challenge.BrackxDeSchepper2009HilbertTransformSphere
public import Comparator.Challenge.BrackxEtAl2017RadialDerivativeDelta
public import Comparator.Challenge.BrackxEtAl1982CliffordAnalysis
public import Comparator.Challenge.DelangheEtAl1992SpinorValuedFunctions
public import Comparator.Challenge.Brackx2018DistributionsSphericalCoordinates
public import Comparator.Challenge.Brackx2019RadialAngularDerivatives
public import Comparator.Challenge.DeMartinoEtAl2023FueterSceQian
public import Comparator.Challenge.BrackxEtAl2006DistributionsOverview
public import Comparator.Challenge.BrackxEtAl2004SphericalMeans
public import Comparator.Challenge.BrackxEtAl2004ComplexDiracPowers
public import Comparator.Challenge.BrackxEtAl2003ConvolutionOperators
public import Comparator.Challenge.BrackxDelanghe2003HarmonicPotentialFields
public import Comparator.Challenge.BrackxDeSchepper2005HilbertDirac
public import Comparator.Challenge.Brackx2010TwoPowerfulTheorems
public import Comparator.Challenge.Brackx2020TwoPowerfulTheoremsPlane
public import Comparator.Challenge.Brackx2024CliffordDistributionsRevisited
public import Comparator.Challenge.Brackx2025CliffordDistributionsRevisited
public import Comparator.Challenge.Brackx2024SignumTransforms
public import Comparator.Challenge.Brackx2024CalculusDeltaDistribution
public import Comparator.Challenge.Sommen1988PlaneWaves
public import Comparator.Challenge.Fischer1918Differentiationsprozesse
public import Comparator.Challenge.BrackxEtAl1989HarmonicMonogenicDecomposition
public import Comparator.Challenge.BrackxEtAl2010FischerDecompositions
public import Comparator.Challenge.BrackxEtAl2010CliffordFourierKernel
public import Comparator.Challenge.BrackxEtAl2009FourierBesselTransform
public import Comparator.Challenge.BrackxSommen2000CliffordHermiteWavelets
public import Comparator.Challenge.BrackxSommen2001ContinuousWaveletTransform
public import Comparator.Challenge.BrackxSommen2001GeneralizedCliffordHermiteTransform
public import Comparator.Challenge.BrackxSommenContinuousCliffordHermiteTransform
public import Comparator.Challenge.BrackxSommen2002CliffordBesselWavelets
public import Comparator.Challenge.BrackxSommen2002BenchmarkingCliffordWavelets
public import Comparator.Challenge.BrackxEtAl2004CliffordLaguerreTransform
public import Comparator.Challenge.BrackxEtAl2004CliffordGegenbauerTransform
public import Comparator.Challenge.BrackxEtAl2006CliffordJacobiTransform
public import Comparator.Challenge.BrackxEtAl2008TwoIndexCliffordHermite
public import Comparator.Challenge.BrackxEtAl2003BiaxialCliffordHermite
public import Comparator.Challenge.BrackxEtAl2006CliffordGaborFilters
public import Comparator.Challenge.BrackxEtAl2007MehlerFormula
public import Comparator.Challenge.BrackxEtAl2006MetricDependentClifford
public import Comparator.Challenge.BrackxEtAl2004NewMultivariablePolynomials
public import Comparator.Challenge.BrackxEtAl2013HistoryFourierWavelets
public import Comparator.Challenge.BrackxEtAl2009FourierTransformCliffordAnalysis
public import Comparator.Challenge.BrackxEtAl2003ContinuousWaveletTransform
public import Comparator.Challenge.BrackxEtAl2010CylindricalFourier
public import Comparator.Challenge.BrackxEtAl2008CylindricalFourierSpectrum
public import Comparator.Challenge.BrackxEtAl2008HermiteanToolbox
public import Comparator.Challenge.BrackxEtAl2005HermitianWaveletBasics
public import Comparator.Challenge.BrackxEtAl2008HermitianCliffordHermiteWavelets
public import Comparator.Challenge.BrackxEtAl2006HermitianCliffordHermiteWavelets
public import Comparator.Challenge.BrackxEtAl2009GeneralizedHermiteanCliffordHermite
public import Comparator.Challenge.BrackxEtAl2007GeneralizedHermiteanCliffordHermiteCWT
public import Comparator.Challenge.BrackxEtAl2008OrthogonalityGeneralizedHermitean
public import Comparator.Challenge.BrackxEtAl2011ComplexCliffordStructure
public import Comparator.Challenge.BrackxEtAl2007HermiteanComplexStructure
public import Comparator.Challenge.BrackxEtAl2007HermiteanSplitting
public import Comparator.Challenge.BrackxEtAlOrthogonalToHermitean
public import Comparator.Challenge.BrackxEtAl2007HermiteanCliffordHermitePolynomials
public import Comparator.Challenge.BrackxEtAl2008MatrixHilbertTransform
public import Comparator.Challenge.BrackxEtAl2009CauchyMartinelliBochner
public import Comparator.Challenge.BrackxEtAl2010HoweDualPair
public import Comparator.Challenge.BrackxEtAl2010KernelsHermiteanDirac
public import Comparator.Challenge.BrackxEtAl2013PrimitivesConjugateHarmonic
public import Comparator.Challenge.BrackxEtAl2009IntegralRepresentation
public import Comparator.Challenge.BrackxEtAl2008DifferentialFormsHermitean
public import Comparator.Challenge.BrackxEtAl2015GeneralizedTaylorHermitean
public import Comparator.Challenge.BrackxEtAl2015EmbeddingFactorsBranching
public import Comparator.Challenge.BrackxEtAl2011DifferentialFormsMultivector
public import Comparator.Challenge.AltavillaEtAl2021ZonalFueter
public import Comparator.Challenge.AbreuBlayaEtAl2014DirichletTypeProblems
public import Comparator.Challenge.AbreuBlayaEtAl2012HolderNormEstimate
public import Comparator.Challenge.AbreuBlayaEtAl2012HermitianHelmholtz
public import Comparator.Challenge.AbreuBlayaEtAl2012QuaternionicCauchy
public import Comparator.Challenge.AbreuBlayaEtAl2013QuaternionicMatrixHilbert
public import Comparator.Challenge.AbreuBlayaEtAl2012QuaternionicBoundaryValue
public import Comparator.Challenge.BrackxEtAl2014QuaternionicFundamentsI
public import Comparator.Challenge.BrackxEtAl2014SymplecticFischer
public import Comparator.Challenge.BrackxEtAl2015OspMonogenicity
public import Comparator.Challenge.BrackxEtAl2016OspFischer
public import Comparator.Challenge.BrackxEtAl2017QuaternionicFundamentsII
public import Comparator.Challenge.BrackxEtAl2020OspCauchy
public import Comparator.Challenge.BrackxEtAl2018SymplecticFischer
public import Comparator.Challenge.Sommen2008FourierBorelDualFischer
public import Comparator.Challenge.BrackxEtAl2009HermiteanHilbertDirac
public import Comparator.Challenge.BrackxEtAl2008HermiteanMonogenicProjection
public import Comparator.Challenge.BrackxEtAl2011HermiteanCKExtension
public import Comparator.Challenge.BrackxEtAl2007NewHilbertTransform
public import Comparator.Challenge.BrackxEtAl2012GoursatDecomposition
public import Comparator.Challenge.BrackxEtAl2012HardyRieszMoisilTeodorescu
public import Comparator.Challenge.BrackxEtAl2012FundamentalSolutions
public import Comparator.Challenge.BrackxEtAl2012TeodorescuOperator
public import Comparator.Challenge.BrackxEtAl2014HarmonicMonogenicPotentials
public import Comparator.Challenge.BrackxEtAl2014LowDimensionalPotentials
public import Comparator.Challenge.BrackxEtAl2015DistributionRepresentation
public import Comparator.Challenge.BrackxEtAl2013BoundaryValuesConvolution
public import Comparator.Challenge.BrackxEtAl2011HalfspacePotentials
public import Comparator.Challenge.Delanghe2007RieszSystem
public import Comparator.Challenge.BrackxEtAl2002ConjugateHarmonic
public import Comparator.Challenge.MalonekRen2002Almansi
public import Comparator.Challenge.Sommen2000FueterTheorem
public import Comparator.Challenge.BrackxEtAl2018MasslessSpinOne
public import Comparator.Challenge.BrackxEtAl2005MultivectorSphericalMonogenics
public import Comparator.Challenge.BrackxEtAl2006FourierSpectra
public import Comparator.Challenge.BrackxEtAl2006SpecificFamily
public import Comparator.Challenge.BrackxEtAl2006CalculusScheme
public import Comparator.Challenge.BrackxEtAl2011FamilyRelations
public import Comparator.Challenge.BrackxDeSchepper2004ConvolutionKernels
public import Comparator.Challenge.BrackxEtAl2005HilbertConjugateHarmonic
public import Comparator.Challenge.BrackxEtAl2005GeneralizedHilbertTransforms
public import Comparator.Challenge.BrackxEtAl2006Generalized2DHilbertTransforms
public import Comparator.Challenge.BrackxEtAl2007HilbertRadon
public import Comparator.Challenge.BrackxEtAl2007MetricHilbertTransform
public import Comparator.Challenge.BrackxEtAl2010HilbertTransformsSurvey
public import Comparator.Challenge.BrackxEtAl2012BranchingMonogenicPolynomials
public import Comparator.Challenge.BrackxEtAl2009DiscreteFunctionTheory
public import Comparator.Challenge.BrackxEtAl2009DiscreteOverview
public import Comparator.Challenge.BrackxEtAl2008MonogenicProjections
public import Comparator.Challenge.BrackxEtAl2005CliffordFourierTransform
public import Comparator.Challenge.BrackxEtAl2005DifferentialForms
public import Comparator.Challenge.BrackxEtAl2006TwoDimensionalCliffordFourier
public import Comparator.Challenge.BrackxEtAl2006CliffordHermiteMonogenicOperators
public import Comparator.Challenge.BrackxEtAl2006CliffordHermitePolynomialFramework
public import Comparator.Challenge.BrackxEtAl2003HermiteTransform
public import Comparator.Challenge.BrackxEtAlQuaternionHermiteTransform
public import Comparator.Challenge.Brackx1978SeminormedDifferentiability
public import Comparator.Challenge.BrackxEtAl2006NewHilbertTransformSphere
public import Comparator.Challenge.BrackxDeSchepper2008HilbertTransformHypersurface
public import Comparator.Challenge.PenaPenaSommen2010FueterSaga
public import Comparator.Challenge.Delanghe2010MoisilTheodoresco
public import Comparator.Challenge.DelangheEtAl2011MoisilTheodorescoHodgeDeRham
public import Comparator.Challenge.DelangheEtAl2012HodgeDeRhamFischer
public import Comparator.Challenge.Lavicka2010HActionFischer
public import Comparator.Challenge.MalonekEtAl2009InframonogenicCK
public import Comparator.Challenge.PenaPenaSommen2009MonogenicGaussian
public import Comparator.Challenge.MalonekEtAl2010InframonogenicFischer
public import Comparator.Challenge.PenaPenaSommen2011BiregularFueter
public import Comparator.Challenge.PenaPenaSommen2015BiaxialFunkHecke
public import Comparator.Challenge.PenaPenaEtAl2017BiaxialFueter
public import Comparator.Challenge.DeMartinoEtAl2023CliffordAppell
public import Comparator.Challenge.DeMartinoGuzmanAdan2026HarmonicCK
public import Comparator.Challenge.ColomboEtAl2014InverseFueter
public import Comparator.Challenge.DeBieEtAl2011CliffordFourierClass
public import Comparator.Challenge.PenaPenaEtAl2017TwoSidedAxial
public import Comparator.Challenge.PenaPena2013ShiftedAppell
public import Comparator.Challenge.DeBieEtAl2014GeneratingFunctions
public import Comparator.Challenge.PenaPenaSommen2012TwoSidedVekua

/-!
# The comparator challenge: the paper's headline theorems, stated

The headline theorems are stated here; the numbered results of each source with a file in
`CliffordAnalysis/Literature/` are stated in `Comparator/Challenge/`, one module per source, and
imported above.

Every theorem a `theorem` environment of the paper names, in the paper's order, stated
again here and proved by `sorry`; the definitions the paper names alongside them
(`ckBoundaryLinearEquiv`, `homogeneousCKExtensionLinearEquiv`, `smoothInversionLinearEquiv`,
`sphereSpinL2`) are not theorems and are not judged.  `lake comparator`, configured by
`comparator.json`, checks that `Comparator/Solution.lean` proves each of these statements with
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and that the kernel accepts it.
The solution states nothing itself: each of its theorems has the type of the library's own
declaration, so the comparison is between this file and the library.

To trust the headline theorems a reader therefore reads this file and the definitions it
mentions, in the modules imported above, and not the proofs.  The comparison is syntactic: each
statement here must elaborate to exactly the library's statement, not merely to a definitionally
equal one (the repository's consistency check compares only the lists of names).  Where the
library's statement was elaborated under fewer imports than this file has, the instance it found
is pinned by a `local instance` below; smoothness is written `((⊤ : ℕ∞) : WithTop ℕ∞)`, the
meaning of mathlib's scoped `∞`, since `⊤ : WithTop ℕ∞` would be analyticity.
-/

public section

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator

open ClassicalAnalysis

theorem dirac_sq.{u_1, u_2, u_3}
    {M : Type u_1}
    [AddCommGroup M]
    [Module ℝ M]
    {ι : Type u_2}
    [Fintype ι]
    {Q : QuadraticForm ℝ M}
    {X : Type u_3}
    [AddCommGroup X]
    [Module (CliffordAlgebra Q) X]
    [Module ℝ X]
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (hcomm : ∀ (i j : ι) (f : X), (d i) ((d j) f) = (d j) ((d i) f))
    (f : X) :
    dirac F d (dirac F d f) = -coordinateLaplacian d f := sorry

theorem polynomialDirac_polynomialPosition_anticomm
    {n : ℕ}
    (f : CliffordPolynomial n) :
    polynomialDirac (polynomialPosition f) + polynomialPosition (polynomialDirac f) = -(2 • polynomialEuler f) - n • f := sorry

theorem polynomialEuler_dirac_commutator
    {n : ℕ}
    (f : CliffordPolynomial n) :
    polynomialEuler (polynomialDirac f) - polynomialDirac (polynomialEuler f) = -polynomialDirac f := sorry

theorem polynomialEuler_eq_nsmul_of_mem_homogeneous
    {n : ℕ}
    {k : ℕ}
    {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialEuler f = k • f := sorry

theorem polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    {n : ℕ}
    {k : ℕ}
    {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic f) :
    polynomialDirac (polynomialPosition f) = -((2 * k + n) • f) := sorry

theorem homogeneousCliffordFischer_classical_unique
    {n : ℕ}
    {d : ℕ}
    (hn : 0 < n)
    {M : ℕ → CliffordPolynomial n}
    {M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1), M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq : ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s) =
        ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M' s))
    (s : ℕ)
    (h9 : s ∈ Finset.range (d + 1)) :
    M s = M' s := sorry

theorem cliffordFischer_isInternal
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    DirectSum.IsInternal fun (s : Fin (d + 1)) ↦
        Submodule.comap (Submodule.restrictScalars ℝ (homogeneousCliffordSubmodule n d)).subtype
          (positionMonogenicPiece n d s) := sorry

theorem cliffordHarmonicFischer_isInternal
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    DirectSum.IsInternal fun (j : Fin (d / 2 + 1)) ↦
        Submodule.comap (Submodule.restrictScalars ℝ (homogeneousCliffordSubmodule n d)).subtype
          (radialHarmonicCliffordPiece n d j) := sorry

theorem homogeneousHarmonic_fischer_directSum
    {n : ℕ}
    {k : ℕ}
    (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
          homogeneousMonogenicSubmodule n (k + 1) ⊔ homogeneousMonogenicPositionSubmodule n k ∧
        Disjoint (homogeneousMonogenicSubmodule n (k + 1)) (homogeneousMonogenicPositionSubmodule n k) := sorry

theorem polynomialDiracIterate_eq_zero_iff_exists_almansi
    {n : ℕ}
    (hn : 0 < n)
    (f : CliffordPolynomial n)
    (m : ℕ) :
    polynomialDiracIterate m f = 0 ↔
        ∃ (g : ℕ → CliffordPolynomial n),
          (∀ (j : ℕ), PolynomialMonogenic (g j)) ∧ f = ∑ j ∈ Finset.range m, polynomialPositionPower j (g j) := sorry

theorem almansi_isInternal
    {n : ℕ}
    (hn : 0 < n)
    (m : ℕ) :
    DirectSum.IsInternal fun (j : Fin m) ↦ Submodule.comap (polynomialDiracLinearMap ^ m).ker.subtype (almansiPiece n m j) := sorry

theorem scalarLaplacian_iterate_eq_zero_iff_exists_almansi
    {n : ℕ}
    (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ)
    (m : ℕ) :
    (⇑scalarLaplacian)^[m] p = 0 ↔
        ∃ (h : ℕ → MvPolynomial (Fin n) ℝ),
          (∀ (j : ℕ), ScalarHarmonic (h j)) ∧ p = ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h j := sorry

theorem exists_fischer_decomposition_all
    {n : ℕ}
    {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k)
    (hp0 : p ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    ∃ (q : MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ), (fischerOperator n p) h = 0 ∧ f = p * q + h := sorry

theorem fischer_decomposition_unique
    {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin n) ℝ}
    {q' : MvPolynomial (Fin n) ℝ}
    {h : MvPolynomial (Fin n) ℝ}
    {h' : MvPolynomial (Fin n) ℝ}
    (hp0 : p ≠ 0)
    (hh : (fischerOperator n p) h = 0)
    (hh' : (fischerOperator n p) h' = 0)
    (heq : p * q + h = p * q' + h') :
    q = q' ∧ h = h' := sorry

theorem isCompl_range_mulLeft_ker_fischerOperator
    {n : ℕ}
    {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k)
    (hp0 : p ≠ 0) :
    IsCompl (LinearMap.mulLeft ℝ p).range (LinearMap.ker (fischerOperator n p)) := sorry

theorem fischerInner_mul_eq_zero_of_fischerOperator_eq_zero
    {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    {h : MvPolynomial (Fin n) ℝ}
    (hh : (fischerOperator n p) h = 0)
    (q : MvPolynomial (Fin n) ℝ) :
    fischerInner (p * q) h = 0 := sorry

theorem cliffordFischerInner_polynomialPosition
    {n : ℕ}
    (f : CliffordPolynomial n)
    (g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPosition f) g = -cliffordFischerInner f (polynomialDirac g) := sorry

theorem cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne
    {n : ℕ}
    {d : ℕ}
    {s : Fin (d + 1)}
    {t : Fin (d + 1)}
    (hst : s ≠ t)
    {f : CliffordPolynomial n}
    (hf : f ∈ positionMonogenicPiece n d s)
    {g : CliffordPolynomial n}
    (hg : g ∈ positionMonogenicPiece n d t) :
    cliffordFischerInner f g = 0 := sorry

theorem euclideanCliffordMonomial_mul
    {n : ℕ}
    (s : Finset (Fin n))
    (t : Finset (Fin n)) :
    euclideanCliffordMonomial n s * euclideanCliffordMonomial n t =
        euclideanMonomialSign s t • euclideanCliffordMonomial n (symmDiff s t) := sorry

theorem cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff
    {n : ℕ}
    (f : CliffordPolynomial n) :
    (cliffordScalarCoord n) (cliffordFischerInner f f) = 0 ↔ f = 0 := sorry

theorem finrank_homogeneousCliffordPolynomial_closedForm
    (n : ℕ)
    (d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) = 2 ^ n * (n + d - 1).choose d := sorry

theorem finrank_homogeneousMonogenic_closedForm
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n d) = 2 ^ n * (n + d - 2).choose d := sorry

theorem finrank_scalarHarmonic_closedForm_of_two_le
    {n : ℕ}
    {k : ℕ}
    (hn : 0 < n)
    (hk : 2 ≤ k) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n k) = (n + k - 1).choose k - (n + k - 3).choose (k - 2) := sorry

theorem finrank_homogeneousHarmonic_eq_two_pow_mul_scalar
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
        2 ^ n * Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) := sorry

theorem ckDirac_ckExtension
    {n : ℕ}
    (f : CliffordPolynomial n) :
    ckDirac (ckExtension f) = 0 := sorry

theorem ckBoundaryEval_ckExtension
    {n : ℕ}
    (f : CliffordPolynomial n) :
    ckBoundaryEval (ckExtension f) = f := sorry

theorem ckTimeCoefficient_recurrence
    {n : ℕ}
    (f : CKPolynomial n)
    (hf : ckDirac f = 0)
    (j : ℕ) :
    ((↑j : ℝ) + 1) • (ckTimeCoefficient (j + 1) : CKPolynomial n → CliffordPolynomial n) f +
          polynomialDirac ((ckTimeCoefficient j : CKPolynomial n → CliffordPolynomial n) f) =
        0 := sorry

theorem ckExtension_unique
    {n : ℕ}
    (f : CliffordPolynomial n)
    (F : CKPolynomial n)
    (hF : ckDirac F = 0)
    (hboundary : ckBoundaryEval F = f) :
    F = ckExtension f := sorry

theorem finrank_homogeneousCKMonogenic_closedForm
    (n : ℕ)
    (d : ℕ) :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) = 2 ^ n * (n + d - 1).choose d := sorry

theorem iSup_ckPositionMonogenicPiece
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    ⨆ (s : Fin (d + 1)), ckPositionMonogenicPiece n d s = homogeneousCKMonogenicSubmodule n d := sorry

theorem ckPositionMonogenicPiece_iSupIndep
    {n : ℕ}
    (hn : 0 < n)
    (d : ℕ) :
    iSupIndep (ckPositionMonogenicPiece n d) := sorry

theorem ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne
    {n : ℕ}
    {k : ℕ}
    {l : ℕ}
    {M : CliffordPolynomial n}
    {N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l)
    (hNm : PolynomialMonogenic N)
    (hkl : k ≠ l)
    (s : ℕ)
    (t : ℕ) :
    ckSphereInner ((ckRealize n) (ckExtension (polynomialPositionPower s M)))
          ((ckRealize n) (ckExtension (polynomialPositionPower t N))) =
        0 := sorry

theorem ckDirac_ckFueterSymmetrized
    {n : ℕ}
    (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrized l) = 0 := sorry

theorem ckFueterPolynomial_eq_ckFueterMonomial
    {n : ℕ}
    (α : Fin n →₀ ℕ) :
    ckFueterPolynomial α = ckFueterMonomial 1 α := sorry

theorem ckPartialDerivative_ckFueterPolynomial
    {n : ℕ}
    (i : Fin n)
    (α : Fin n →₀ ℕ) :
    (ckPartialDerivative (some i)) (ckFueterPolynomial α) = α i • ckFueterPolynomial (α - Finsupp.single i 1) := sorry

theorem exists_unique_ckFueter_rightExpansion_classical
    {n : ℕ}
    {d : ℕ}
    (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    ∃! a : HomogeneousExponent n d → EuclideanCliffordAlgebra n,
        ↑F = ∑ α : HomogeneousExponent n d, (ckRightMul (a α)) (ckFueterPolynomial ↑α) := sorry

theorem exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule
    (n : ℕ)
    (d : ℕ) :
    ∃ (T : Finset (Fin n → ℝ)),
        Submodule.span ℝ
            ((fun (t : Fin n → ℝ) ↦ (∑ i, t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ d) '' ↑T) =
          MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := sorry

theorem fischerInner_sum_smul_X_pow
    {n : ℕ}
    {d : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d)
    (t : Fin n → ℝ) :
    fischerInner p ((∑ i : Fin n, t i • MvPolynomial.X i) ^ d) = ↑d.factorial * (MvPolynomial.eval t) p := sorry

theorem exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span
    (n : ℕ)
    (d : ℕ) :
    ∃ (T : Finset (Fin n → ℝ)),
        homogeneousCKMonogenicRightSubmodule n d =
          Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ ((fun (t : Fin n → ℝ) ↦ ckDirectionalFueterVariable t ^ d) '' ↑T) := sorry

theorem ckDirac_ckLaplacian_iterate_ckPosition_pow
    (m : ℕ)
    (k : ℕ) :
    ckDirac (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k)) = 0 := sorry

theorem ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension
    (m : ℕ)
    (s : ℕ) :
    ckLaplacian^[m + 1] (ckPosition (2 * (m + 1) + 1) ^ (s + 2 * (m + 1))) =
        fueterSceConstant (m + 1) s • ckExtension (polynomialPositionPower s (CliffordPolynomial.ofClifford 1)) := sorry

theorem Examples.ckLaplacian_ckPosition_pow_three :
    ckDirac (ckLaplacian (ckPosition 3 ^ 3)) = 0 ∧ ckLaplacian (ckPosition 3 ^ 3) ≠ 0 := sorry

theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift
    (m : ℕ)
    {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P)
    (j : ℕ) :
    ckDirac (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) = 0 := sorry

theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension
    (m : ℕ)
    {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P)
    (hmk : m + k ≠ 0)
    (s : ℕ) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ (s + 2 * (m + k)) * ckBoundaryLift P) =
        fueterSceConstant (m + k) s • ckExtension (polynomialPositionPower s P) := sorry

theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero
    (m : ℕ)
    {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P)
    (hmk : m + k ≠ 0)
    (hP0 : P ≠ 0) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ (2 * (m + k)) * ckBoundaryLift P) ≠ 0 := sorry

-- Elaborated in `Smooth/BasisIndependence.lean`, these three found `NormedSpace ℝ ℝ` (and the first
-- `Semiring ℝ`) by the instances below; this file's imports would find others.
section
attribute [local instance high] NormedField.toNormedSpace Real.semiring

theorem cliffordSmooth_iff_contDiff_basis.{u_1}
    {n : ℕ}
    {ι : Type u_1}
    [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordSmooth f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (x : EuclideanPoint n) ↦ b.equivFun (f x) := sorry

end

section
attribute [local instance high] NormedField.toNormedSpace

theorem cliffordSmooth_iff_contDiff
    {n : ℕ}
    (p : AddGroupNorm (EuclideanCliffordAlgebra n))
    (hp : ∀ (c : ℝ) (a : EuclideanCliffordAlgebra n), p (c • a) ≤ |c| * p a)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    letI : NormedAddCommGroup (EuclideanCliffordAlgebra n) := p.toNormedAddCommGroup
    letI : NormedSpace ℝ (EuclideanCliffordAlgebra n) := { norm_smul_le := hp }
    CliffordSmooth f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := sorry

end

section
attribute [local instance high] NormedField.toNormedSpace

theorem cliffordSmooth_iff_contDiff_coordinateAddGroupNorm
    {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    letI : NormedAddCommGroup (EuclideanCliffordAlgebra n) :=
      (coordinateAddGroupNorm n).toNormedAddCommGroup
    letI : NormedSpace ℝ (EuclideanCliffordAlgebra n) :=
      { norm_smul_le := coordinateAddGroupNorm_smul_le }
    CliffordSmooth f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := sorry

end

theorem cliffordPolynomialRealize_injective
    (n : ℕ) :
    Function.Injective ⇑(cliffordPolynomialRealize n) := sorry

theorem smoothDirac_cliffordPolynomialRealize
    {n : ℕ}
    (P : CliffordPolynomial n) :
    smoothDirac ((cliffordPolynomialRealize n) P) = (cliffordPolynomialRealize n) (polynomialDirac P) := sorry

theorem smoothLaplacian_cliffordPolynomialRealize
    {n : ℕ}
    (P : CliffordPolynomial n) :
    smoothLaplacian ((cliffordPolynomialRealize n) P) = (cliffordPolynomialRealize n) (polynomialLaplacian P) := sorry

theorem polynomialMonogenic_iff_smoothDirac_realize_eq_zero
    {n : ℕ}
    (P : CliffordPolynomial n) :
    PolynomialMonogenic P ↔ smoothDirac ((cliffordPolynomialRealize n) P) = 0 := sorry

theorem smoothLaplacian_eq_sum
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) :
    smoothLaplacian f = fun (x : EuclideanPoint n) ↦ ∑ i : Fin n, smoothPartial i (smoothPartial i f) x := sorry

theorem smoothDirac_sq
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

theorem smoothLaplacian_eq_sum_of_cliffordContDiff
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff 2 f) :
    smoothLaplacian f = fun (x : EuclideanPoint n) ↦ ∑ i : Fin n, smoothPartial i (smoothPartial i f) x := sorry

theorem smoothDirac_sq_of_cliffordContDiff
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff 2 f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

theorem SmoothMonogenicOnNhd.harmonicOnNhd
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    (hf : SmoothMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (⇑(euclideanSpaceEquiv n) ⁻¹' Ω) := sorry

theorem CliffordContDiffOn.harmonicOnNhd
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    (hf : CliffordContDiffOn 2 f Ω)
    (hΩ : IsOpen Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (⇑(euclideanSpaceEquiv n) ⁻¹' Ω) := sorry

theorem SmoothMonogenic.smoothLaplacian_eq_zero
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothMonogenic f) :
    smoothLaplacian f = 0 := sorry

theorem SmoothMonogenic.harmonicAt
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothMonogenic f)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y := sorry

theorem smoothMonogenicOnNhd_cauchyKernel
    {n : ℕ} :
    SmoothMonogenicOnNhd (cauchyKernel n) {0}ᶜ := sorry

theorem harmonicOnNhd_cauchyKernel
    {n : ℕ} :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (cauchyKernel n)) (⇑(euclideanSpaceEquiv n) ⁻¹' {0}ᶜ) := sorry

theorem smoothTwoSidedMonogenicOnNhd_cauchyKernel
    {n : ℕ} :
    SmoothTwoSidedMonogenicOnNhd (cauchyKernel n) {0}ᶜ := sorry

theorem finrank_outerSphericalMonogenic
    {n : ℕ}
    (hn : 2 ≤ n)
    (k : ℕ) :
    Module.finrank ℝ ↥(outerSphericalMonogenicSubmodule n k) = 2 ^ n * (n + k - 2).choose k := sorry

theorem exists_eq_smoothInversion_of_isOuterSphericalMonogenic
    {n : ℕ}
    (hn : 2 ≤ n)
    {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : IsOuterSphericalMonogenic k F) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k, F = smoothInversion ((cliffordPolynomialRealize n) P) := sorry

theorem not_surjective_smoothInversionLinear_one :
    ¬Function.Surjective ⇑(smoothInversionLinear 1 0) := sorry

theorem sphereMeasure_real_univ_eq_two_mul
    {n : ℕ} :
    (sphereMeasure n).real Set.univ = 2 * √Real.pi ^ n / Real.Gamma (↑n / 2) := sorry

theorem integral_eq_integral_Ioi_integral_unitSphere.{u_1}
    {n : ℕ}
    {F : Type u_1}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (hn : 0 < n)
    {f : EuclideanPoint n → F}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    ∫ (x : EuclideanPoint n), f x =
        ∫ (r : ℝ) in Set.Ioi 0, r ^ (n - 1) • ∫ (ω : ↑(unitSphere n)), f (r • (euclideanSpaceEquiv n) ↑ω) ∂sphereMeasure n := sorry

theorem integral_radial_smul_homogeneous.{u_1}
    {n : ℕ}
    {F : Type u_1}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (hn : 0 < n)
    (g : ℝ → ℝ)
    (f : EuclideanPoint n → F)
    (k : ℕ)
    (hf : ∀ (ω : ↑(unitSphere n)) (r : ℝ), 0 < r → f (r • (euclideanSpaceEquiv n) ↑ω) = r ^ k • f ((euclideanSpaceEquiv n) ↑ω)) :
    ∫ (x : EuclideanPoint n), g (euclideanNorm x) • f x =
        (∫ (r : ℝ) in Set.Ioi 0, r ^ (n - 1 + k) * g r) •
          ∫ (ω : ↑(unitSphere n)), f ((euclideanSpaceEquiv n) ↑ω) ∂sphereMeasure n := sorry

theorem sphereInner_homogeneousMonogenic_eq_zero_of_ne
    {n : ℕ}
    {k : ℕ}
    {l : ℕ}
    {M : CliffordPolynomial n}
    {N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    sphereInner ((sphereRestrict n) M) ((sphereRestrict n) N) = 0 := sorry

theorem iSup_sphericalHarmonicLp_topologicalClosure
    {n : ℕ} :
    (⨆ (k : ℕ), sphericalHarmonicLp n k).topologicalClosure = ⊤ := sorry

theorem sphericalMonogenicPairL2_isHilbertSum
    {n : ℕ} :
    IsHilbertSum ℝ (fun (k : ℕ) ↦ ↥(sphericalMonogenicPairL2 n k)) fun (k : ℕ) ↦ (sphericalMonogenicPairL2 n k).subtypeₗᵢ := sorry

theorem map_outerSphericalMonogenicSubmodule_sphereRestrictFunction
    {n : ℕ}
    (hn : 2 ≤ n)
    (k : ℕ) :
    Submodule.map (sphereRestrictFunction n) (outerSphericalMonogenicSubmodule n k) =
        sphericalMonogenicPositionSubmodule n k := sorry

theorem map_homogeneousHarmonicSubmodule_sphereRestrict
    {n : ℕ}
    (hn : 2 ≤ n)
    (k : ℕ) :
    Submodule.map (sphereRestrict n) (homogeneousHarmonicSubmodule n (k + 1)) =
          sphericalMonogenicSubmodule n (k + 1) ⊔
            Submodule.map (sphereRestrictFunction n) (outerSphericalMonogenicSubmodule n k) ∧
        Disjoint (sphericalMonogenicSubmodule n (k + 1))
          (Submodule.map (sphereRestrictFunction n) (outerSphericalMonogenicSubmodule n k)) := sorry

theorem measurePreserving_orthogonalSphereHomeomorph
    {n : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) :
    MeasureTheory.MeasurePreserving (⇑(orthogonalSphereHomeomorph A)) (sphereMeasure n) (sphereMeasure n) := sorry

theorem sphericalMonogenicProjection_sphereRestrictL2
    {n : ℕ}
    (P : CliffordPolynomial n)
    {k : ℕ}
    (hk : 2 * (↑k : ℝ) + (↑n : ℝ) - 2 ≠ 0) :
    (sphericalMonogenicProjection n k : ↥(CliffordSphereL2 n) → ↥(CliffordSphereL2 n))
          ((sphereRestrictL2 n : CliffordPolynomial n → ↥(CliffordSphereL2 n)) P) =
        (2 * (↑k : ℝ) + (↑n : ℝ) - 2)⁻¹ •
          (sphereRestrictL2 n : CliffordPolynomial n → ↥(CliffordSphereL2 n))
            (((↑k : ℝ) + (↑n : ℝ) - 2) • sphereHarmonicComponent n k P - polynomialAngular (sphereHarmonicComponent n k P)) := sorry

theorem sphericalMonogenicProjection_eq_neg
    {n : ℕ}
    (k : ℕ)
    (f : ↥(CliffordSphereL2 n)) :
    (sphericalMonogenicProjection n k) f =
        -(spherePositionL2 n) ((sphericalMonogenicPositionProjection n k) ((spherePositionL2 n) f)) := sorry

theorem hasSum_pow_mul_zonalKernel
    {n : ℕ}
    (hn : 2 ≤ n)
    (ω : ↑(unitSphere n))
    (η : ↑(unitSphere n))
    {r : ℝ}
    (hr : |r| < 1) :
    HasSum (fun (k : ℕ) ↦ r ^ k * zonalKernel n k ω η) (poissonKernel n r ω η) := sorry

theorem harmonicOnNhd_poissonIntegral
    {n : ℕ}
    {f : ↑(unitSphere n) → ℝ}
    (hf : Continuous f) :
    InnerProductSpace.HarmonicOnNhd (poissonIntegral n f) (Metric.ball 0 1) := sorry

theorem tendstoUniformly_poissonIntegral
    {n : ℕ}
    (hn : 2 ≤ n)
    {f : ↑(unitSphere n) → ℝ}
    (hf : Continuous f) :
    TendstoUniformly (fun (r : ℝ) (η : ↑(unitSphere n)) ↦ poissonIntegral n f (r • ↑η)) f (nhdsWithin 1 (Set.Iio 1)) := sorry

theorem eqOn_poissonExtension
    {n : ℕ}
    (hn : 2 ≤ n)
    {f : ↑(unitSphere n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn u (Metric.closedBall 0 1))
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 1))
    (hb : ∀ (ω : ↑(unitSphere n)), u ↑ω = f ω) :
    Set.EqOn u (poissonExtension n f) (Metric.closedBall 0 1) := sorry

theorem eq_inv_smul_integral_of_harmonicOnNhd.{u_1}
    {n : ℕ}
    (hn : 2 ≤ n)
    {F : Type u_1}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    [CompleteSpace F]
    {u : EuclideanSpace ℝ (Fin n) → F}
    {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ}
    (hr : 0 < r)
    (hc : ContinuousOn u (Metric.closedBall c r))
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball c r)) :
    u c = ((sphereMeasure n).real Set.univ)⁻¹ • ∫ (ω : ↑(unitSphere n)), u (c + r • ↑ω) ∂sphereMeasure n := sorry

theorem eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    {c : EuclideanPoint n}
    {r : ℝ}
    (hn : 2 ≤ n)
    (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (hr : 0 < r)
    (hc : ∀ (x : EuclideanPoint n), euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    f c = (r ^ n * ((sphereMeasure n).real Set.univ / ↑n))⁻¹ • cliffordIntegral ((euclideanBall c r).indicator f) := sorry

theorem exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm
    {n : ℕ}
    (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : (euclideanSpaceEquiv n) y₀ ∈ Ω)
    (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule n k, (cliffordPolynomialRealize n) Q = cliffordTaylorTerm f y₀ k := sorry

theorem hasSum_cliffordTaylorTerm_of_ball_subset
    {n : ℕ}
    (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    {R : ℝ}
    (hB : Metric.ball y₀ R ⊆ (⇑(euclideanSpaceEquiv n) : EuclideanSpace ℝ (Fin n) → EuclideanPoint n) ⁻¹' Ω)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball y₀ R) :
    HasSum (fun (k : ℕ) ↦ (↑k.factorial : ℝ)⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
        (cliffordCoordinatesL2 f x) := sorry

theorem tendstoLocallyUniformlyOn_cliffordTaylorTerm
    {n : ℕ}
    (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    {R : ℝ}
    (hB : Metric.ball y₀ R ⊆ (⇑(euclideanSpaceEquiv n) : EuclideanSpace ℝ (Fin n) → EuclideanPoint n) ⁻¹' Ω) :
    TendstoLocallyUniformlyOn
        (fun (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) ↦
          ∑ k ∈ Finset.range N, (↑k.factorial : ℝ)⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
        (cliffordCoordinatesL2 f) Filter.atTop (Metric.ball y₀ R) := sorry

theorem hermiteInner_cliffordHermite_eq_zero
    {n : ℕ}
    {k : ℕ}
    {l : ℕ}
    {s : ℕ}
    {t : ℕ}
    {M : CliffordPolynomial n}
    {N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l)
    (hNm : PolynomialMonogenic N)
    (h : s ≠ t ∨ k ≠ l) :
    hermiteInner (cliffordHermite s M) (cliffordHermite t N) = 0 := sorry

theorem hermiteInner_cliffordHermite_self_eq_smul_sphereInner
    {n : ℕ}
    {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M)
    (hn : 0 < n)
    (s : ℕ) :
    hermiteInner (cliffordHermite s M) (cliffordHermite s M) =
        (2 ^ ((↑s : ℝ) + (↑k : ℝ) + (↑n : ℝ) / 2 - 1) * (↑(s / 2).factorial : ℝ) *
            Real.Gamma ((↑((s + 1) / 2) : ℝ) + ((↑k : ℝ) + (↑n : ℝ) / 2))) •
          sphereInner ((sphereRestrict n : CliffordPolynomial n → (↑(unitSphere n) : Type) → EuclideanCliffordAlgebra n) M)
            ((sphereRestrict n : CliffordPolynomial n → (↑(unitSphere n) : Type) → EuclideanCliffordAlgebra n) M) := sorry

theorem cliffordHermiteL2_isHilbertSum
    {n : ℕ}
    (hn : 0 < n) :
    IsHilbertSum ℝ (fun (i : ℕ × ℕ) ↦ ↥(cliffordHermiteL2 n i)) fun (i : ℕ × ℕ) ↦ (cliffordHermiteL2 n i).subtypeₗᵢ := sorry

theorem gegenbauerInner_cliffordGegenbauer_eq_zero
    {n : ℕ}
    (hn : 0 < n)
    {α : ℝ}
    (hα : -1 < α)
    {k : ℕ}
    {l : ℕ}
    {s : ℕ}
    {t : ℕ}
    {M : CliffordPolynomial n}
    {N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l)
    (hNm : PolynomialMonogenic N)
    (h : s ≠ t ∨ k ≠ l) :
    gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α t N) = 0 := sorry

theorem gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma
    {n : ℕ}
    {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M)
    (hn : 0 < n)
    {α : ℝ}
    (hα : -1 < α)
    (p : ℕ)
    (hp : 0 < α + ↑p + ↑(n + 2 * k) / 2) :
    gegenbauerInner α (cliffordGegenbauer α (2 * p) M) (cliffordGegenbauer α (2 * p) M) =
        (2 ^ (4 * p) * ↑p.factorial * Real.Gamma (α + 2 * ↑p + 1) ^ 2 * Real.Gamma (↑(n + 2 * k) / 2 + ↑p) /
            (2 * Real.Gamma (α + ↑p + 1) * Real.Gamma (α + ↑p + ↑(n + 2 * k) / 2) * (α + 2 * ↑p + ↑(n + 2 * k) / 2))) •
          sphereInner ((sphereRestrict n) M) ((sphereRestrict n) M) := sorry

theorem denseRange_ballRestrictL2
    {n : ℕ}
    (hn : 0 < n)
    {α : ℝ}
    (hα : -1 < α) :
    DenseRange ⇑(ballRestrictL2 hn hα) := sorry

theorem cliffordGegenbauerL2_isHilbertSum
    {n : ℕ}
    (hn : 0 < n)
    {α : ℝ}
    (hα : -1 < α) :
    IsHilbertSum ℝ (fun (i : ℕ × ℕ) ↦ ↥(cliffordGegenbauerL2 hn hα i.1 i.2)) fun (i : ℕ × ℕ) ↦
        (cliffordGegenbauerL2 hn hα i.1 i.2).subtypeₗᵢ := sorry

theorem ballMat_dirichlet_dirac
    {n : ℕ}
    {k : ℕ}
    {F : BallMatDist n}
    {G : SphereMatDist n}
    (hF : F ∈ ballMatSobolev n (k + 1))
    (hG : G ∈ sphereMatSobolev n (k + 1)) :
    ((∃ U ∈ ballMatSobolev n 1, ballMatD n U = F ∧ ballMatTr n U = G) ↔
        hermConst n • G - ballMatTr n (ballCV n G) = ballMatTr n (ballTV n F)) ∧
      ∀ U ∈ ballMatSobolev n 1, ballMatD n U = F → ballMatTr n U = G →
        U = (hermConst n)⁻¹ • (ballCV n G + ballTV n F) ∧ U ∈ ballMatSobolev n (k + 1) := sorry

theorem ballMat_bergman_decomposition
    {n : ℕ}
    {k : ℕ}
    {U : BallMatDist n}
    (hU : U ∈ ballMatSobolev n (k + 1)) :
    (∃ g ∈ sphereMatSobolev n (k + 1), hermConst n • g = ballMatTr n (ballCV n g) ∧
        ballMatTr n (ballTV n (ballCV n g)) = ballMatTr n (ballTV n U)) ∧
      ∀ g ∈ sphereMatSobolev n (k + 1),
        ballMatTr n (ballTV n (ballCV n g)) = ballMatTr n (ballTV n U) →
        ballCV n g ∈ ballMatSobolev n (k + 1) ∧ ballMatD n (ballCV n g) = 0 ∧
          (∃ s ∈ ballMatSobolev n (k + 2), ballMatTr n s = 0 ∧ U = ballCV n g + ballMatD n s) ∧
          ∀ A ∈ ballMatSobolev n 0, ∀ s ∈ ballMatSobolev n 1, ballMatD n A = 0 →
            ballMatTr n s = 0 → U = A + ballMatD n s → A = ballCV n g := sorry

theorem ballMat_dirichlet_dirac_sq
    {n : ℕ}
    {k : ℕ}
    {F H A A' s s' : BallMatDist n}
    (hF : F ∈ ballMatSobolev n k)
    (hH : H ∈ ballMatSobolev n (k + 2))
    (hA : A ∈ ballMatSobolev n 0)
    (hDA : ballMatD n A = 0)
    (hs : s ∈ ballMatSobolev n 1)
    (hts : ballMatTr n s = 0)
    (hDH : ballMatD n H = A + ballMatD n s)
    (hA' : A' ∈ ballMatSobolev n 0)
    (hDA' : ballMatD n A' = 0)
    (hs' : s' ∈ ballMatSobolev n 1)
    (hts' : ballMatTr n s' = 0)
    (hTF : ballTV n F = A' + ballMatD n s') :
    ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s') ∈ ballMatSobolev n (k + 2) ∧
      ballMatTr n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s')) = ballMatTr n H ∧
      ballMatD n (ballMatD n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s'))) = F) ∧
    ∀ U ∈ ballMatSobolev n 1, ballMatD n (ballMatD n U) = F → ballMatTr n U = ballMatTr n H →
      U = (hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s') := sorry

theorem smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial
    (m : ℕ)
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (h₀ : ∀ (q : ℝ × ℝ), axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ (q : ℝ × ℝ), axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKDirac (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b)) = 0 := sorry

theorem smoothCKLaplacian_iterate_smoothAxial_odd
    (m : ℕ)
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (h₀ : ∀ (q : ℝ × ℝ), axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ (q : ℝ × ℝ), axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b) =
        smoothAxial (2 * m + 1) (fun (q : ℝ × ℝ) ↦ 4 ^ m * ↑m.factorial * axialRadialDeriv^[m] a q) fun (q : ℝ × ℝ) ↦
          4 ^ m * ↑m.factorial * axialRadialDeriv^[m] b q := sorry

theorem smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial
    (m : ℕ)
    {k : ℕ}
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (h₀ : ∀ (q : ℝ × ℝ), axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ (q : ℝ × ℝ), axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    smoothCKDirac (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b ((cliffordPolynomialRealize (2 * m + 1)) P))) =
        0 := sorry

theorem smoothCKLaplacian_iterate_smoothAxialMul_odd
    (m : ℕ)
    (k : ℕ)
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (h₀ : ∀ (q : ℝ × ℝ), axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ (q : ℝ × ℝ), axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q)
    (hE : ∀ (x : EuclideanPoint (2 * m + 1)), smoothEuler Q x = (↑k : ℝ) • Q x) :
    smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q) =
        smoothAxialMul (2 * m + 1) (fun (q : ℝ × ℝ) ↦ 4 ^ (k + m) * (↑(k + m).factorial : ℝ) * axialRadialDeriv^[k + m] a q)
          (fun (q : ℝ × ℝ) ↦ 4 ^ (k + m) * (↑(k + m).factorial : ℝ) * axialRadialDeriv^[k + m] b q) Q := sorry

theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial
    {U : Set (ℝ × ℝ)}
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (m : ℕ)
    (hU : IsOpen U)
    (ha : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a U)
    (hb : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b)) (axialDomain (2 * m + 1) U) := sorry

theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial
    {U : Set (ℝ × ℝ)}
    {a : ℝ × ℝ → ℝ}
    {b : ℝ × ℝ → ℝ}
    (m : ℕ)
    {k : ℕ}
    (hU : IsOpen U)
    (ha : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a U)
    (hb : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    SmoothCKMonogenicOnNhd
        (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b ((cliffordPolynomialRealize (2 * m + 1)) P)))
        (axialDomain (2 * m + 1) U) := sorry

-- Elaborated in `Axial/FueterSceHolomorphic.lean`, this found `NormedCommRing ℂ` through
-- `NormedField.toNormedCommRing`; this file's imports would find `CommCStarAlgebra ℂ`'s.
section
attribute [local instance high] NormedField.toNormedCommRing

theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic
    (m : ℕ)
    {f : ℂ → ℂ}
    {D : Set ℂ}
    (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
        (axialDomain (2 * m + 1) (holDomain D)) := sorry

end

theorem cliffordOfFun_injective
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f)
    (hg : CliffordSmooth g)
    (h : cliffordOfFun f = cliffordOfFun g) :
    f = g := sorry

theorem distributionalDirac_cliffordOfFun
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) :
    (distributionalDirac n) (cliffordOfFun f) = cliffordOfFun (smoothDirac f) := sorry

theorem smoothMonogenic_iff_distributionalMonogenic
    {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) :
    SmoothMonogenic f ↔ DistributionalMonogenic (cliffordOfFun f) := sorry

theorem locallyIntegrable_cliffordCoordinates_cauchyKernel
    {n : ℕ} :
    MeasureTheory.LocallyIntegrable (cliffordCoordinates (cauchyKernel n)) := sorry

theorem distributionalDirac_cliffordOfFun_fundamentalSolution
    {n : ℕ}
    (hn : 0 < n) :
    (distributionalDirac n) (cliffordOfFun (fundamentalSolution n)) = cliffordDelta n := sorry

theorem distributionalRightDirac_cliffordOfFun_fundamentalSolution
    {n : ℕ}
    (hn : 0 < n) :
    (distributionalRightDirac n) (cliffordOfFun (fundamentalSolution n)) = cliffordDelta n := sorry

end CliffordAnalysis.Comparator
