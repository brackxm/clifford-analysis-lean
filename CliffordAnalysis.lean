/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Algebra.InternalDirectSum
import CliffordAnalysis.Algebra.MatrixSkolemNoether
import CliffordAnalysis.Algebra.NoncommutativePowerSum
import CliffordAnalysis.Algebra.PderivSurjective
import CliffordAnalysis.Algebra.Frame
import CliffordAnalysis.Analysis.Auxiliary
import CliffordAnalysis.Analysis.PoissonKernel
import CliffordAnalysis.Analysis.MaximumPrinciple
import CliffordAnalysis.Analysis.HarmonicConstructions
import CliffordAnalysis.Analysis.NewtonianPotential
import CliffordAnalysis.Analysis.ParametricSmooth
import CliffordAnalysis.Analysis.TaylorPolynomial
import CliffordAnalysis.Analysis.DiagonalOperator
import CliffordAnalysis.Operators.Monogenic
import CliffordAnalysis.Operators.Dirac
import CliffordAnalysis.Operators.DiracSquare
import CliffordAnalysis.Euclidean.DiracSquare
import CliffordAnalysis.Euclidean.MonomialProduct
import CliffordAnalysis.Euclidean.Centre
import CliffordAnalysis.Euclidean.Ideals
import CliffordAnalysis.Euclidean.Grade
import CliffordAnalysis.Euclidean.NonUniversal
import CliffordAnalysis.Euclidean.Quaternion
import CliffordAnalysis.Euclidean.QuaternionMatrix
import CliffordAnalysis.Euclidean.QuaternionTensor
import CliffordAnalysis.Euclidean.DimensionalReduction
import CliffordAnalysis.Euclidean.RealMatrix
import CliffordAnalysis.Euclidean.MatrixTable
import CliffordAnalysis.Euclidean.ComplexClifford
import CliffordAnalysis.Euclidean.WeylSpinor
import CliffordAnalysis.Euclidean.OddSpinor
import CliffordAnalysis.Euclidean.OddSpinorEquivalence
import CliffordAnalysis.Euclidean.FockHermitian
import CliffordAnalysis.Euclidean.ComplexStructure
import CliffordAnalysis.Euclidean.FockSpace
import CliffordAnalysis.Euclidean.PureSpinor
import CliffordAnalysis.Euclidean.Periodicity
import CliffordAnalysis.Euclidean.BivectorLie
import CliffordAnalysis.Euclidean.InnerOuter
import CliffordAnalysis.Euclidean.OuterProduct
import CliffordAnalysis.Euclidean.MajoranaSpinor
import CliffordAnalysis.Euclidean.VectorAlgebraThree
import CliffordAnalysis.Euclidean.Basis
import CliffordAnalysis.Euclidean.Dirac
import CliffordAnalysis.Euclidean.Frame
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
import CliffordAnalysis.Polynomial.DiracSymbol
import CliffordAnalysis.Polynomial.SpinAction
import CliffordAnalysis.Polynomial.Projection
import CliffordAnalysis.Polynomial.ProjectionFormula
import CliffordAnalysis.Polynomial.ProjectionStructure
import CliffordAnalysis.Polynomial.ProjectionFischer
import CliffordAnalysis.Polynomial.MonogenicDimension
import CliffordAnalysis.Polynomial.BasisConstruction
import CliffordAnalysis.Polynomial.FischerDirectSum
import CliffordAnalysis.Polynomial.Almansi
import CliffordAnalysis.Polynomial.PolymonogenicFischer
import CliffordAnalysis.Polynomial.PseudoMonogenicFischer
import CliffordAnalysis.Polynomial.CliffordHStar
import CliffordAnalysis.Polynomial.CliffordFunctionals
import CliffordAnalysis.Polynomial.CliffordModuleDuals
import CliffordAnalysis.Polynomial.QuadraticSpaceRealDual
import CliffordAnalysis.Polynomial.CliffordHilbertModule
import CliffordAnalysis.Polynomial.CliffordProjectionOperator
import CliffordAnalysis.Polynomial.CliffordMeasures
import CliffordAnalysis.Polynomial.CliffordRieszRepresentation
import CliffordAnalysis.Polynomial.HarmonicDimension
import CliffordAnalysis.Polynomial.RightModule
import CliffordAnalysis.Polynomial.RightDirac
import CliffordAnalysis.Polynomial.RightFischerDirectSum
import CliffordAnalysis.Polynomial.TwoSided
import CliffordAnalysis.Polynomial.PositionPowerDirac
import CliffordAnalysis.Polynomial.CliffordHermite
import CliffordAnalysis.Polynomial.CliffordGegenbauer
import CliffordAnalysis.Polynomial.GegenbauerHermiteLimit
import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
import CliffordAnalysis.Polynomial.Angular
import CliffordAnalysis.Polynomial.AngularSpectrum
import CliffordAnalysis.Polynomial.Polyaxial
import CliffordAnalysis.Polynomial.PolyaxialLaurent
import CliffordAnalysis.Polynomial.SeparatelyMonogenic
import CliffordAnalysis.Polynomial.SeparatelyMonogenicJacobi
import CliffordAnalysis.Polynomial.FischerInner
import CliffordAnalysis.Polynomial.FischerScalarPart
import CliffordAnalysis.Polynomial.PolyaxialFischer
import CliffordAnalysis.Polynomial.HarmonicScalarPart
import CliffordAnalysis.Polynomial.FischerRadialOrthogonal
import CliffordAnalysis.Polynomial.FischerRadialDirectSum
import CliffordAnalysis.Polynomial.Basic
import CliffordAnalysis.Polynomial.Derivative
import CliffordAnalysis.Polynomial.Dirac
import CliffordAnalysis.Polynomial.FischerClassical
import CliffordAnalysis.Polynomial.FischerClassicalUnique
import CliffordAnalysis.Polynomial.FischerFull
import CliffordAnalysis.Polynomial.FischerHarmonic
import CliffordAnalysis.Polynomial.FischerHarmonicUnique
import CliffordAnalysis.Polynomial.FischerMonogenic
import CliffordAnalysis.Polynomial.FischerPositionPower
import CliffordAnalysis.Polynomial.HarmonicDirectness
import CliffordAnalysis.Polynomial.HarmonicProjection
import CliffordAnalysis.Polynomial.HarmonicSplitting
import CliffordAnalysis.Polynomial.Homogeneous
import CliffordAnalysis.Polynomial.Laplacian
import CliffordAnalysis.Polynomial.Position
import CliffordAnalysis.Polynomial.RadiusPower
import CliffordAnalysis.Polynomial.RadiusSquared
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
import CliffordAnalysis.CK.ProductLeibniz
import CliffordAnalysis.CK.Primitive
import CliffordAnalysis.CK.Algebra
import CliffordAnalysis.CK.RepeatedProduct
import CliffordAnalysis.CK.ProductExpansion
import CliffordAnalysis.CK.Symmetrized
import CliffordAnalysis.CK.SymmetrizedGeneral
import CliffordAnalysis.CK.RightModule
import CliffordAnalysis.CK.RightEquivalence
import CliffordAnalysis.CK.FueterExpansion
import CliffordAnalysis.CK.FueterRightBasis
import CliffordAnalysis.CK.FueterClassical
import CliffordAnalysis.CK.GeneratingFunction
import CliffordAnalysis.CK.PlaneWave
import CliffordAnalysis.CK.HarmonicScalarPart
import CliffordAnalysis.CK.PositionPowerExtension
import CliffordAnalysis.CK.Gegenbauer
import CliffordAnalysis.CK.GegenbauerClassical
import CliffordAnalysis.CK.FueterSce
import CliffordAnalysis.CK.Sommen
import CliffordAnalysis.Axial.Realization
import CliffordAnalysis.Axial.RealizationIntertwining
import CliffordAnalysis.Axial.RieszPotentialIntegral
import CliffordAnalysis.Axial.CKPlaneWaveIntegral
import CliffordAnalysis.Axial.AppellPolynomial
import CliffordAnalysis.Axial.AppellPrinted
import CliffordAnalysis.Axial.AppellPochhammer
import CliffordAnalysis.Axial.AppellPlaneWave
import CliffordAnalysis.Axial.CKFischerOrthogonality
import CliffordAnalysis.CK.ConjugateHarmonic
import CliffordAnalysis.CK.UniqueInverses
import CliffordAnalysis.CK.ConjugatePotential
import CliffordAnalysis.CK.RieszSystem
import CliffordAnalysis.CK.ParavectorExtension
import CliffordAnalysis.CK.RieszBasis
import CliffordAnalysis.CK.SolidHarmonicLift
import CliffordAnalysis.CK.RieszPotential
import CliffordAnalysis.CK.RieszPotentialClosedForm
import CliffordAnalysis.CK.QuaternionicFueterBasis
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
import CliffordAnalysis.Smooth.HermiteOrthogonality
import CliffordAnalysis.Smooth.GaussianDensity
import CliffordAnalysis.Smooth.Euler
import CliffordAnalysis.Smooth.ScaleInvariantHarmonic
import CliffordAnalysis.Smooth.SeparatelyMonogenic
import CliffordAnalysis.Smooth.SeparatelyMonogenicPlanar
import CliffordAnalysis.Axial.Basic
import CliffordAnalysis.Axial.FueterSce
import CliffordAnalysis.Axial.Sommen
import CliffordAnalysis.Axial.AxialExponential
import CliffordAnalysis.Axial.VectorPowerEigen
import CliffordAnalysis.Axial.EigenExpansion
import CliffordAnalysis.Axial.FueterSceLocal
import CliffordAnalysis.Axial.Domain
import CliffordAnalysis.Axial.FueterSceSlice
import CliffordAnalysis.Axial.FueterSceHolomorphic
import CliffordAnalysis.Axial.SpecialOrthogonal
import CliffordAnalysis.Distribution.Basic
import CliffordAnalysis.Distribution.Families
import CliffordAnalysis.Distribution.Dirac
import CliffordAnalysis.Distribution.RightDirac
import CliffordAnalysis.Distribution.FundamentalSolution
import CliffordAnalysis.Spherical.Restriction
import CliffordAnalysis.Spherical.Harmonics
import CliffordAnalysis.Spherical.HomogeneousMonogenic
import CliffordAnalysis.Spherical.OuterMonogenic
import CliffordAnalysis.Spherical.SphericalTransform
import CliffordAnalysis.Spherical.Kelvin
import CliffordAnalysis.Spherical.OuterHarmonic
import CliffordAnalysis.Spherical.Polar
import CliffordAnalysis.Spherical.DiracSpherical
import CliffordAnalysis.Spherical.CauchyKernelSingularity
import CliffordAnalysis.Spherical.SphereIntegral
import CliffordAnalysis.Spherical.RadialIntegrability
import CliffordAnalysis.Spherical.HermiteNorm
import CliffordAnalysis.Spherical.Completeness
import CliffordAnalysis.Spherical.Orthogonality
import CliffordAnalysis.Spherical.PolyaxialOrthogonality
import CliffordAnalysis.Spherical.PolyaxialLaurentConverse
import CliffordAnalysis.Spherical.PolyaxialCompleteness
import CliffordAnalysis.Spherical.PolyaxialProjection
import CliffordAnalysis.Spherical.PolyaxialHilbertSum
import CliffordAnalysis.Spherical.ToroidalLaurent
import CliffordAnalysis.Spherical.SeparatelyMonogenicBasis
import CliffordAnalysis.Spherical.Rotation
import CliffordAnalysis.Spherical.SpinKernel
import CliffordAnalysis.Spherical.SpinSurjective
import CliffordAnalysis.Spherical.PinSurjective
import CliffordAnalysis.Spherical.PinQuotient
import CliffordAnalysis.Spherical.PureSpinorOrbit
import CliffordAnalysis.Spherical.CliffordGroup
import CliffordAnalysis.Spherical.CliffordGroupQuotient
import CliffordAnalysis.Spherical.KustaanheimoStiefel
import CliffordAnalysis.Spherical.QuaternionSU2
import CliffordAnalysis.Spherical.PinThree
import CliffordAnalysis.Spherical.SpinFour
import CliffordAnalysis.Spherical.SpinFive
import CliffordAnalysis.Spherical.QuaternionRotation
import CliffordAnalysis.Spherical.SpinThree
import CliffordAnalysis.Spherical.InvariantPolynomial
import CliffordAnalysis.Spherical.SpinInvariantPolynomial
import CliffordAnalysis.Spherical.BallDivergence
import CliffordAnalysis.Spherical.HilbertSum
import CliffordAnalysis.Spherical.SurfaceFischer
import CliffordAnalysis.Spherical.HilbertSumActions
import CliffordAnalysis.Spherical.OmegaMultiplication
import CliffordAnalysis.Spherical.Zonal
import CliffordAnalysis.Spherical.Poisson
import CliffordAnalysis.Harmonic.PoissonHarmonic
import CliffordAnalysis.Harmonic.PoissonRepresentation
import CliffordAnalysis.Harmonic.MonogenicMeanValue
import CliffordAnalysis.Harmonic.RemovableSingularity
import CliffordAnalysis.Harmonic.HarmonicConvergence
import CliffordAnalysis.Spherical.Irreducibility
import CliffordAnalysis.Harmonic.Liouville
import CliffordAnalysis.Harmonic.Harnack
import CliffordAnalysis.Harmonic.HarmonicRegularity
import CliffordAnalysis.Harmonic.Morera
import CliffordAnalysis.Harmonic.Painleve
import CliffordAnalysis.Harmonic.SphereUniqueness
import CliffordAnalysis.Harmonic.SeparatelyMonogenicCauchy
import CliffordAnalysis.Harmonic.CauchyBox
import CliffordAnalysis.Harmonic.CauchyBall
import CliffordAnalysis.Harmonic.CauchyMeanValue
import CliffordAnalysis.Harmonic.BallGegenbauerAdjoint
import CliffordAnalysis.Harmonic.MeanValueConverse
import CliffordAnalysis.Harmonic.DirichletBall
import CliffordAnalysis.Harmonic.DerivativeConvergence
import CliffordAnalysis.Harmonic.InteriorEstimates
import CliffordAnalysis.Harmonic.HarnackPrinciple
import CliffordAnalysis.Harmonic.Analyticity
import CliffordAnalysis.Harmonic.MaximumModulus
import CliffordAnalysis.Harmonic.Reflection
import CliffordAnalysis.Harmonic.MonogenicSingularity
import CliffordAnalysis.Harmonic.UniqueContinuation
import CliffordAnalysis.CKSmooth.Harmonic
import CliffordAnalysis.CKSmooth.Identification
import CliffordAnalysis.CKSmooth.Classical
import CliffordAnalysis.Harmonic.LocalL1Convergence
import CliffordAnalysis.Harmonic.MonogenicSpace
import CliffordAnalysis.Harmonic.WeightedAlmansi
import CliffordAnalysis.Harmonic.AngularAdjoint
import CliffordAnalysis.Harmonic.RieszSymbol
import CliffordAnalysis.Harmonic.StarLikeAlmansi
import CliffordAnalysis.Harmonic.HarmonicMonogenicSplit
import CliffordAnalysis.Harmonic.MonogenicMontel
import CliffordAnalysis.Harmonic.MonogenicFrechet
import CliffordAnalysis.Harmonic.MonogenicModule
import CliffordAnalysis.Harmonic.MonogenicSchwartz
import CliffordAnalysis.Harmonic.MonogenicTaylor
import CliffordAnalysis.Harmonic.SphericalExpansion
import CliffordAnalysis.Harmonic.MittagLeffler
import CliffordAnalysis.Harmonic.Meromorphic
import CliffordAnalysis.Harmonic.CauchyTransform
import CliffordAnalysis.Harmonic.AnalyticFunctionals
import CliffordAnalysis.Harmonic.AnalyticFunctionalsBidual
import CliffordAnalysis.Harmonic.AnalyticFunctionalsCauchy
import CliffordAnalysis.Harmonic.AnalyticFunctionalsDerivatives
import CliffordAnalysis.Harmonic.AnalyticFunctionalsMeasure
import CliffordAnalysis.Harmonic.AnalyticFunctionalsSphere
import CliffordAnalysis.Harmonic.AnalyticFunctionalsSurjective
import CliffordAnalysis.Harmonic.RungeAnnihilator
import CliffordAnalysis.Harmonic.RegularAtInfinity
import CliffordAnalysis.Harmonic.AsymptoticExtension
import CliffordAnalysis.Harmonic.DiracSolvability
import CliffordAnalysis.Harmonic.ExteriorDecomposition
import CliffordAnalysis.Harmonic.LaurentKernel
import CliffordAnalysis.Harmonic.SphericalMonogenicSeries
import CliffordAnalysis.Harmonic.SphericalTransformIntegral
import CliffordAnalysis.Harmonic.SphericalKernelPotential
import CliffordAnalysis.CKSmooth.Taylor
import CliffordAnalysis.CKSmooth.TaylorSpatial
import CliffordAnalysis.Harmonic.OuterExpansion
import CliffordAnalysis.Hardy.Boundary
import CliffordAnalysis.Hardy.SphericalTransformSeries
import CliffordAnalysis.Hardy.SphericalTransformDirac
import CliffordAnalysis.Hardy.SphericalKernelGegenbauer
import CliffordAnalysis.Hardy.SphericalKernelFueter
import CliffordAnalysis.Hardy.LaurentSplitting
import CliffordAnalysis.Hardy.SphericalTransformAdjoint
import CliffordAnalysis.Hardy.SphericalTransformDoubleAdjoint
import CliffordAnalysis.Hardy.SphericalTransformNormal
import CliffordAnalysis.Hardy.SphereTrace
import CliffordAnalysis.Hardy.GenPowerExpansion
import CliffordAnalysis.Hardy.LaurentAnnulus
import CliffordAnalysis.Hardy.PuncturedLaurent
import CliffordAnalysis.Hardy.PuncturedLaurentGrowth
import CliffordAnalysis.Hardy.LaurentAnnulusBounds
import CliffordAnalysis.Hardy.SphereFluxPairing
import CliffordAnalysis.Hardy.LaurentSingularPoints
import CliffordAnalysis.Hardy.LeftMeromorphic
import CliffordAnalysis.Hardy.Cauchy
import CliffordAnalysis.Hardy.InnerOuterOrthogonality
import CliffordAnalysis.Hardy.TraceBound
import CliffordAnalysis.Hardy.TracePairing
import CliffordAnalysis.Bergman.Kernel
import CliffordAnalysis.Bergman.Space
import CliffordAnalysis.Bergman.Taylor
import CliffordAnalysis.Bergman.Density
import CliffordAnalysis.Bergman.HilbertSum
import CliffordAnalysis.Bergman.Reproducing
import CliffordAnalysis.Bergman.Evaluation
import CliffordAnalysis.Bergman.Domain
import CliffordAnalysis.Hardy.Evaluation
import CliffordAnalysis.Hardy.RadialMeans
import CliffordAnalysis.Hardy.RadialMeansPairing
import CliffordAnalysis.Hardy.RadialMeansCompleteness
import CliffordAnalysis.Hardy.RadialMeansHarmonic
import CliffordAnalysis.Hardy.RadialMeansHarmonicCompleteness
import CliffordAnalysis.Hardy.LaurentKernelEstimate
import CliffordAnalysis.Hardy.LaurentExpKernelEstimate
import CliffordAnalysis.Hardy.LaurentExpKernelEquations
import CliffordAnalysis.Hardy.LaurentExpKernelUniqueness
import CliffordAnalysis.Hardy.FourierBorelTransform
import CliffordAnalysis.Hardy.FourierBorelGrowth
import CliffordAnalysis.Hardy.FourierBorelCoefficients
import CliffordAnalysis.Hardy.FourierBorelConverse
import CliffordAnalysis.Hardy.FourierBorelAnnulus
import CliffordAnalysis.Hardy.Runge
import CliffordAnalysis.Hardy.AnalyticFunctionalsZero
import CliffordAnalysis.Hardy.OuterBasis
import CliffordAnalysis.Hardy.OuterTermFlux
import CliffordAnalysis.Hardy.CauchyKernelTerms
import CliffordAnalysis.Hardy.InnerFlux
import CliffordAnalysis.Hardy.CauchyKernelPartialHarmonic
import CliffordAnalysis.Hardy.TaylorCoefficientFlux
import CliffordAnalysis.Hardy.HartogsRosenthal
import CliffordAnalysis.Hardy.DiracSolvabilityOpen
import CliffordAnalysis.Hardy.MittagLefflerCover
import CliffordAnalysis.Hardy.CKPrimitive
import CliffordAnalysis.Hardy.BoundaryValuePrimitives
import CliffordAnalysis.Hardy.GCKAppell
import CliffordAnalysis.Hardy.FueterSceGCK
import CliffordAnalysis.Hardy.GCKCauchyKernel
import CliffordAnalysis.Hardy.GCKCauchyPlaneWave
import CliffordAnalysis.Hardy.PlaneWaveGlobal
import CliffordAnalysis.Hardy.GenPowerPlaneWave
import CliffordAnalysis.Hardy.GenPowerPlaneWaveCK
import CliffordAnalysis.Hardy.GenPowerPlaneWaveLower
import CliffordAnalysis.Hardy.GenPowerPlaneWaveRecurrence
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstants
import CliffordAnalysis.Hardy.FunkHeckeIntegrable
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNeg
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNegLower
import CliffordAnalysis.Hardy.PlaneWaveBoundaryValue
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstantsNeg
import CliffordAnalysis.Hardy.PlaneWaveCauchyTypeNeg
import CliffordAnalysis.Hardy.SommenRatioNeg
import CliffordAnalysis.Hardy.GenPowerPlaneWaveGamma
import CliffordAnalysis.Hardy.PlaneWaveCauchyType
import CliffordAnalysis.Hardy.GenPowerPlaneWaveInteger
import CliffordAnalysis.Hardy.CliffordFourier
import CliffordAnalysis.Hardy.CliffordFourierInversion
import CliffordAnalysis.Hardy.CliffordFourierCalculus
import CliffordAnalysis.Hardy.CliffordFourierDecay
import CliffordAnalysis.Hardy.CliffordFourierGrowth
import CliffordAnalysis.Hardy.CliffordExpExpansion
import CliffordAnalysis.Hardy.CliffordFourierIterated
import CliffordAnalysis.Hardy.CliffordFourierInverse
import CliffordAnalysis.Hardy.CliffordFourierPaleyWiener
import CliffordAnalysis.Hardy.CliffordFourierRightInverse
import CliffordAnalysis.Hardy.CliffordFourierSchwartz
import CliffordAnalysis.Hardy.CliffordFourierSchwartzAutomorphism
import CliffordAnalysis.Hardy.CliffordFourierSchwartzContinuity
import CliffordAnalysis.Hardy.SmoothFunctionSeminorms
import CliffordAnalysis.Hardy.CliffordFourierRight
import CliffordAnalysis.Hardy.CliffordFourierSlotSchwartz
import CliffordAnalysis.Hardy.CliffordFourierPaleyWienerExistence
import CliffordAnalysis.Hardy.CliffordLaplace
import CliffordAnalysis.Hardy.ElementaryFunctionsComplements
import CliffordAnalysis.Hardy.LaplaceOrientation
import CliffordAnalysis.Hardy.CliffordLaplaceEstimates
import CliffordAnalysis.Hardy.CliffordLaplaceConverse
import CliffordAnalysis.Hardy.CliffordLaplaceConverseSchwartz
import CliffordAnalysis.Hardy.CliffordLaplaceBoundaryValues
import CliffordAnalysis.Hardy.CliffordLaplaceSplitConverse
import CliffordAnalysis.Hardy.CliffordLaplaceModules
import CliffordAnalysis.Hardy.CauchyTransform
import CliffordAnalysis.Hardy.CauchyTransformBoundaryValues
import CliffordAnalysis.Hardy.CauchyTransformCharacterization
import CliffordAnalysis.Hardy.CauchyTransformJump
import CliffordAnalysis.Hardy.RadonTransform
import CliffordAnalysis.Hardy.RadonTransformDomains
import CliffordAnalysis.Hardy.FueterSceNegativePower
import CliffordAnalysis.Hardy.CKInversion
import CliffordAnalysis.Hardy.GenCauchyKernel
import CliffordAnalysis.Hardy.CauchyTypeIntegral
import CliffordAnalysis.Hardy.GenPowerKelvin
import CliffordAnalysis.Hardy.GenPowerIntegral
import CliffordAnalysis.Hardy.GenPowerIntegralInversion
import CliffordAnalysis.Hardy.GenLaurentCoefficient
import CliffordAnalysis.Hardy.GenLaurentCoefficientLimit
import CliffordAnalysis.Hardy.GenPowerContinuation
import CliffordAnalysis.Hardy.GenPowerPlaneWaveHalfSpace
import CliffordAnalysis.Hardy.GenPowerDerivative
import CliffordAnalysis.Hardy.GCKKelvin
import CliffordAnalysis.Hardy.FueterScePositivePower
import CliffordAnalysis.Hardy.FueterSceQianGCK
import CliffordAnalysis.Hardy.GCKMonomialPlaneWave
import CliffordAnalysis.Hardy.FueterSceGlobal
import CliffordAnalysis.Hardy.CKSpatialPrimitive
import CliffordAnalysis.Hardy.CKNormalPrimitive
import CliffordAnalysis.Hardy.MultipleTaylor
import CliffordAnalysis.Hardy.FueterSeriesCoefficients
import CliffordAnalysis.Hardy.CauchyKernelFueterExpansion
import CliffordAnalysis.Hardy.FueterCombinationSums
import CliffordAnalysis.Hardy.MultipleLaurentUnique
import CliffordAnalysis.CKSmooth.AbelLemma
import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
import CliffordAnalysis.CKSmooth.AnalyticCKExtension
import CliffordAnalysis.CKSmooth.NormalNeighbourhood
import CliffordAnalysis.CKSmooth.PyramidCKExtension
import CliffordAnalysis.CKSmooth.CKDerivative
import CliffordAnalysis.CKSmooth.GCKAxial
import CliffordAnalysis.CKSmooth.PlaneWaveCK
import CliffordAnalysis.CKSmooth.FourierKernelCK
import CliffordAnalysis.CKSmooth.GCKAxisSeries
import CliffordAnalysis.CKSmooth.GCKBessel
import CliffordAnalysis.CKSmooth.GTFBessel
import CliffordAnalysis.CKSmooth.GCKPlaneWave
import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
import CliffordAnalysis.CKSmooth.GeneralizedTaylorFunction
import CliffordAnalysis.CKSmooth.GeneralizedPower
import CliffordAnalysis.CKSmooth.GenPowerSeries
import CliffordAnalysis.CKSmooth.GenPowerPolynomial
import CliffordAnalysis.CKSmooth.GenPowerHomogeneous
import CliffordAnalysis.Hardy.GenPowerContinuationHomogeneous
import CliffordAnalysis.Hardy.GenPowerContinuationDerivative
import CliffordAnalysis.Hardy.GenPowerContinuationKelvin
import CliffordAnalysis.Hardy.GenPowerOuterSpherical
import CliffordAnalysis.Hardy.OuterMonogenicCK
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstantsEntire
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstantsNegZeros
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNegInteger
import CliffordAnalysis.Hardy.CauchyKernelPlaneWaveNeg
import CliffordAnalysis.Hardy.PlaneWaveReflection
import CliffordAnalysis.Hardy.GenPowerIntegralContinuation
import CliffordAnalysis.Hardy.GenPowerIntegralPoles
import CliffordAnalysis.Harmonic.DiracSolvabilityGrowth
import CliffordAnalysis.Hardy.ConjugateHarmonic
import CliffordAnalysis.Bergman.Projection
import CliffordAnalysis.Bergman.Module
import CliffordAnalysis.CKSmooth.ComplexPlane
import CliffordAnalysis.CKSmooth.MonogenicSystemExamples
import CliffordAnalysis.CKSmooth.Morera
import CliffordAnalysis.CKSmooth.Painleve
import CliffordAnalysis.CKSmooth.PlaneWave
import CliffordAnalysis.CKSmooth.PlaneWaveSeries
import CliffordAnalysis.CKSmooth.PlaneWaveFunkHecke
import CliffordAnalysis.CKSmooth.ExponentialPlaneWave
import CliffordAnalysis.CKSmooth.PolyPlaneWave
import CliffordAnalysis.CKSmooth.HermiteGenerating
import CliffordAnalysis.CKSmooth.AxialUniqueness
import CliffordAnalysis.CKSmooth.AxialUniquenessDegree
import CliffordAnalysis.CKSmooth.FueterSceSlice
import CliffordAnalysis.CKSmooth.Exponential
import CliffordAnalysis.CKSmooth.PlaneWavePolySeries
import CliffordAnalysis.CKSmooth.PlaneWavePolyMultiple
import CliffordAnalysis.CKSmooth.PlaneWavePolyOptimal
import CliffordAnalysis.CKSmooth.PlaneWaveRegions
import CliffordAnalysis.CKSmooth.RadonDomainsOptimal
import CliffordAnalysis.CKSmooth.RadonOptimalCKExtension
import CliffordAnalysis.CKSmooth.RadonKernel
import CliffordAnalysis.CKSmooth.ConjExpParts
import CliffordAnalysis.CKSmooth.ElementaryMonogenic
import CliffordAnalysis.CKSmooth.GaussianCKExtension
import CliffordAnalysis.CKSmooth.Quaternionic
import CliffordAnalysis.CKSmooth.SphericalCauchyRiemann
import CliffordAnalysis.Spherical.Moments
import CliffordAnalysis.Spherical.MeanValue
import CliffordAnalysis.Spherical.ZonalCircle
import CliffordAnalysis.Spherical.Dirichlet
import CliffordAnalysis.Spherical.LaplaceBeltrami
import CliffordAnalysis.Spherical.LaplaceBeltramiSphere
import CliffordAnalysis.Spherical.SphericalDirac
import CliffordAnalysis.Spherical.LaplaceBeltramiL2
import CliffordAnalysis.Spherical.SphericalDiracL2
import CliffordAnalysis.Spherical.SphericalDiracSpectrum
import CliffordAnalysis.Spherical.Casimir
import CliffordAnalysis.Spherical.SpinGenerator
import CliffordAnalysis.Spherical.HermiteCompleteness
import CliffordAnalysis.Spherical.FunkHecke
import CliffordAnalysis.Spherical.MonogenicKernel
import CliffordAnalysis.Spherical.MonogenicIrreducibility
import CliffordAnalysis.Spherical.MonogenicInvariantSubmodule
import CliffordAnalysis.Spherical.MonogenicEquivariant
import CliffordAnalysis.Spherical.FunkHeckeContinuous
import CliffordAnalysis.Spherical.PlaneWaveIntegral
import CliffordAnalysis.Spherical.MonogenicFunkHecke
import CliffordAnalysis.Spherical.HilbertRiesz
import CliffordAnalysis.Spherical.SupBound
import CliffordAnalysis.Spherical.HilbertRieszCasimir
import CliffordAnalysis.Spherical.Antipodal
import CliffordAnalysis.Spherical.ProjectionKernel
import CliffordAnalysis.Spherical.CauchyKernel
import CliffordAnalysis.Spherical.CommutationRelations
import CliffordAnalysis.Scalar.FischerDirectSum
import CliffordAnalysis.Scalar.FischerInner
import CliffordAnalysis.Scalar.FischerOrthogonal
import CliffordAnalysis.Scalar.FischerOperator
import CliffordAnalysis.Scalar.Fischer
import CliffordAnalysis.Smooth.ScalarHarmonic
import CliffordAnalysis.Scalar.HarmonicBasis
import CliffordAnalysis.Scalar.Almansi
import CliffordAnalysis.Scalar.FischerTheorem
import CliffordAnalysis.Scalar.IsobaricFischer
import CliffordAnalysis.Scalar.PseudoHarmonicFischer
import CliffordAnalysis.Scalar.FischerPolar
import CliffordAnalysis.Scalar.FischerPolarUnique
import CliffordAnalysis.Scalar.FischerIsobaricPolar
import CliffordAnalysis.Scalar.FischerKernel
import CliffordAnalysis.Scalar.FischerPolarProduct
import CliffordAnalysis.Scalar.FischerPolarSystems
import CliffordAnalysis.Scalar.FischerKernelGram
import CliffordAnalysis.Scalar.FischerTwoRowRank
import CliffordAnalysis.Scalar.FischerTwoRowDet
import CliffordAnalysis.Scalar.FischerRelations
import CliffordAnalysis.Scalar.FischerBijection
import CliffordAnalysis.Scalar.FischerProjection
import CliffordAnalysis.Scalar.FischerIsobaricRelations
import CliffordAnalysis.Scalar.LaplacianSurjective
import CliffordAnalysis.Scalar.PlaneHarmonic
import CliffordAnalysis.Scalar.HarmonicDimension
import CliffordAnalysis.Gegenbauer.Basic
import CliffordAnalysis.Gegenbauer.Orthogonality
import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
import CliffordAnalysis.Gegenbauer.Completeness
import CliffordAnalysis.Gegenbauer.Rodrigues
import CliffordAnalysis.Gegenbauer.GeneratingFunction
import CliffordAnalysis.Ball.CliffordGegenbauerCompleteness
import CliffordAnalysis.Ball.HarmonicOrthonormal
import CliffordAnalysis.Ball.HarmonicOrthonormalBasis
import CliffordAnalysis.Ball.CliffordGegenbauerRodrigues
import CliffordAnalysis.Ball.CliffordGegenbauerOperator
import CliffordAnalysis.Ball.CliffordHermiteOperator
import CliffordAnalysis.IndependentProofs.Polarization.FueterPowerSum
import CliffordAnalysis.IndependentProofs.Polarization.FueterPairPrelude
import CliffordAnalysis.IndependentProofs.Polarization.FueterPairContexts
import CliffordAnalysis.IndependentProofs.Polarization.FueterContextSwapMembership
import CliffordAnalysis.IndependentProofs.Polarization.FueterContextMultiplicity
import CliffordAnalysis.IndependentProofs.Polarization.FueterContextRelabel
import CliffordAnalysis.IndependentProofs.Polarization.FueterPermutationReindex
import CliffordAnalysis.IndependentProofs.Polarization.InclusionExclusion
import CliffordAnalysis.IndependentProofs.Polarization.DiracExpansion
import CliffordAnalysis.IndependentProofs.Polarization.Monogenicity
import CliffordAnalysis.IndependentProofs.FueterSceFromSmooth
import CliffordAnalysis.IndependentProofs.GegenbauerValueAtOne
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
import CliffordAnalysis.Examples.FueterSce
import CliffordAnalysis.Examples.Sommen
import CliffordAnalysis.Examples.HermiteNorm
import CliffordAnalysis.Examples.HilbertModule
import CliffordAnalysis.Examples.CliffordGegenbauer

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

Second proofs sit in `IndependentProofs/`, which nothing else imports.  Two further proofs that
the symmetrized Fueter sum is monogenic — a fact `CK/SymmetrizedGeneral.lean` proves by
antisymmetry — occupy `IndependentProofs/Polarization/`: one by positional polarization, on the
ordered noncommutative expansion of a power of a finite sum over *words* (the Clifford-free
`Algebra/NoncommutativePowerSum.lean`) and an alternating superset cancellation
(`IndependentProofs/Polarization/InclusionExclusion.lean`); one by pair contexts identified with
the Dirac image (`IndependentProofs/Polarization/DiracExpansion.lean`).  None of the three
modules imports another.  Only the terminal statement is restated, under a name recording its
route; the identification `V_α = CK(x^α)` and its corollaries are not duplicated.
`IndependentProofs/FueterSceFromSmooth.lean` proves the polynomial Fueter–Sce and Sommen
theorems a second time, from the smooth ones.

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
they generate, and proves `<p,q> = (p(d)q)(0)`.  `Scalar/FischerTheorem.lean` makes `p ↦ p(d)` adjoint to
multiplication by `p` and proves Fischer's theorem: for `p ≠ 0` homogeneous, every polynomial is
uniquely `p q + h` with `p(d)h = 0`, the scalar Fischer splitting being the case `p = |x|^2`.  `Polynomial/FischerInner.lean` then builds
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
`Polynomial/Almansi.lean` reads that decomposition through `D(x^{t+1}M) = -κ(t+1) x^t M` to get
Almansi's theorem for the Dirac operator: `D^m f = 0` exactly when `f = ∑_{j<m} x^j g_j` with
every `g_j` monogenic, uniquely, i.e. `ker D^m = ⨁_{j<m} x^j · ker D`; `Scalar/Almansi.lean` does
the same for the Laplacian, `ker Δ^m = ⨁_{j<m} |x|^{2j} · ker Δ`.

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
For `n = 1` the converse fails, and a witness is proved.  `Spherical/Kelvin.lean` does the harmonic
side: `Δ(|x|^a h) = |x|^a Δh + a(a + n − 2 + 2k)|x|^{a−2} h` for `h` homogeneous of real degree
`k`, so the *outer spherical harmonics* `|x|^{2−n−2k} h_k` are harmonic off the origin, with the
dimension of `H_k` for `n ≥ 1`; and the Kelvin transform `K[u](x) = |x|^{2−n} u(x/|x|²)`, an
involution with `Δ(K u) = |x|⁻⁴ K(Δu)` in every dimension, preserves harmonicity on open sets off
the origin and satisfies `I* f = (x/|x|²) K[f]`.  `Spherical/Polar.lean` puts mathlib's
surface measure on that sphere, with its area `2π^{n/2}/Γ(n/2)`, and proves polar integration
on `ℝⁿ`, `∫ f = ∫₀^∞ r^{n−1} ∫_{S^{n−1}} f(rω) dσ(ω) dr`, with the factorization of a homogeneous
function against a radial weight.  `Spherical/SphereIntegral.lean` integrates Clifford-valued
functions against that measure, defines the `L²(σ)` pairings `∫ f̄ g dσ` and `∫ [f̄ g]₀ dσ` (the
real one positive definite on continuous functions), and shows that the Gaussian inner product
of homogeneous polynomials of degrees `k`, `l` is `2^{(n+k+l)/2−1} Γ((n+k+l)/2)` times their
sphere pairing; `Spherical/HermiteNorm.lean` reads the Clifford–Hermite norm recursion through it:
`⟨H_s M, H_s M⟩ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a) ∫ M̄ M dσ` for `M ∈ M⁺(k)`, `a = k + n/2`.
`Spherical/RadialIntegrability.lean` adds the ball-restricted radial integrability criterion
and the local integrability of `|x|^s` for `s > −n`, and the fundamental solution below is built
on it and on polar integration.  `Spherical/Completeness.lean` proves completeness: by
Stone–Weierstrass and the Fischer decomposition with `|x|² = 1` on the sphere, finite sums of
spherical harmonics are dense in `C(S^{n−1})` and in `L²(σ)`, and finite sums of spherical
monogenics `M_k` and their position images `ω M_k` are dense in the Clifford-valued
(coordinatewise) `C(S^{n−1})` and `L²(σ)`, for every `n`.  `Spherical/Orthogonality.lean` reads
Gaussian orthogonality through the bridge: spherical monogenics, Clifford-valued spherical
harmonics and classical real spherical harmonics of different degrees are orthogonal in
`L²(S^{n−1})`, and so are the two pieces `M_k` and `x M_{k−1}` of `H_k`; with completeness,
`L²(S^{n−1}) = ⨁̂ H_k` as a Hilbert sum.  `Spherical/Rotation.lean` proves `σ` invariant under
`O(n)` and lets `O(n)` act on polynomials by `p ↦ p ∘ A⁻¹`, preserving each `H_k` since `Δ`
commutes with orthogonal changes of variables, and on `L²(σ)` unitarily, preserving each
`H_k`; the `Spin` action `s f(s̄ x s)` preserves `M_k` and is unitary for the sphere pairings.
`Spherical/HilbertSum.lean` draws the consequences of the Hilbert sum: Parseval and the unique
expansion `f = ∑ S(k) f` in `L²(σ)`; the Clifford-valued `L²(σ; Cl_{0,n})` with the Euclidean
coordinate norm, whose inner product is `∫ [f̄ g]₀ dσ`, as the Hilbert sums `⨁̂ (M_k ⊕ ω M_k)` and
`⨁̂ (M_k ⊕ ω M_{k−1})`, with Parseval for the monogenic projections; and, through
`I* f(ω) = ω f(ω)` on the sphere, `ω M_k` as the restrictions of the outer spherical monogenics
for `n ≥ 2`.  `Spherical/Zonal.lean` builds the reproducing kernel `Z_k(ω, η)` of `H_k`
(`∑ⱼ Yⱼ(ω) Yⱼ(η)` for any orthonormal basis, `∫ Z_k(ω, η) f(η) dσ(η) = (S(k) f)(ω)`, rotation
invariant, `Z_k(ω, ω) = dim H_k / σ(S^{n−1})`), proves that it depends only on `⟨ω, η⟩`, and for
`n ≥ 3` the addition theorem `Z_k(ω, η) = (2k + n − 2)/((n − 2) σ(S^{n−1})) C_k^{(n−2)/2}(⟨ω, η⟩)`
(Chebyshev for `n = 2`), through the Gegenbauer differential equation;
`Spherical/ZonalCircle.lean` proves the uniqueness of the zonal harmonic `T_k(⟨ω, ξ⟩)` on `S¹`.
`Spherical/FunkHecke.lean` proves the Funk–Hecke formula `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`
for continuous `F` and `Y ∈ H_k`, every `n`, the expansion `F(⟨ω, η⟩) = ∑ λ_k(F) Z_k(ω, η)` for
polynomial `F`, and, for `n ≥ 3` (Chebyshev for `n = 2`), `λ_k(F)` as a sphere integral against
`C_k^μ(⟨ω, η⟩)` and, for polynomial `F`, as
`σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt` through the pushforward of `σ`
under `ω ↦ ⟨ω, η⟩`.
`Spherical/FunkHeckeContinuous.lean` extends the pushforward to continuous functions by
Weierstrass and proves it as an identity of measures: for `n ≥ 2` the image of `σ` under
`ω ↦ ⟨ω, η⟩` is `σ(S^{n−2}) (1 − t²)^{(n−3)/2} dt` on `[−1, 1]`; hence the one-variable form of
`λ_k(F)` for every `F` continuous on `[−1, 1]`.
`Spherical/Moments.lean` integrates polynomials over the sphere: the moments
`∫ ω^α dσ = 2 ∏ Γ((αᵢ+1)/2) / Γ((|α|+n)/2)` (all `αᵢ` even; `0` otherwise), from Gaussian integrals
computed by Fubini and by polar coordinates; the mean-value property `∫ h(rω) dσ = σ(S^{n−1}) h(0)`
for real, Clifford-valued harmonic and monogenic polynomials; and Pizzetti's formula
`∫ p dσ = σ(S^{n−1}) ∑ Δʲp(0) / (2ʲ j! n(n+2)⋯(n+2j−2))`.  `Spherical/MeanValue.lean` translates:
`∫ h(c + rω) dσ(ω) = σ(S^{n−1}) h(c)` at every centre, and `∫_{B(c,r)} h = vol B(c, r) · h(c)` over
Euclidean balls by polar coordinates, for real, Clifford-valued harmonic and monogenic polynomials.
`Spherical/Dirichlet.lean` solves the Dirichlet problem for harmonic polynomials on the unit ball:
restriction to `S^{n−1}` is a linear isomorphism from the harmonic polynomials onto the
restrictions of all polynomials (`0 < n`), the solution has degree at most that of the data and
its degree-`k` component is the degree-`k` harmonic Fischer part of the data; and a real harmonic
polynomial attains its maximum and minimum over the closed ball on the sphere.
`Spherical/HilbertSumActions.lean` lets `Spin` and `O(n)` act unitarily on `L²(σ; Cl_{0,n})`,
`Spin` commuting with `P(k)` and `Q(k)`; proves the Clifford-valued Parseval identity; and shows
that on restricted polynomials the projections are the polynomial Fischer pieces, so that
`P(k) = (k + m − 1 − Γ)/(2k + m − 1) S(k)` there.  `Spherical/OmegaMultiplication.lean` builds
multiplication by `ω` as a unitary operator `Ω` of `L²(σ; Cl_{0,n})`, with `Ω² = −1`, exchanging
`M_k` and `ω M_k`, so that `Q(k) = −Ω P(k) Ω`.  `Spherical/LaplaceBeltrami.lean` defines the
Laplace–Beltrami operator on real and Clifford-valued polynomials by `|x|² Δ = E(E + n − 2) + Δ_S`,
proves `Δ_S = ((n − 2) − Γ) Γ` from the operator relations, and shows `Δ_S` commutes with `|x|²`,
`E` and `O(n)`, is diagonal in the scalar Fischer decomposition with eigenvalue `−k(k + n − 2)` on
`|x|^{2j} H_k`, and so makes the spherical harmonics of degree `k` eigenfunctions after
restriction.  `Spherical/LaplaceBeltramiSphere.lean` shows that `(Δ_S p)|_S` depends only on
`p|_S`, so `Δ_S` is a linear operator on the restrictions of polynomials to `S^{n−1}`; there it has
eigenvalue `−k(k + n − 2)` on the spherical harmonics of degree `k`, whose restrictions are for
`n ≥ 2` exactly its eigenspaces, commutes with `O(n)`, and is symmetric and nonpositive for the
sphere pairing.  `Spherical/LaplaceBeltramiL2.lean` and `Spherical/SphericalDiracL2.lean` make
both self-adjoint operators on `L²(σ)` and `L²(σ; Cl_{0,n})`, diagonal along the Hilbert sums and
the closures of their restrictions to polynomials, through the diagonal operators of
`Analysis/DiagonalOperator.lean`; `Spherical/Casimir.lean` has the Casimir operators
`C_B(H) = ∑_{i<j} L_{ij}² = Δ_S` and `C_B(L) = Δ_S + Γ − n(n − 1)/8`, self-adjoint on `L²`.

`Gegenbauer/Basic.lean` defines the one-variable Gegenbauer polynomials `C_k^μ`, which mathlib
lacks, by their three-term recurrence for every real `μ`, and proves the explicit sum, the degree
and leading coefficient, the parity, `d/dt C_{k+1}^μ = 2μ C_k^{μ+1}` and the Gegenbauer
differential equation; `CK/GegenbauerClassical.lean` identifies them with the explicit sum through
which `CK/Gegenbauer.lean` writes `CK(x^s P_k)`.  `Gegenbauer/Orthogonality.lean` proves,
for `μ > −1/2`, their orthogonality on `[−1, 1]` for the weight `(1 − t²)^{μ − 1/2}` and, for
`μ ≠ 0`, the closed-form norms `2^{1−2μ} π Γ(k + 2μ)/((k + μ) Γ(μ)² k!)`.
`Polynomial/CliffordGegenbauer.lean` defines the Clifford–Gegenbauer polynomials of [DSS92,
III.1.1] algebraically, `C^α_{s+1}(f) = D_α C^{α+1}_s(f)` with `D_α = −2(α + 1) x + (1 + x²) ∂`,
and proves, for `M ∈ M⁺(k)`, their closed form as polynomials in `x` times `M` with coefficients
depending on `n + 2k` only (the dimension shift), and `∂ C^α_{s+1}(M) = K_α(s + 1) C^{α+1}_s(M)`.
`Ball/CliffordGegenbauerOrthogonality.lean` puts the weight `(1 − |x|²)^α`, `α > −1`, on the
unit ball: the pairing of homogeneous polynomials is `(1/2) B((n + k + l)/2, α + 1)` times their
sphere pairing, `D_α` is adjoint to `∂` for all polynomials — with no divergence theorem, through
the Gaussian pairing — and the `C^α_s(M_k)` are orthogonal, with closed-form norms.
`Gegenbauer/Completeness.lean` proves that the one-variable `C_k^μ` are complete: for
`μ > −1/2`, `μ ≠ 0`, the normalized `C_k^μ` form a Hilbert basis of
`L²([−1, 1], (1 − t²)^{μ − 1/2} dt)`, by Weierstrass and the density of continuous functions;
and `C_k^{1/2}(t)` is mathlib's shifted Legendre polynomial at `(1 − t)/2`.
`Gegenbauer/Rodrigues.lean` proves Rodrigues' formula
`(−2)^k (μ + 1/2)_k k! (1 − t²)^{μ−1/2} C_k^μ(t) = (2μ)_k d^k/dt^k (1 − t²)^{k+μ−1/2}` on
`(−1, 1)` for every real `μ`, divided out wherever `(μ + 1/2)_k ≠ 0`; its polynomial form for
`μ = m + 1/2`, Legendre's `P_k = (2^k k!)⁻¹ d^k/dt^k (t² − 1)^k` and the Chebyshev case
`d^k/dt^k (1 − t²)^{k−1/2} = (−2)^k (1/2)_k (1 − t²)^{−1/2} T_k`; `d^j/dt^j C_{k+j}^μ = 2^j (μ)_j
C_k^{μ+j}`; and the Rodrigues and derivative formulas of [BDS82, 11.1.2].
`Ball/CliffordGegenbauerCompleteness.lean` builds `L²(B(1); (1 − |x|²)^α; Cl_{0,n})` as a Hilbert
space, whose inner product on polynomials is the scalar part of the ball pairing, proves the
polynomials dense in it and, by the Fischer decomposition and the triangular closed form, that the
`C^α_s(M_k)` span them; so for `0 < n`, `α > −1` the spaces `C^α_s(M_k)` form a Hilbert sum
[DSS92, III.1.1.5, Theorem 1].

`CK/ConjugateHarmonic.lean` shows that `D` is onto the Clifford polynomials for `0 < n`, gives
monogenic and harmonic `x₀`-primitives, and so makes every harmonic polynomial on `ℝ^{n+1}`,
`n ≥ 1`, the scalar part of a monogenic *paravector-valued* polynomial `D̄h`.

`CK/FueterSce.lean` proves Sce's form of Fueter's theorem for the powers `(x₀ + x)^k`: for odd
`n = 2m + 1`, `Δ_{n+1}^m (x₀ + x)^k` is CK-monogenic, by Sce's radial recursion carried out on the
coefficient arrays of the axial monomials `x₀^a x^b`; `Examples/FueterSce.lean` shows
`Δ(x₀ + x)^3 ≠ 0` for `n = 3`.  `CK/Sommen.lean` proves Sommen's generalization [Som00,
Theorem 1]: for `P_k` homogeneous monogenic of degree `k`, `Δ_{n+1}^{k+m} [(x₀ + x)^j P_k]` is
CK-monogenic, since on the arrays of `x₀^a x^b P_k` the Laplacian is the axial one of dimension
`n + 2k`; in closed form it is a nonzero multiple of `CK(x^s P_k)`, and
`Examples/Sommen.lean` exhibits a nonzero instance with `k = 1`, `n = 3`.
`Axial/Basic.lean` begins the analytic form: on `ℝ × ℝⁿ` it defines the smooth operators
`∂₀ ± D` and `Δ_{n+1}`, and the axial functions `a(x₀, |x|²) + x b(x₀, |x|²)`, smooth across the
axis whenever `a` and `b` are, on which the operators act by explicit formulas in `a`, `b` and
their partial derivatives; `Axial/Realization.lean` checks the formulas for `∂₀ + D` and
`Δ_{n+1}` against the index shifts of `CK/FueterSce.lean` on the axial monomials.
`Axial/FueterSce.lean` proves the analytic Fueter–Sce theorem on them [DDG23, Theorem 3.2]: for
odd `n = 2m + 1` and smooth `a`, `b` with `a(x₀, r²) + i r b(x₀, r²)` holomorphic in `x₀ + ir`,
`Δ_{n+1}^m (a(x₀, |x|²) + x b(x₀, |x|²))` is monogenic on all of `ℝ^{n+1}`, and equals
`4^m m! (∂_s^m a + x ∂_s^m b)`, by Sce's recursion run on the coefficient pair: `∂_s` raises the
weight of an axial Cauchy–Riemann system by two, and weight `n` is monogenicity.
`Axial/Sommen.lean` carries a right factor along: for `Q` smooth monogenic with
`E Q = k Q`, the operators act on `(a + x b) Q` as on axial functions in dimension `n + 2k`, so
`Δ_{n+1}^{k+m} [(a + x b) P_k]` is monogenic and equals `4^{k+m} (k+m)! (∂_s^{k+m} a +
x ∂_s^{k+m} b) P_k` — Sommen's theorem [Som00, Theorem 1] for smooth axial data.
`Axial/FueterSceLocal.lean` proves both theorems on the axially symmetric open sets
`{(x₀, x) : (x₀, |x|²) ∈ U}`, for `a`, `b` smooth on the open set `U` with the Cauchy–Riemann
equations on `U` only, with local monogenicity in `ℝ^{n+1}` (`SmoothCKMonogenicOnNhd`) defined
as `Smooth/Local.lean` defines it in `ℝⁿ`.  `Axial/Domain.lean` shows that these sets are
exactly the open sets invariant under `O(n)` acting on `x` — `O(n)` is transitive on spheres —
and restates both theorems on every such set; `Axial/SpecialOrthogonal.lean` shows that
`SO(n)` suffices for `n ≠ 1`, and not for `n = 1`.
`Axial/RealizationIntertwining.lean` connects the two sides on all of `ℝ^{n+1}`: the realization
of every CK polynomial is smooth, carries `∂₀`, `D`, `∂₀ ± D` and `Δ_{n+1}` to their smooth
counterparts, and is injective, so smooth monogenicity of the realization is CK-monogenicity;
realizing `(x₀ + x)^k` as the axial function of the holomorphic `z^k`, the polynomial Fueter–Sce
and Sommen theorems follow again from the smooth ones.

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
boundary, since both sides are CK extensions.  `CK/PlaneWave.lean` proves plane-wave spanning
[Som88]: the powers `<t,x>^d` span the real homogeneous polynomials of degree `d` (by duality and
`MvPolynomial.funext`, with the Fischer identity `<p, <t,x>^d> = d! p(t)`), so the directional
Fueter powers `(<t,x> - x_0 e_t)^d` span the degree-`d` CK-monogenics over the right Clifford
action, finitely many directions sufficing.

`CK/ConjugatePotential.lean` constructs conjugate harmonics [BDS02, Theorem 1]: for `n ≥ 1` every
`Cl_{0,n}`-valued harmonic polynomial `U` in the `n + 1` CK variables is `∂₀H` for a harmonic `H`,
and `V = −D̲H` solves the generalized Cauchy–Riemann system `∂₀V + D̲U = 0`, `D̲V + ∂₀U = 0`, so
`U + V = D̄H` is monogenic; it rests on `Scalar/LaplacianSurjective.lean`, the Laplacian being onto
on real polynomials in `n ≥ 1` variables.  `CK/RieszSystem.lean` proves Riesz's observation that a
paravector-valued `f₀ + ∑ eⱼfⱼ` is monogenic exactly when `(f₀, −f₁, …, −fₙ)` solves the Riesz
system `div = 0`, `curl = 0` [Del07, (1.4)], and that `D̄` is a linear isomorphism from the solid
harmonics of degree `k + 1` onto the paravector-valued homogeneous monogenics of degree `k`
[Del07, Lemma 2.1].

`Distribution/` is the first step beyond the smooth theory: Clifford-valued distributions built
on mathlib's `Distribution`, the distributional Dirac operator, left and right, and the theorem
that each agrees with the smooth one on smooth functions.  `Distribution/FundamentalSolution.lean`
proves that the Cauchy kernel is a fundamental solution: `E(x) = −x / (σ(S^{n−1}) |x|ⁿ)` is
locally integrable and `D E = E D = δ` for `n ≥ 1` [DSS92, II.0.2.2, (3)–(4)], by regularizing
the kernel rather than by a divergence theorem.

In both the abstract and polynomial settings, monogenic vectors are harmonic.
-/
