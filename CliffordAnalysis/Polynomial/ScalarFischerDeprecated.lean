/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.Almansi
public import ClassicalAnalysis.PolynomialFischer.FischerBijection
public import ClassicalAnalysis.PolynomialFischer.FischerIsobaricRelations
public import ClassicalAnalysis.PolynomialFischer.FischerKernelGram
public import ClassicalAnalysis.PolynomialFischer.FischerPolarProduct
public import ClassicalAnalysis.PolynomialFischer.FischerPolarSystems
public import ClassicalAnalysis.PolynomialFischer.FischerTwoRowDet
public import ClassicalAnalysis.PolynomialFischer.HarmonicBasis
public import ClassicalAnalysis.PolynomialFischer.HeckeFourier
public import ClassicalAnalysis.PolynomialFischer.LaplacianSurjective
public import ClassicalAnalysis.PolynomialFischer.PlaneHarmonic
public import ClassicalAnalysis.PolynomialFischer.PseudoHarmonicFischer

/-!
# Deprecated names of the scalar Fischer theory

The real-polynomial Fischer theory, `CliffordAnalysis/Scalar/` until 2026-12-02, is
`ClassicalAnalysis/PolynomialFischer/`, its declarations in the namespace `ClassicalAnalysis` (D26),
together with the scalar homogeneous pieces and their monomial bases (`ScalarHomogeneousPolynomial`,
`HomogeneousExponent`, `scalarHomogeneousMonomialBasis`, from `Polynomial/Homogeneous.lean` and
`Polynomial/HomogeneousBasis.lean`) and the harmonic projection coefficients
(`harmonicProjectionCoefficient`, `harmonicProjectionDenominator`, from
`Polynomial/HarmonicProjection.lean`).  The names of release 0.3.1 are kept here as deprecated
aliases for one release.  No module of the library imports this one, only the root `CliffordAnalysis`:
inside `namespace CliffordAnalysis` an alias would take precedence over the `open ClassicalAnalysis`
name it points to.
-/

@[expose] public section

namespace CliffordAnalysis

@[deprecated ClassicalAnalysis.fischerInner_fischerRelationA (since := "2026-12-02")]
alias fischerInner_fischerRelationA := ClassicalAnalysis.fischerInner_fischerRelationA

@[deprecated ClassicalAnalysis.scalarLaplacian_iterate_eq_zero_iff_exists_almansi (since := "2026-12-02")]
alias scalarLaplacian_iterate_eq_zero_iff_exists_almansi := ClassicalAnalysis.scalarLaplacian_iterate_eq_zero_iff_exists_almansi

@[deprecated ClassicalAnalysis.scalarRadiusSq_pow_mul_mem_range_scalarLaplacian (since := "2026-12-02")]
alias scalarRadiusSq_pow_mul_mem_range_scalarLaplacian := ClassicalAnalysis.scalarRadiusSq_pow_mul_mem_range_scalarLaplacian

@[deprecated ClassicalAnalysis.finiteDimensional_twoRowXSchar (since := "2026-12-02")]
alias finiteDimensional_twoRowXSchar := ClassicalAnalysis.finiteDimensional_twoRowXSchar

@[deprecated ClassicalAnalysis.existsUnique_decomposition_fischerRelationA (since := "2026-12-02")]
alias existsUnique_decomposition_fischerRelationA := ClassicalAnalysis.existsUnique_decomposition_fischerRelationA

@[deprecated ClassicalAnalysis.pseudoScaling_ne_zero (since := "2026-12-02")]
alias pseudoScaling_ne_zero := ClassicalAnalysis.pseudoScaling_ne_zero

@[deprecated ClassicalAnalysis.twoRowSpecRight_add (since := "2026-12-02")]
alias twoRowSpecRight_add := ClassicalAnalysis.twoRowSpecRight_add

@[deprecated ClassicalAnalysis.continuous_polyGauss (since := "2026-12-02")]
alias continuous_polyGauss := ClassicalAnalysis.continuous_polyGauss

@[deprecated ClassicalAnalysis.exists_fischerOperator_eq_of_isHomogeneous (since := "2026-12-02")]
alias exists_fischerOperator_eq_of_isHomogeneous := ClassicalAnalysis.exists_fischerOperator_eq_of_isHomogeneous

@[deprecated ClassicalAnalysis.kernelOp (since := "2026-12-02")]
alias kernelOp := ClassicalAnalysis.kernelOp

@[deprecated ClassicalAnalysis.planeRe_succ (since := "2026-12-02")]
alias planeRe_succ := ClassicalAnalysis.planeRe_succ

@[deprecated ClassicalAnalysis.finrank_span_eq_iSup_rank_evalMatrix (since := "2026-12-02")]
alias finrank_span_eq_iSup_rank_evalMatrix := ClassicalAnalysis.finrank_span_eq_iSup_rank_evalMatrix

@[deprecated ClassicalAnalysis.eval_eq_fischerInner_unitKernel (since := "2026-12-02")]
alias eval_eq_fischerInner_unitKernel := ClassicalAnalysis.eval_eq_fischerInner_unitKernel

@[deprecated ClassicalAnalysis.twoRowXiSchar (since := "2026-12-02")]
alias twoRowXiSchar := ClassicalAnalysis.twoRowXiSchar

@[deprecated ClassicalAnalysis.coeff_fischerOperator (since := "2026-12-02")]
alias coeff_fischerOperator := ClassicalAnalysis.coeff_fischerOperator

@[deprecated ClassicalAnalysis.twoRowRank_lt_iff_det_twoRowDetMatrix (since := "2026-12-02")]
alias twoRowRank_lt_iff_det_twoRowDetMatrix := ClassicalAnalysis.twoRowRank_lt_iff_det_twoRowDetMatrix

@[deprecated ClassicalAnalysis.integrable_norm_pow_mul_polyGauss (since := "2026-12-02")]
alias integrable_norm_pow_mul_polyGauss := ClassicalAnalysis.integrable_norm_pow_mul_polyGauss

@[deprecated ClassicalAnalysis.systemPolarSymbol_isFischerReciprocal (since := "2026-12-02")]
alias systemPolarSymbol_isFischerReciprocal := ClassicalAnalysis.systemPolarSymbol_isFischerReciprocal

@[deprecated ClassicalAnalysis.twoRowXiSchar_twoRowRep_le (since := "2026-12-02")]
alias twoRowXiSchar_twoRowRep_le := ClassicalAnalysis.twoRowXiSchar_twoRowRep_le

@[deprecated ClassicalAnalysis.scalarFischerAssembly_injective (since := "2026-12-02")]
alias scalarFischerAssembly_injective := ClassicalAnalysis.scalarFischerAssembly_injective

@[deprecated ClassicalAnalysis.scalarAlmansi_eq_zero (since := "2026-12-02")]
alias scalarAlmansi_eq_zero := ClassicalAnalysis.scalarAlmansi_eq_zero

@[deprecated ClassicalAnalysis.polarWeights (since := "2026-12-02")]
alias polarWeights := ClassicalAnalysis.polarWeights

@[deprecated ClassicalAnalysis.derivationAlgebra (since := "2026-12-02")]
alias derivationAlgebra := ClassicalAnalysis.derivationAlgebra

@[deprecated ClassicalAnalysis.systemOpB_extraSum (since := "2026-12-02")]
alias systemOpB_extraSum := ClassicalAnalysis.systemOpB_extraSum

@[deprecated ClassicalAnalysis.eval_aeval_X_add_C (since := "2026-12-02")]
alias eval_aeval_X_add_C := ClassicalAnalysis.eval_aeval_X_add_C

@[deprecated ClassicalAnalysis.eval_planePow (since := "2026-12-02")]
alias eval_planePow := ClassicalAnalysis.eval_planePow

@[deprecated ClassicalAnalysis.aeval_mem_of_mapsTo (since := "2026-12-02")]
alias aeval_mem_of_mapsTo := ClassicalAnalysis.aeval_mem_of_mapsTo

@[deprecated ClassicalAnalysis.pseudoHarmonic_decomposition_unique (since := "2026-12-02")]
alias pseudoHarmonic_decomposition_unique := ClassicalAnalysis.pseudoHarmonic_decomposition_unique

@[deprecated ClassicalAnalysis.weightLeSubmodule (since := "2026-12-02")]
alias weightLeSubmodule := ClassicalAnalysis.weightLeSubmodule

@[deprecated ClassicalAnalysis.list_prod_polarOperator_ne_zero (since := "2026-12-02")]
alias list_prod_polarOperator_ne_zero := ClassicalAnalysis.list_prod_polarOperator_ne_zero

@[deprecated ClassicalAnalysis.aeval_fischerNormalOperator_add_eq (since := "2026-12-02")]
alias aeval_fischerNormalOperator_add_eq := ClassicalAnalysis.aeval_fischerNormalOperator_add_eq

@[deprecated ClassicalAnalysis.fischerBijectionMap_injective (since := "2026-12-02")]
alias fischerBijectionMap_injective := ClassicalAnalysis.fischerBijectionMap_injective

@[deprecated ClassicalAnalysis.idealOpA (since := "2026-12-02")]
alias idealOpA := ClassicalAnalysis.idealOpA

@[deprecated ClassicalAnalysis.fischerOperator_monomial_monomial (since := "2026-12-02")]
alias fischerOperator_monomial_monomial := ClassicalAnalysis.fischerOperator_monomial_monomial

@[deprecated ClassicalAnalysis.systemMatrix (since := "2026-12-02")]
alias systemMatrix := ClassicalAnalysis.systemMatrix

@[deprecated ClassicalAnalysis.twoRowXiSchar_twoRowRep (since := "2026-12-02")]
alias twoRowXiSchar_twoRowRep := ClassicalAnalysis.twoRowXiSchar_twoRowRep

@[deprecated ClassicalAnalysis.aeval_apply_of_comp_eq (since := "2026-12-02")]
alias aeval_apply_of_comp_eq := ClassicalAnalysis.aeval_apply_of_comp_eq

@[deprecated ClassicalAnalysis.scalarAlmansi_unique (since := "2026-12-02")]
alias scalarAlmansi_unique := ClassicalAnalysis.scalarAlmansi_unique

@[deprecated ClassicalAnalysis.pderiv_diagonalScaling (since := "2026-12-02")]
alias pderiv_diagonalScaling := ClassicalAnalysis.pderiv_diagonalScaling

@[deprecated ClassicalAnalysis.ne_zero_of_polarOperator_eq_mul (since := "2026-12-02")]
alias ne_zero_of_polarOperator_eq_mul := ClassicalAnalysis.ne_zero_of_polarOperator_eq_mul

@[deprecated ClassicalAnalysis.coeff_derivationPow (since := "2026-12-02")]
alias coeff_derivationPow := ClassicalAnalysis.coeff_derivationPow

@[deprecated ClassicalAnalysis.scalarLaplacian_eq_polyLaplacian (since := "2026-12-02")]
alias scalarLaplacian_eq_polyLaplacian := ClassicalAnalysis.scalarLaplacian_eq_polyLaplacian

@[deprecated ClassicalAnalysis.polarLeft_swap (since := "2026-12-02")]
alias polarLeft_swap := ClassicalAnalysis.polarLeft_swap

@[deprecated ClassicalAnalysis.scalarFischerAssembly_surjective (since := "2026-12-02")]
alias scalarFischerAssembly_surjective := ClassicalAnalysis.scalarFischerAssembly_surjective

@[deprecated ClassicalAnalysis.systemSchar_le_weightedHomogeneousSubmodule (since := "2026-12-02")]
alias systemSchar_le_weightedHomogeneousSubmodule := ClassicalAnalysis.systemSchar_le_weightedHomogeneousSubmodule

@[deprecated ClassicalAnalysis.twoRowSpecLeft_fischerRelationKernel (since := "2026-12-02")]
alias twoRowSpecLeft_fischerRelationKernel := ClassicalAnalysis.twoRowSpecLeft_fischerRelationKernel

@[deprecated ClassicalAnalysis.isobaricFischerGram (since := "2026-12-02")]
alias isobaricFischerGram := ClassicalAnalysis.isobaricFischerGram

@[deprecated ClassicalAnalysis.homogeneousExponentFinite (since := "2026-12-02")]
alias homogeneousExponentFinite := ClassicalAnalysis.homogeneousExponentFinite

@[deprecated ClassicalAnalysis.finsetMonomialMap (since := "2026-12-02")]
alias finsetMonomialMap := ClassicalAnalysis.finsetMonomialMap

@[deprecated ClassicalAnalysis.IsFischerReciprocal (since := "2026-12-02")]
alias IsFischerReciprocal := ClassicalAnalysis.IsFischerReciprocal

@[deprecated ClassicalAnalysis.lamIdx (since := "2026-12-02")]
alias lamIdx := ClassicalAnalysis.lamIdx

@[deprecated ClassicalAnalysis.scalarHarmonicFischerComponent (since := "2026-12-02")]
alias scalarHarmonicFischerComponent := ClassicalAnalysis.scalarHarmonicFischerComponent

@[deprecated ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self_of_mem (since := "2026-12-02")]
alias exists_polynomial_fischerNormalOperator_eq_self_of_mem := ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self_of_mem

@[deprecated ClassicalAnalysis.signedForm_isHomogeneous (since := "2026-12-02")]
alias signedForm_isHomogeneous := ClassicalAnalysis.signedForm_isHomogeneous

@[deprecated ClassicalAnalysis.polyEval_smul (since := "2026-12-02")]
alias polyEval_smul := ClassicalAnalysis.polyEval_smul

@[deprecated ClassicalAnalysis.twoRowXSchar (since := "2026-12-02")]
alias twoRowXSchar := ClassicalAnalysis.twoRowXSchar

@[deprecated ClassicalAnalysis.eq_sum_fischerOperator_aeval_divX_of_system (since := "2026-12-02")]
alias eq_sum_fischerOperator_aeval_divX_of_system := ClassicalAnalysis.eq_sum_fischerOperator_aeval_divX_of_system

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule_one_eq_bot (since := "2026-12-02")]
alias scalarHarmonicSubmodule_one_eq_bot := ClassicalAnalysis.scalarHarmonicSubmodule_one_eq_bot

@[deprecated ClassicalAnalysis.scalarLaplacian_planeRe (since := "2026-12-02")]
alias scalarLaplacian_planeRe := ClassicalAnalysis.scalarLaplacian_planeRe

@[deprecated ClassicalAnalysis.aeval_C_comp (since := "2026-12-02")]
alias aeval_C_comp := ClassicalAnalysis.aeval_C_comp

@[deprecated ClassicalAnalysis.exists_fischerNormalOperator_eq (since := "2026-12-02")]
alias exists_fischerNormalOperator_eq := ClassicalAnalysis.exists_fischerNormalOperator_eq

@[deprecated ClassicalAnalysis.lamIdx_injective (since := "2026-12-02")]
alias lamIdx_injective := ClassicalAnalysis.lamIdx_injective

@[deprecated ClassicalAnalysis.polarOperator_eq_kernelOp (since := "2026-12-02")]
alias polarOperator_eq_kernelOp := ClassicalAnalysis.polarOperator_eq_kernelOp

@[deprecated ClassicalAnalysis.finrank_span_range_finsetMonomialMap (since := "2026-12-02")]
alias finrank_span_range_finsetMonomialMap := ClassicalAnalysis.finrank_span_range_finsetMonomialMap

@[deprecated ClassicalAnalysis.fourierPolyGauss_of_harmonic (since := "2026-12-02")]
alias fourierPolyGauss_of_harmonic := ClassicalAnalysis.fourierPolyGauss_of_harmonic

@[deprecated ClassicalAnalysis.minWeight_le (since := "2026-12-02")]
alias minWeight_le := ClassicalAnalysis.minWeight_le

@[deprecated ClassicalAnalysis.radialHarmonicPiece_le (since := "2026-12-02")]
alias radialHarmonicPiece_le := ClassicalAnalysis.radialHarmonicPiece_le

@[deprecated ClassicalAnalysis.twoRowRight_eq_polarRight (since := "2026-12-02")]
alias twoRowRight_eq_polarRight := ClassicalAnalysis.twoRowRight_eq_polarRight

@[deprecated ClassicalAnalysis.polarRight_apply (since := "2026-12-02")]
alias polarRight_apply := ClassicalAnalysis.polarRight_apply

@[deprecated ClassicalAnalysis.integrable_norm_mul_ofReal_polyGauss (since := "2026-12-02")]
alias integrable_norm_mul_ofReal_polyGauss := ClassicalAnalysis.integrable_norm_mul_ofReal_polyGauss

@[deprecated ClassicalAnalysis.pseudoScaling_sq (since := "2026-12-02")]
alias pseudoScaling_sq := ClassicalAnalysis.pseudoScaling_sq

@[deprecated ClassicalAnalysis.rank_evalMatrix_le (since := "2026-12-02")]
alias rank_evalMatrix_le := ClassicalAnalysis.rank_evalMatrix_le

@[deprecated ClassicalAnalysis.eval_polarCoeffPoly (since := "2026-12-02")]
alias eval_polarCoeffPoly := ClassicalAnalysis.eval_polarCoeffPoly

@[deprecated ClassicalAnalysis.twoRowRight (since := "2026-12-02")]
alias twoRowRight := ClassicalAnalysis.twoRowRight

@[deprecated ClassicalAnalysis.fischerOperator_mul (since := "2026-12-02")]
alias fischerOperator_mul := ClassicalAnalysis.fischerOperator_mul

@[deprecated ClassicalAnalysis.diagonalScaling_injective (since := "2026-12-02")]
alias diagonalScaling_injective := ClassicalAnalysis.diagonalScaling_injective

@[deprecated ClassicalAnalysis.planePow (since := "2026-12-02")]
alias planePow := ClassicalAnalysis.planePow

@[deprecated ClassicalAnalysis.map_starRingEnd_real (since := "2026-12-02")]
alias map_starRingEnd_real := ClassicalAnalysis.map_starRingEnd_real

@[deprecated ClassicalAnalysis.fischer_decomposition_forms_unique (since := "2026-12-02")]
alias fischer_decomposition_forms_unique := ClassicalAnalysis.fischer_decomposition_forms_unique

@[deprecated ClassicalAnalysis.aeval_eq_sum_twoRowMatrix (since := "2026-12-02")]
alias aeval_eq_sum_twoRowMatrix := ClassicalAnalysis.aeval_eq_sum_twoRowMatrix

@[deprecated ClassicalAnalysis.twoRowLeft_eq_polarLeft (since := "2026-12-02")]
alias twoRowLeft_eq_polarLeft := ClassicalAnalysis.twoRowLeft_eq_polarLeft

@[deprecated ClassicalAnalysis.kernelOp_add (since := "2026-12-02")]
alias kernelOp_add := ClassicalAnalysis.kernelOp_add

@[deprecated ClassicalAnalysis.planeRe_mem_scalarHarmonicSubmodule (since := "2026-12-02")]
alias planeRe_mem_scalarHarmonicSubmodule := ClassicalAnalysis.planeRe_mem_scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.pderiv_planePow (since := "2026-12-02")]
alias pderiv_planePow := ClassicalAnalysis.pderiv_planePow

@[deprecated ClassicalAnalysis.castAdd_ne_natAdd (since := "2026-12-02")]
alias castAdd_ne_natAdd := ClassicalAnalysis.castAdd_ne_natAdd

@[deprecated ClassicalAnalysis.twoRowSpecRight_fischerDetKernel (since := "2026-12-02")]
alias twoRowSpecRight_fischerDetKernel := ClassicalAnalysis.twoRowSpecRight_fischerDetKernel

@[deprecated ClassicalAnalysis.range_fischerRelationB (since := "2026-12-02")]
alias range_fischerRelationB := ClassicalAnalysis.range_fischerRelationB

@[deprecated ClassicalAnalysis.polarOperator_transpose_eq_kernelOp (since := "2026-12-02")]
alias polarOperator_transpose_eq_kernelOp := ClassicalAnalysis.polarOperator_transpose_eq_kernelOp

@[deprecated ClassicalAnalysis.pderivEnd_apply (since := "2026-12-02")]
alias pderivEnd_apply := ClassicalAnalysis.pderivEnd_apply

@[deprecated ClassicalAnalysis.fischerInner_smul_left (since := "2026-12-02")]
alias fischerInner_smul_left := ClassicalAnalysis.fischerInner_smul_left

@[deprecated ClassicalAnalysis.homogeneousExponentRemoveSq (since := "2026-12-02")]
alias homogeneousExponentRemoveSq := ClassicalAnalysis.homogeneousExponentRemoveSq

@[deprecated ClassicalAnalysis.polarOperator_idealPolarSymbol_transpose_extraSum (since := "2026-12-02")]
alias polarOperator_idealPolarSymbol_transpose_extraSum := ClassicalAnalysis.polarOperator_idealPolarSymbol_transpose_extraSum

@[deprecated ClassicalAnalysis.fischerInner_monomial_one (since := "2026-12-02")]
alias fischerInner_monomial_one := ClassicalAnalysis.fischerInner_monomial_one

@[deprecated ClassicalAnalysis.fischerOperator_twoRowSpecLeft_eq_C (since := "2026-12-02")]
alias fischerOperator_twoRowSpecLeft_eq_C := ClassicalAnalysis.fischerOperator_twoRowSpecLeft_eq_C

@[deprecated ClassicalAnalysis.polarOperator_mul_X_inl (since := "2026-12-02")]
alias polarOperator_mul_X_inl := ClassicalAnalysis.polarOperator_mul_X_inl

@[deprecated ClassicalAnalysis.coeff_finsetMonomialMap (since := "2026-12-02")]
alias coeff_finsetMonomialMap := ClassicalAnalysis.coeff_finsetMonomialMap

@[deprecated ClassicalAnalysis.fderiv_fourier_polyGauss_single (since := "2026-12-02")]
alias fderiv_fourier_polyGauss_single := ClassicalAnalysis.fderiv_fourier_polyGauss_single

@[deprecated ClassicalAnalysis.HomogeneousExponent (since := "2026-12-02")]
alias HomogeneousExponent := ClassicalAnalysis.HomogeneousExponent

@[deprecated ClassicalAnalysis.fischerRelationKernel (since := "2026-12-02")]
alias fischerRelationKernel := ClassicalAnalysis.fischerRelationKernel

@[deprecated ClassicalAnalysis.finrank_twoRowXSchar_eq_finrank_twoRowXiSchar (since := "2026-12-02")]
alias finrank_twoRowXSchar_eq_finrank_twoRowXiSchar := ClassicalAnalysis.finrank_twoRowXSchar_eq_finrank_twoRowXiSchar

@[deprecated ClassicalAnalysis.twoRowXSchar_twoRowRep_le (since := "2026-12-02")]
alias twoRowXSchar_twoRowRep_le := ClassicalAnalysis.twoRowXSchar_twoRowRep_le

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_fischerNormalOperator (since := "2026-12-02")]
alias isWeightedHomogeneous_fischerNormalOperator := ClassicalAnalysis.isWeightedHomogeneous_fischerNormalOperator

@[deprecated ClassicalAnalysis.kernelOp_eq_zero_iff (since := "2026-12-02")]
alias kernelOp_eq_zero_iff := ClassicalAnalysis.kernelOp_eq_zero_iff

@[deprecated ClassicalAnalysis.pseudoRadiusSq_one (since := "2026-12-02")]
alias pseudoRadiusSq_one := ClassicalAnalysis.pseudoRadiusSq_one

@[deprecated ClassicalAnalysis.polarWeights_systemWeights_comp (since := "2026-12-02")]
alias polarWeights_systemWeights_comp := ClassicalAnalysis.polarWeights_systemWeights_comp

@[deprecated ClassicalAnalysis.finiteDimensional_weightLeSubmodule (since := "2026-12-02")]
alias finiteDimensional_weightLeSubmodule := ClassicalAnalysis.finiteDimensional_weightLeSubmodule

@[deprecated ClassicalAnalysis.weight_of_mem_support_lowestComponent_mul (since := "2026-12-02")]
alias weight_of_mem_support_lowestComponent_mul := ClassicalAnalysis.weight_of_mem_support_lowestComponent_mul

@[deprecated ClassicalAnalysis.twoRowXSchar_twoRowUnitKernel_le (since := "2026-12-02")]
alias twoRowXSchar_twoRowUnitKernel_le := ClassicalAnalysis.twoRowXSchar_twoRowUnitKernel_le

@[deprecated ClassicalAnalysis.exists_natCast_eq_add_of_eval_ne_zero (since := "2026-12-02")]
alias exists_natCast_eq_add_of_eval_ne_zero := ClassicalAnalysis.exists_natCast_eq_add_of_eval_ne_zero

@[deprecated ClassicalAnalysis.twoRowRep_left_injective (since := "2026-12-02")]
alias twoRowRep_left_injective := ClassicalAnalysis.twoRowRep_left_injective

@[deprecated ClassicalAnalysis.aeval_X_add_C_ne_zero (since := "2026-12-02")]
alias aeval_X_add_C_ne_zero := ClassicalAnalysis.aeval_X_add_C_ne_zero

@[deprecated ClassicalAnalysis.derivationWeight (since := "2026-12-02")]
alias derivationWeight := ClassicalAnalysis.derivationWeight

@[deprecated ClassicalAnalysis.fischerOperator_X (since := "2026-12-02")]
alias fischerOperator_X := ClassicalAnalysis.fischerOperator_X

@[deprecated ClassicalAnalysis.radialLaplacianIterateConstant (since := "2026-12-02")]
alias radialLaplacianIterateConstant := ClassicalAnalysis.radialLaplacianIterateConstant

@[deprecated ClassicalAnalysis.fischerOperator_mul_apply (since := "2026-12-02")]
alias fischerOperator_mul_apply := ClassicalAnalysis.fischerOperator_mul_apply

@[deprecated ClassicalAnalysis.sumElim_twoRowLeft_twoRowRight (since := "2026-12-02")]
alias sumElim_twoRowLeft_twoRowRight := ClassicalAnalysis.sumElim_twoRowLeft_twoRowRight

@[deprecated ClassicalAnalysis.hasFDerivAt_polyGauss (since := "2026-12-02")]
alias hasFDerivAt_polyGauss := ClassicalAnalysis.hasFDerivAt_polyGauss

@[deprecated ClassicalAnalysis.signedForm_ne_zero (since := "2026-12-02")]
alias signedForm_ne_zero := ClassicalAnalysis.signedForm_ne_zero

@[deprecated ClassicalAnalysis.existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq (since := "2026-12-02")]
alias existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq := ClassicalAnalysis.existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq

@[deprecated ClassicalAnalysis.fischerOperator_monomial_eq_sum (since := "2026-12-02")]
alias fischerOperator_monomial_eq_sum := ClassicalAnalysis.fischerOperator_monomial_eq_sum

@[deprecated ClassicalAnalysis.mem_twoRowXiSchar_iff_exists_isWeightedHomogeneous (since := "2026-12-02")]
alias mem_twoRowXiSchar_iff_exists_isWeightedHomogeneous := ClassicalAnalysis.mem_twoRowXiSchar_iff_exists_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.exists_twoRowRep_twoRowRank (since := "2026-12-02")]
alias exists_twoRowRep_twoRowRank := ClassicalAnalysis.exists_twoRowRep_twoRowRank

@[deprecated ClassicalAnalysis.polarCoeffPoly (since := "2026-12-02")]
alias polarCoeffPoly := ClassicalAnalysis.polarCoeffPoly

@[deprecated ClassicalAnalysis.eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero (since := "2026-12-02")]
alias eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero := ClassicalAnalysis.eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero

@[deprecated ClassicalAnalysis.twoRowSpecLeft (since := "2026-12-02")]
alias twoRowSpecLeft := ClassicalAnalysis.twoRowSpecLeft

@[deprecated ClassicalAnalysis.fischerRelationA_eq_zero_iff (since := "2026-12-02")]
alias fischerRelationA_eq_zero_iff := ClassicalAnalysis.fischerRelationA_eq_zero_iff

@[deprecated ClassicalAnalysis.evalMatrix_apply (since := "2026-12-02")]
alias evalMatrix_apply := ClassicalAnalysis.evalMatrix_apply

@[deprecated ClassicalAnalysis.systemWeights_comp_castAdd (since := "2026-12-02")]
alias systemWeights_comp_castAdd := ClassicalAnalysis.systemWeights_comp_castAdd

@[deprecated ClassicalAnalysis.pderiv_pseudoRadiusSq (since := "2026-12-02")]
alias pderiv_pseudoRadiusSq := ClassicalAnalysis.pderiv_pseudoRadiusSq

@[deprecated ClassicalAnalysis.fischerRelationB_of_support_subset (since := "2026-12-02")]
alias fischerRelationB_of_support_subset := ClassicalAnalysis.fischerRelationB_of_support_subset

@[deprecated ClassicalAnalysis.exists_isWeightedHomogeneous_iff_polarOperator (since := "2026-12-02")]
alias exists_isWeightedHomogeneous_iff_polarOperator := ClassicalAnalysis.exists_isWeightedHomogeneous_iff_polarOperator

@[deprecated ClassicalAnalysis.coeff_polarOperator_monomial (since := "2026-12-02")]
alias coeff_polarOperator_monomial := ClassicalAnalysis.coeff_polarOperator_monomial

@[deprecated ClassicalAnalysis.fischerOperator_eq_C_of_weight_eq (since := "2026-12-02")]
alias fischerOperator_eq_C_of_weight_eq := ClassicalAnalysis.fischerOperator_eq_C_of_weight_eq

@[deprecated ClassicalAnalysis.polarRight_add_single_inl (since := "2026-12-02")]
alias polarRight_add_single_inl := ClassicalAnalysis.polarRight_add_single_inl

@[deprecated ClassicalAnalysis.aeval_divX_sum_fischerOperator (since := "2026-12-02")]
alias aeval_divX_sum_fischerOperator := ClassicalAnalysis.aeval_divX_sum_fischerOperator

@[deprecated ClassicalAnalysis.exists_fischer_decomposition_forms_of_isHomogeneous (since := "2026-12-02")]
alias exists_fischer_decomposition_forms_of_isHomogeneous := ClassicalAnalysis.exists_fischer_decomposition_forms_of_isHomogeneous

@[deprecated ClassicalAnalysis.polarLeft_add_single_inr (since := "2026-12-02")]
alias polarLeft_add_single_inr := ClassicalAnalysis.polarLeft_add_single_inr

@[deprecated ClassicalAnalysis.polarOperator_zero (since := "2026-12-02")]
alias polarOperator_zero := ClassicalAnalysis.polarOperator_zero

@[deprecated ClassicalAnalysis.polarOperator_sum (since := "2026-12-02")]
alias polarOperator_sum := ClassicalAnalysis.polarOperator_sum

@[deprecated ClassicalAnalysis.scalarHarmonic_scalarSquarefreeMonomial (since := "2026-12-02")]
alias scalarHarmonic_scalarSquarefreeMonomial := ClassicalAnalysis.scalarHarmonic_scalarSquarefreeMonomial

@[deprecated ClassicalAnalysis.twoRowSpecRight_sub (since := "2026-12-02")]
alias twoRowSpecRight_sub := ClassicalAnalysis.twoRowSpecRight_sub

@[deprecated ClassicalAnalysis.finsetMonomialMap_injective (since := "2026-12-02")]
alias finsetMonomialMap_injective := ClassicalAnalysis.finsetMonomialMap_injective

@[deprecated ClassicalAnalysis.isobaricIdeal_isFischerReciprocal (since := "2026-12-02")]
alias isobaricIdeal_isFischerReciprocal := ClassicalAnalysis.isobaricIdeal_isFischerReciprocal

@[deprecated ClassicalAnalysis.degreeOf_le_one_of_mem_span (since := "2026-12-02")]
alias degreeOf_le_one_of_mem_span := ClassicalAnalysis.degreeOf_le_one_of_mem_span

@[deprecated ClassicalAnalysis.fischerMultiplePiece (since := "2026-12-02")]
alias fischerMultiplePiece := ClassicalAnalysis.fischerMultiplePiece

@[deprecated ClassicalAnalysis.twoRowRank_eq_finrank_twoRowXiSchar (since := "2026-12-02")]
alias twoRowRank_eq_finrank_twoRowXiSchar := ClassicalAnalysis.twoRowRank_eq_finrank_twoRowXiSchar

@[deprecated ClassicalAnalysis.evalAtPoints (since := "2026-12-02")]
alias evalAtPoints := ClassicalAnalysis.evalAtPoints

@[deprecated ClassicalAnalysis.mem_radialHarmonicPiece (since := "2026-12-02")]
alias mem_radialHarmonicPiece := ClassicalAnalysis.mem_radialHarmonicPiece

@[deprecated ClassicalAnalysis.radialHarmonicPiece_iSupIndep (since := "2026-12-02")]
alias radialHarmonicPiece_iSupIndep := ClassicalAnalysis.radialHarmonicPiece_iSupIndep

@[deprecated ClassicalAnalysis.fischerInner_fischerNormalOperator_self (since := "2026-12-02")]
alias fischerInner_fischerNormalOperator_self := ClassicalAnalysis.fischerInner_fischerNormalOperator_self

@[deprecated ClassicalAnalysis.fderiv_polyGauss_single (since := "2026-12-02")]
alias fderiv_polyGauss_single := ClassicalAnalysis.fderiv_polyGauss_single

@[deprecated ClassicalAnalysis.scalarLaplacian_apply (since := "2026-12-02")]
alias scalarLaplacian_apply := ClassicalAnalysis.scalarLaplacian_apply

@[deprecated ClassicalAnalysis.isobaricFischerGram_bijective (since := "2026-12-02")]
alias isobaricFischerGram_bijective := ClassicalAnalysis.isobaricFischerGram_bijective

@[deprecated ClassicalAnalysis.kernelOp_finite_rank (since := "2026-12-02")]
alias kernelOp_finite_rank := ClassicalAnalysis.kernelOp_finite_rank

@[deprecated ClassicalAnalysis.kernelOp_smul (since := "2026-12-02")]
alias kernelOp_smul := ClassicalAnalysis.kernelOp_smul

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_polarMonomialOperator (since := "2026-12-02")]
alias isWeightedHomogeneous_polarMonomialOperator := ClassicalAnalysis.isWeightedHomogeneous_polarMonomialOperator

@[deprecated ClassicalAnalysis.kernelOp_twoRowUnitKernel (since := "2026-12-02")]
alias kernelOp_twoRowUnitKernel := ClassicalAnalysis.kernelOp_twoRowUnitKernel

@[deprecated ClassicalAnalysis.isobaricSystem_isFischerReciprocal (since := "2026-12-02")]
alias isobaricSystem_isFischerReciprocal := ClassicalAnalysis.isobaricSystem_isFischerReciprocal

@[deprecated ClassicalAnalysis.existsUnique_isobaric_fischer_decomposition_forms (since := "2026-12-02")]
alias existsUnique_isobaric_fischer_decomposition_forms := ClassicalAnalysis.existsUnique_isobaric_fischer_decomposition_forms

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_aeval_monomial (since := "2026-12-02")]
alias isWeightedHomogeneous_aeval_monomial := ClassicalAnalysis.isWeightedHomogeneous_aeval_monomial

@[deprecated ClassicalAnalysis.twoRowSpecRight_monomial (since := "2026-12-02")]
alias twoRowSpecRight_monomial := ClassicalAnalysis.twoRowSpecRight_monomial

@[deprecated ClassicalAnalysis.fourier_polyGauss_pderiv (since := "2026-12-02")]
alias fourier_polyGauss_pderiv := ClassicalAnalysis.fourier_polyGauss_pderiv

@[deprecated ClassicalAnalysis.eq_zero_of_forall_twoRowSpecRight (since := "2026-12-02")]
alias eq_zero_of_forall_twoRowSpecRight := ClassicalAnalysis.eq_zero_of_forall_twoRowSpecRight

@[deprecated ClassicalAnalysis.diagonalScaling_pseudoRadiusSq (since := "2026-12-02")]
alias diagonalScaling_pseudoRadiusSq := ClassicalAnalysis.diagonalScaling_pseudoRadiusSq

@[deprecated ClassicalAnalysis.polarOperator_rename (since := "2026-12-02")]
alias polarOperator_rename := ClassicalAnalysis.polarOperator_rename

@[deprecated ClassicalAnalysis.not_forall_scalarLaplacian_iterate_eq_zero_iff_printed (since := "2026-12-02")]
alias not_forall_scalarLaplacian_iterate_eq_zero_iff_printed := ClassicalAnalysis.not_forall_scalarLaplacian_iterate_eq_zero_iff_printed

@[deprecated ClassicalAnalysis.pderivEnd (since := "2026-12-02")]
alias pderivEnd := ClassicalAnalysis.pderivEnd

@[deprecated ClassicalAnalysis.forall_isWeightedHomogeneous_fischerOperator_iff_mul (since := "2026-12-02")]
alias forall_isWeightedHomogeneous_fischerOperator_iff_mul := ClassicalAnalysis.forall_isWeightedHomogeneous_fischerOperator_iff_mul

@[deprecated ClassicalAnalysis.isHomogeneous_fischerNormalOperator (since := "2026-12-02")]
alias isHomogeneous_fischerNormalOperator := ClassicalAnalysis.isHomogeneous_fischerNormalOperator

@[deprecated ClassicalAnalysis.polarOperator_monomial (since := "2026-12-02")]
alias polarOperator_monomial := ClassicalAnalysis.polarOperator_monomial

@[deprecated ClassicalAnalysis.eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one (since := "2026-12-02")]
alias eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one := ClassicalAnalysis.eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one

@[deprecated ClassicalAnalysis.apply_eq_zero_of_pow_apply_eq_zero (since := "2026-12-02")]
alias apply_eq_zero_of_pow_apply_eq_zero := ClassicalAnalysis.apply_eq_zero_of_pow_apply_eq_zero

@[deprecated ClassicalAnalysis.pseudoScaling (since := "2026-12-02")]
alias pseudoScaling := ClassicalAnalysis.pseudoScaling

@[deprecated ClassicalAnalysis.polarOperator_rename_inr (since := "2026-12-02")]
alias polarOperator_rename_inr := ClassicalAnalysis.polarOperator_rename_inr

@[deprecated ClassicalAnalysis.linearIndependent_iff_exists_det_evalMatrix_ne_zero (since := "2026-12-02")]
alias linearIndependent_iff_exists_det_evalMatrix_ne_zero := ClassicalAnalysis.linearIndependent_iff_exists_det_evalMatrix_ne_zero

@[deprecated ClassicalAnalysis.fischerWeight_pos (since := "2026-12-02")]
alias fischerWeight_pos := ClassicalAnalysis.fischerWeight_pos

@[deprecated ClassicalAnalysis.polarOperator_smul (since := "2026-12-02")]
alias polarOperator_smul := ClassicalAnalysis.polarOperator_smul

@[deprecated ClassicalAnalysis.isHomogeneous_planePow (since := "2026-12-02")]
alias isHomogeneous_planePow := ClassicalAnalysis.isHomogeneous_planePow

@[deprecated ClassicalAnalysis.scalarHarmonicFischer_reconstruction (since := "2026-12-02")]
alias scalarHarmonicFischer_reconstruction := ClassicalAnalysis.scalarHarmonicFischer_reconstruction

@[deprecated ClassicalAnalysis.eval_twoRowSpecRight (since := "2026-12-02")]
alias eval_twoRowSpecRight := ClassicalAnalysis.eval_twoRowSpecRight

@[deprecated ClassicalAnalysis.monomial_mul_polarOperator_monomial (since := "2026-12-02")]
alias monomial_mul_polarOperator_monomial := ClassicalAnalysis.monomial_mul_polarOperator_monomial

@[deprecated ClassicalAnalysis.twoRowSpecRight_twoRowUnitKernel (since := "2026-12-02")]
alias twoRowSpecRight_twoRowUnitKernel := ClassicalAnalysis.twoRowSpecRight_twoRowUnitKernel

@[deprecated ClassicalAnalysis.exists_twoRowRep_mem_left_iff (since := "2026-12-02")]
alias exists_twoRowRep_mem_left_iff := ClassicalAnalysis.exists_twoRowRep_mem_left_iff

@[deprecated ClassicalAnalysis.existsUnique_twoRowRep (since := "2026-12-02")]
alias existsUnique_twoRowRep := ClassicalAnalysis.existsUnique_twoRowRep

@[deprecated ClassicalAnalysis.scalarHarmonicBasis (since := "2026-12-02")]
alias scalarHarmonicBasis := ClassicalAnalysis.scalarHarmonicBasis

@[deprecated ClassicalAnalysis.polarOperator_transpose_mul (since := "2026-12-02")]
alias polarOperator_transpose_mul := ClassicalAnalysis.polarOperator_transpose_mul

@[deprecated ClassicalAnalysis.fischerOperator_surjective (since := "2026-12-02")]
alias fischerOperator_surjective := ClassicalAnalysis.fischerOperator_surjective

@[deprecated ClassicalAnalysis.twoRowXSchar_rename_sumComm (since := "2026-12-02")]
alias twoRowXSchar_rename_sumComm := ClassicalAnalysis.twoRowXSchar_rename_sumComm

@[deprecated ClassicalAnalysis.fischerNormalOperatorOn_apply_eq_zero (since := "2026-12-02")]
alias fischerNormalOperatorOn_apply_eq_zero := ClassicalAnalysis.fischerNormalOperatorOn_apply_eq_zero

@[deprecated ClassicalAnalysis.mul_eq_zero_of_fischerOperator_mul_eq_zero (since := "2026-12-02")]
alias mul_eq_zero_of_fischerOperator_mul_eq_zero := ClassicalAnalysis.mul_eq_zero_of_fischerOperator_mul_eq_zero

@[deprecated ClassicalAnalysis.twoRowXiSchar_rename_sumComm (since := "2026-12-02")]
alias twoRowXiSchar_rename_sumComm := ClassicalAnalysis.twoRowXiSchar_rename_sumComm

@[deprecated ClassicalAnalysis.derivationGenerator (since := "2026-12-02")]
alias derivationGenerator := ClassicalAnalysis.derivationGenerator

@[deprecated ClassicalAnalysis.clm_eq_sum_single (since := "2026-12-02")]
alias clm_eq_sum_single := ClassicalAnalysis.clm_eq_sum_single

@[deprecated ClassicalAnalysis.fischerInner_mul_eq_zero_of_fischerOperator_eq_zero (since := "2026-12-02")]
alias fischerInner_mul_eq_zero_of_fischerOperator_eq_zero := ClassicalAnalysis.fischerInner_mul_eq_zero_of_fischerOperator_eq_zero

@[deprecated ClassicalAnalysis.twoRowMatrix (since := "2026-12-02")]
alias twoRowMatrix := ClassicalAnalysis.twoRowMatrix

@[deprecated ClassicalAnalysis.fischerOperator_C (since := "2026-12-02")]
alias fischerOperator_C := ClassicalAnalysis.fischerOperator_C

@[deprecated ClassicalAnalysis.exists_reciprocal_of_finrank (since := "2026-12-02")]
alias exists_reciprocal_of_finrank := ClassicalAnalysis.exists_reciprocal_of_finrank

@[deprecated ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero (since := "2026-12-02")]
alias scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero := ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero

@[deprecated ClassicalAnalysis.kernelComp (since := "2026-12-02")]
alias kernelComp := ClassicalAnalysis.kernelComp

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule_ne_bot (since := "2026-12-02")]
alias scalarHarmonicSubmodule_ne_bot := ClassicalAnalysis.scalarHarmonicSubmodule_ne_bot

@[deprecated ClassicalAnalysis.scalarHarmonicFischer_expansion_unique (since := "2026-12-02")]
alias scalarHarmonicFischer_expansion_unique := ClassicalAnalysis.scalarHarmonicFischer_expansion_unique

@[deprecated ClassicalAnalysis.fischerInner_zero_left (since := "2026-12-02")]
alias fischerInner_zero_left := ClassicalAnalysis.fischerInner_zero_left

@[deprecated ClassicalAnalysis.planeHarmonicBasis_apply (since := "2026-12-02")]
alias planeHarmonicBasis_apply := ClassicalAnalysis.planeHarmonicBasis_apply

@[deprecated ClassicalAnalysis.exists_eval_natCast_ne_zero (since := "2026-12-02")]
alias exists_eval_natCast_ne_zero := ClassicalAnalysis.exists_eval_natCast_ne_zero

@[deprecated ClassicalAnalysis.pseudoLaplacian_one (since := "2026-12-02")]
alias pseudoLaplacian_one := ClassicalAnalysis.pseudoLaplacian_one

@[deprecated ClassicalAnalysis.polarOperator_injective (since := "2026-12-02")]
alias polarOperator_injective := ClassicalAnalysis.polarOperator_injective

@[deprecated ClassicalAnalysis.scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule (since := "2026-12-02")]
alias scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule := ClassicalAnalysis.scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.mem_fischerMultiplePiece (since := "2026-12-02")]
alias mem_fischerMultiplePiece := ClassicalAnalysis.mem_fischerMultiplePiece

@[deprecated ClassicalAnalysis.twoRowUnitKernel_mul_monomial (since := "2026-12-02")]
alias twoRowUnitKernel_mul_monomial := ClassicalAnalysis.twoRowUnitKernel_mul_monomial

@[deprecated ClassicalAnalysis.twoRowSpecRight_eq_sum (since := "2026-12-02")]
alias twoRowSpecRight_eq_sum := ClassicalAnalysis.twoRowSpecRight_eq_sum

@[deprecated ClassicalAnalysis.extraSum (since := "2026-12-02")]
alias extraSum := ClassicalAnalysis.extraSum

@[deprecated ClassicalAnalysis.pseudoLaplacian_eq_zero_of_lt (since := "2026-12-02")]
alias pseudoLaplacian_eq_zero_of_lt := ClassicalAnalysis.pseudoLaplacian_eq_zero_of_lt

@[deprecated ClassicalAnalysis.map_twoRowXSchar_kernelOp (since := "2026-12-02")]
alias map_twoRowXSchar_kernelOp := ClassicalAnalysis.map_twoRowXSchar_kernelOp

@[deprecated ClassicalAnalysis.twoRowSpecRight (since := "2026-12-02")]
alias twoRowSpecRight := ClassicalAnalysis.twoRowSpecRight

@[deprecated ClassicalAnalysis.exists_mem_forall_le_imp_eq (since := "2026-12-02")]
alias exists_mem_forall_le_imp_eq := ClassicalAnalysis.exists_mem_forall_le_imp_eq

@[deprecated ClassicalAnalysis.twoRowSpecLeft_eq_sum (since := "2026-12-02")]
alias twoRowSpecLeft_eq_sum := ClassicalAnalysis.twoRowSpecLeft_eq_sum

@[deprecated ClassicalAnalysis.fischerOperator_twoRowSpecRight_eq_C (since := "2026-12-02")]
alias fischerOperator_twoRowSpecRight_eq_C := ClassicalAnalysis.fischerOperator_twoRowSpecRight_eq_C

@[deprecated ClassicalAnalysis.fischerBijectionMap_bijective (since := "2026-12-02")]
alias fischerBijectionMap_bijective := ClassicalAnalysis.fischerBijectionMap_bijective

@[deprecated ClassicalAnalysis.fischerInner_polarOperator (since := "2026-12-02")]
alias fischerInner_polarOperator_of_kernelOp := ClassicalAnalysis.fischerInner_polarOperator

@[deprecated ClassicalAnalysis.twoRowRank (since := "2026-12-02")]
alias twoRowRank := ClassicalAnalysis.twoRowRank

@[deprecated ClassicalAnalysis.exists_polarOperator_monomial_ne_zero (since := "2026-12-02")]
alias exists_polarOperator_monomial_ne_zero := ClassicalAnalysis.exists_polarOperator_monomial_ne_zero

@[deprecated ClassicalAnalysis.fischerInner_zero_right (since := "2026-12-02")]
alias fischerInner_zero_right := ClassicalAnalysis.fischerInner_zero_right

@[deprecated ClassicalAnalysis.exists_twoRowRep_mem_mem_iff (since := "2026-12-02")]
alias exists_twoRowRep_mem_mem_iff := ClassicalAnalysis.exists_twoRowRep_mem_mem_iff

@[deprecated ClassicalAnalysis.exists_mem_twoRowXSchar_kernelOp_eq (since := "2026-12-02")]
alias exists_mem_twoRowXSchar_kernelOp_eq := ClassicalAnalysis.exists_mem_twoRowXSchar_kernelOp_eq

@[deprecated ClassicalAnalysis.exists_twoRowRep_mem_twoRowXSchar (since := "2026-12-02")]
alias exists_twoRowRep_mem_twoRowXSchar := ClassicalAnalysis.exists_twoRowRep_mem_twoRowXSchar

@[deprecated ClassicalAnalysis.harmonicProjectionCoefficient (since := "2026-12-02")]
alias harmonicProjectionCoefficient := ClassicalAnalysis.harmonicProjectionCoefficient

@[deprecated ClassicalAnalysis.scalarLaplacian_pow_apply (since := "2026-12-02")]
alias scalarLaplacian_pow_apply := ClassicalAnalysis.scalarLaplacian_pow_apply

@[deprecated ClassicalAnalysis.existsUnique_isobaric_normal_representation (since := "2026-12-02")]
alias existsUnique_isobaric_normal_representation := ClassicalAnalysis.existsUnique_isobaric_normal_representation

@[deprecated ClassicalAnalysis.scalarFischerAssembly_apply (since := "2026-12-02")]
alias scalarFischerAssembly_apply := ClassicalAnalysis.scalarFischerAssembly_apply

@[deprecated ClassicalAnalysis.fischerWeight_ne_zero (since := "2026-12-02")]
alias fischerWeight_ne_zero := ClassicalAnalysis.fischerWeight_ne_zero

@[deprecated ClassicalAnalysis.kernelOp_monomial (since := "2026-12-02")]
alias kernelOp_monomial := ClassicalAnalysis.kernelOp_monomial

@[deprecated ClassicalAnalysis.scalarLaplacian (since := "2026-12-02")]
alias scalarLaplacian := ClassicalAnalysis.scalarLaplacian

@[deprecated ClassicalAnalysis.borderedFischerGram (since := "2026-12-02")]
alias borderedFischerGram := ClassicalAnalysis.borderedFischerGram

@[deprecated ClassicalAnalysis.fischerInner_extraSum (since := "2026-12-02")]
alias fischerInner_extraSum := ClassicalAnalysis.fischerInner_extraSum

@[deprecated ClassicalAnalysis.lowestComponent (since := "2026-12-02")]
alias lowestComponent := ClassicalAnalysis.lowestComponent

@[deprecated ClassicalAnalysis.fischerInner_X_mul (since := "2026-12-02")]
alias fischerInner_X_mul := ClassicalAnalysis.fischerInner_X_mul

@[deprecated ClassicalAnalysis.finrank_scalarHomogeneous_add_two (since := "2026-12-02")]
alias finrank_scalarHomogeneous_add_two := ClassicalAnalysis.finrank_scalarHomogeneous_add_two

@[deprecated ClassicalAnalysis.finrank_twoRowXSchar_le (since := "2026-12-02")]
alias finrank_twoRowXSchar_le := ClassicalAnalysis.finrank_twoRowXSchar_le

@[deprecated ClassicalAnalysis.twoRowXSchar_inf_ker_kernelOp (since := "2026-12-02")]
alias twoRowXSchar_inf_ker_kernelOp := ClassicalAnalysis.twoRowXSchar_inf_ker_kernelOp

@[deprecated ClassicalAnalysis.twoRowLeft (since := "2026-12-02")]
alias twoRowLeft := ClassicalAnalysis.twoRowLeft

@[deprecated ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero (since := "2026-12-02")]
alias fischerInner_radialHarmonicPiece_eq_zero := ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero

@[deprecated ClassicalAnalysis.coeff_polarMonomialOperator_monomial (since := "2026-12-02")]
alias coeff_polarMonomialOperator_monomial := ClassicalAnalysis.coeff_polarMonomialOperator_monomial

@[deprecated ClassicalAnalysis.scalarRadiusSq_eq_polyRadiusSq (since := "2026-12-02")]
alias scalarRadiusSq_eq_polyRadiusSq := ClassicalAnalysis.scalarRadiusSq_eq_polyRadiusSq

@[deprecated ClassicalAnalysis.scalarFischerAssemblyEquiv (since := "2026-12-02")]
alias scalarFischerAssemblyEquiv := ClassicalAnalysis.scalarFischerAssemblyEquiv

@[deprecated ClassicalAnalysis.fourier_polyGauss_sum (since := "2026-12-02")]
alias fourier_polyGauss_sum := ClassicalAnalysis.fourier_polyGauss_sum

@[deprecated ClassicalAnalysis.isCompl_range_mulLeft_ker_fischerOperator (since := "2026-12-02")]
alias isCompl_range_mulLeft_ker_fischerOperator := ClassicalAnalysis.isCompl_range_mulLeft_ker_fischerOperator

@[deprecated ClassicalAnalysis.isLeast_twoRowRank (since := "2026-12-02")]
alias isLeast_twoRowRank := ClassicalAnalysis.isLeast_twoRowRank

@[deprecated ClassicalAnalysis.twoRowRep_eq_of_eq_sum (since := "2026-12-02")]
alias twoRowRep_eq_of_eq_sum := ClassicalAnalysis.twoRowRep_eq_of_eq_sum

@[deprecated ClassicalAnalysis.scalarSquarefreeMonomial (since := "2026-12-02")]
alias scalarSquarefreeMonomial := ClassicalAnalysis.scalarSquarefreeMonomial

@[deprecated ClassicalAnalysis.finiteDimensional_weightedHomogeneousSubmodule (since := "2026-12-02")]
alias finiteDimensional_weightedHomogeneousSubmodule := ClassicalAnalysis.finiteDimensional_weightedHomogeneousSubmodule

@[deprecated ClassicalAnalysis.idealWeights (since := "2026-12-02")]
alias idealWeights := ClassicalAnalysis.idealWeights

@[deprecated ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_lt (since := "2026-12-02")]
alias fischerInner_radialHarmonicPiece_eq_zero_of_lt := ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_lt

@[deprecated ClassicalAnalysis.kernelOp_fischerDetKernel (since := "2026-12-02")]
alias kernelOp_fischerDetKernel := ClassicalAnalysis.kernelOp_fischerDetKernel

@[deprecated ClassicalAnalysis.eval_kernelComp (since := "2026-12-02")]
alias eval_kernelComp := ClassicalAnalysis.eval_kernelComp

@[deprecated ClassicalAnalysis.fischerInner_eq_zero_of_scalarHarmonic (since := "2026-12-02")]
alias fischerInner_eq_zero_of_scalarHarmonic := ClassicalAnalysis.fischerInner_eq_zero_of_scalarHarmonic

@[deprecated ClassicalAnalysis.scalarSquarefreeMonomial_ne_zero (since := "2026-12-02")]
alias scalarSquarefreeMonomial_ne_zero := ClassicalAnalysis.scalarSquarefreeMonomial_ne_zero

@[deprecated ClassicalAnalysis.polarOperator_add (since := "2026-12-02")]
alias polarOperator_add := ClassicalAnalysis.polarOperator_add

@[deprecated ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous (since := "2026-12-02")]
alias exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous := ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.fischerDetKernel (since := "2026-12-02")]
alias fischerDetKernel := ClassicalAnalysis.fischerDetKernel

@[deprecated ClassicalAnalysis.finiteDimensional_systemSchar (since := "2026-12-02")]
alias finiteDimensional_systemSchar := ClassicalAnalysis.finiteDimensional_systemSchar

@[deprecated ClassicalAnalysis.fischerInner_polarOperator (since := "2026-12-02")]
alias fischerInner_polarOperator := ClassicalAnalysis.fischerInner_polarOperator

@[deprecated ClassicalAnalysis.planeIm_succ (since := "2026-12-02")]
alias planeIm_succ := ClassicalAnalysis.planeIm_succ

@[deprecated ClassicalAnalysis.linearIndependent_of_det_evalMatrix_ne_zero (since := "2026-12-02")]
alias linearIndependent_of_det_evalMatrix_ne_zero := ClassicalAnalysis.linearIndependent_of_det_evalMatrix_ne_zero

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_rename_of_comp (since := "2026-12-02")]
alias isWeightedHomogeneous_rename_of_comp := ClassicalAnalysis.isWeightedHomogeneous_rename_of_comp

@[deprecated ClassicalAnalysis.sum_mul_sum_eq_of_anticommute (since := "2026-12-02")]
alias sum_mul_sum_eq_of_anticommute := ClassicalAnalysis.sum_mul_sum_eq_of_anticommute

@[deprecated ClassicalAnalysis.not_scalarLaplacian_surjective_zero (since := "2026-12-02")]
alias not_scalarLaplacian_surjective_zero := ClassicalAnalysis.not_scalarLaplacian_surjective_zero

@[deprecated ClassicalAnalysis.fourier_polyGauss_zero_of_harmonic (since := "2026-12-02")]
alias fourier_polyGauss_zero_of_harmonic := ClassicalAnalysis.fourier_polyGauss_zero_of_harmonic

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_eq_sub (since := "2026-12-02")]
alias finrank_scalarHarmonic_eq_sub := ClassicalAnalysis.finrank_scalarHarmonic_eq_sub

@[deprecated ClassicalAnalysis.polarOperator_eq_sum (since := "2026-12-02")]
alias polarOperator_eq_sum := ClassicalAnalysis.polarOperator_eq_sum

@[deprecated ClassicalAnalysis.planeHarmonicBasis (since := "2026-12-02")]
alias planeHarmonicBasis := ClassicalAnalysis.planeHarmonicBasis

@[deprecated ClassicalAnalysis.fischerBijectionMap (since := "2026-12-02")]
alias fischerBijectionMap := ClassicalAnalysis.fischerBijectionMap

@[deprecated ClassicalAnalysis.fourierPolyGauss_add_C_mul (since := "2026-12-02")]
alias fourierPolyGauss_add_C_mul := ClassicalAnalysis.fourierPolyGauss_add_C_mul

@[deprecated ClassicalAnalysis.kernelOp_mem_twoRowXiSchar (since := "2026-12-02")]
alias kernelOp_mem_twoRowXiSchar := ClassicalAnalysis.kernelOp_mem_twoRowXiSchar

@[deprecated ClassicalAnalysis.exists_isobaric_fischer_decomposition (since := "2026-12-02")]
alias exists_isobaric_fischer_decomposition := ClassicalAnalysis.exists_isobaric_fischer_decomposition

@[deprecated ClassicalAnalysis.scalarFischer_isInternal (since := "2026-12-02")]
alias scalarFischer_isInternal := ClassicalAnalysis.scalarFischer_isInternal

@[deprecated ClassicalAnalysis.exists_polarOperator_eq_pderivEnd_mul (since := "2026-12-02")]
alias exists_polarOperator_eq_pderivEnd_mul := ClassicalAnalysis.exists_polarOperator_eq_pderivEnd_mul

@[deprecated ClassicalAnalysis.exists_polarOperator_eq_mul (since := "2026-12-02")]
alias exists_polarOperator_eq_mul := ClassicalAnalysis.exists_polarOperator_eq_mul

@[deprecated ClassicalAnalysis.finrank_scalarHomogeneous (since := "2026-12-02")]
alias finrank_scalarHomogeneous := ClassicalAnalysis.finrank_scalarHomogeneous

@[deprecated ClassicalAnalysis.polarOperator_idealPolarSymbol_rename (since := "2026-12-02")]
alias polarOperator_idealPolarSymbol_rename := ClassicalAnalysis.polarOperator_idealPolarSymbol_rename

@[deprecated ClassicalAnalysis.existsUnique_isobaric_system_decomposition (since := "2026-12-02")]
alias existsUnique_isobaric_system_decomposition := ClassicalAnalysis.existsUnique_isobaric_system_decomposition

@[deprecated ClassicalAnalysis.fischerOperator_eq_polyDiffOperator (since := "2026-12-02")]
alias fischerOperator_eq_polyDiffOperator := ClassicalAnalysis.fischerOperator_eq_polyDiffOperator

@[deprecated ClassicalAnalysis.differentiable_polyGauss (since := "2026-12-02")]
alias differentiable_polyGauss := ClassicalAnalysis.differentiable_polyGauss

@[deprecated ClassicalAnalysis.fischerNormalOperator (since := "2026-12-02")]
alias fischerNormalOperator := ClassicalAnalysis.fischerNormalOperator

@[deprecated ClassicalAnalysis.pseudoRadiusSq_isHomogeneous (since := "2026-12-02")]
alias pseudoRadiusSq_isHomogeneous := ClassicalAnalysis.pseudoRadiusSq_isHomogeneous

@[deprecated ClassicalAnalysis.fischerInner_rename (since := "2026-12-02")]
alias fischerInner_rename := ClassicalAnalysis.fischerInner_rename

@[deprecated ClassicalAnalysis.muIdx_injective (since := "2026-12-02")]
alias muIdx_injective := ClassicalAnalysis.muIdx_injective

@[deprecated ClassicalAnalysis.twoRowXSchar_twoRowRep (since := "2026-12-02")]
alias twoRowXSchar_twoRowRep := ClassicalAnalysis.twoRowXSchar_twoRowRep

@[deprecated ClassicalAnalysis.idealPolarSymbol (since := "2026-12-02")]
alias idealPolarSymbol := ClassicalAnalysis.idealPolarSymbol

@[deprecated ClassicalAnalysis.fischerInner_nsmul_right (since := "2026-12-02")]
alias fischerInner_nsmul_right := ClassicalAnalysis.fischerInner_nsmul_right

@[deprecated ClassicalAnalysis.fischerWeight (since := "2026-12-02")]
alias fischerWeight := ClassicalAnalysis.fischerWeight

@[deprecated ClassicalAnalysis.polarLeft_add_single_inl (since := "2026-12-02")]
alias polarLeft_add_single_inl := ClassicalAnalysis.polarLeft_add_single_inl

@[deprecated ClassicalAnalysis.fischerWeight_eq_prod (since := "2026-12-02")]
alias fischerWeight_eq_prod := ClassicalAnalysis.fischerWeight_eq_prod

@[deprecated ClassicalAnalysis.fischerKernelPiece_scalarRadiusSq (since := "2026-12-02")]
alias fischerKernelPiece_scalarRadiusSq := ClassicalAnalysis.fischerKernelPiece_scalarRadiusSq

@[deprecated ClassicalAnalysis.twoRowRank_eq_finrank_twoRowXSchar (since := "2026-12-02")]
alias twoRowRank_eq_finrank_twoRowXSchar := ClassicalAnalysis.twoRowRank_eq_finrank_twoRowXSchar

@[deprecated ClassicalAnalysis.eval_twoRowSpecLeft (since := "2026-12-02")]
alias eval_twoRowSpecLeft := ClassicalAnalysis.eval_twoRowSpecLeft

@[deprecated ClassicalAnalysis.twoRowDetMatrix (since := "2026-12-02")]
alias twoRowDetMatrix := ClassicalAnalysis.twoRowDetMatrix

@[deprecated ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff_relations (since := "2026-12-02")]
alias mem_twoRowXiSchar_fischerRelationKernel_iff_relations := ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff_relations

@[deprecated ClassicalAnalysis.scalarLaplacian_surjective (since := "2026-12-02")]
alias scalarLaplacian_surjective := ClassicalAnalysis.scalarLaplacian_surjective

@[deprecated ClassicalAnalysis.exists_abs_polyEval_le (since := "2026-12-02")]
alias exists_abs_polyEval_le := ClassicalAnalysis.exists_abs_polyEval_le

@[deprecated ClassicalAnalysis.polar_ext (since := "2026-12-02")]
alias polar_ext := ClassicalAnalysis.polar_ext

@[deprecated ClassicalAnalysis.derivationAlgebra_isMulCommutative (since := "2026-12-02")]
alias derivationAlgebra_isMulCommutative := ClassicalAnalysis.derivationAlgebra_isMulCommutative

@[deprecated ClassicalAnalysis.mem_fischerNullOrth (since := "2026-12-02")]
alias mem_fischerNullOrth := ClassicalAnalysis.mem_fischerNullOrth

@[deprecated ClassicalAnalysis.scalarFischerAssemblyEquiv_symm_apply (since := "2026-12-02")]
alias scalarFischerAssemblyEquiv_symm_apply := ClassicalAnalysis.scalarFischerAssemblyEquiv_symm_apply

@[deprecated ClassicalAnalysis.fischerOperator_add (since := "2026-12-02")]
alias fischerOperator_add := ClassicalAnalysis.fischerOperator_add

@[deprecated ClassicalAnalysis.fischerWeight_eq_fischerFactorial (since := "2026-12-02")]
alias fischerWeight_eq_fischerFactorial := ClassicalAnalysis.fischerWeight_eq_fischerFactorial

@[deprecated ClassicalAnalysis.exists_finset_weight_eq (since := "2026-12-02")]
alias exists_finset_weight_eq := ClassicalAnalysis.exists_finset_weight_eq

@[deprecated ClassicalAnalysis.exists_of_coeff_fischerOperator_ne_zero (since := "2026-12-02")]
alias exists_of_coeff_fischerOperator_ne_zero := ClassicalAnalysis.exists_of_coeff_fischerOperator_ne_zero

@[deprecated ClassicalAnalysis.pseudoLaplacian_pseudoRadiusSq_pow_succ_mul (since := "2026-12-02")]
alias pseudoLaplacian_pseudoRadiusSq_pow_succ_mul := ClassicalAnalysis.pseudoLaplacian_pseudoRadiusSq_pow_succ_mul

@[deprecated ClassicalAnalysis.support_fischerRelationA_subset (since := "2026-12-02")]
alias support_fischerRelationA_subset := ClassicalAnalysis.support_fischerRelationA_subset

@[deprecated ClassicalAnalysis.scalarFischerAssembly (since := "2026-12-02")]
alias scalarFischerAssembly := ClassicalAnalysis.scalarFischerAssembly

@[deprecated ClassicalAnalysis.fischerInner_eq_sum (since := "2026-12-02")]
alias fischerInner_eq_sum := ClassicalAnalysis.fischerInner_eq_sum

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_neg_weights (since := "2026-12-02")]
alias isWeightedHomogeneous_neg_weights := ClassicalAnalysis.isWeightedHomogeneous_neg_weights

@[deprecated ClassicalAnalysis.exists_isWeightedHomogeneous_of_polarOperator (since := "2026-12-02")]
alias exists_isWeightedHomogeneous_of_polarOperator := ClassicalAnalysis.exists_isWeightedHomogeneous_of_polarOperator

@[deprecated ClassicalAnalysis.harmonicProjectionCoefficient_zero (since := "2026-12-02")]
alias harmonicProjectionCoefficient_zero := ClassicalAnalysis.harmonicProjectionCoefficient_zero

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_eq_div_mul_choose (since := "2026-12-02")]
alias finrank_scalarHarmonic_eq_div_mul_choose := ClassicalAnalysis.finrank_scalarHarmonic_eq_div_mul_choose

@[deprecated ClassicalAnalysis.evalMatrix (since := "2026-12-02")]
alias evalMatrix := ClassicalAnalysis.evalMatrix

@[deprecated ClassicalAnalysis.scalarFischerAssembly_mem (since := "2026-12-02")]
alias scalarFischerAssembly_mem := ClassicalAnalysis.scalarFischerAssembly_mem

@[deprecated ClassicalAnalysis.twoRowLeftExps (since := "2026-12-02")]
alias twoRowLeftExps := ClassicalAnalysis.twoRowLeftExps

@[deprecated ClassicalAnalysis.exists_twoRowRep_shortest (since := "2026-12-02")]
alias exists_twoRowRep_shortest := ClassicalAnalysis.exists_twoRowRep_shortest

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_degree_zero (since := "2026-12-02")]
alias finrank_scalarHarmonic_degree_zero := ClassicalAnalysis.finrank_scalarHarmonic_degree_zero

@[deprecated ClassicalAnalysis.forall_fischerInner_eq_zero_iff_fischerOperator (since := "2026-12-02")]
alias forall_fischerInner_eq_zero_iff_fischerOperator := ClassicalAnalysis.forall_fischerInner_eq_zero_iff_fischerOperator

@[deprecated ClassicalAnalysis.planeIm_mem_scalarHarmonicSubmodule (since := "2026-12-02")]
alias planeIm_mem_scalarHarmonicSubmodule := ClassicalAnalysis.planeIm_mem_scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_closedForm_of_two_le (since := "2026-12-02")]
alias finrank_scalarHarmonic_closedForm_of_two_le := ClassicalAnalysis.finrank_scalarHarmonic_closedForm_of_two_le

@[deprecated ClassicalAnalysis.twoRowMatrix_apply (since := "2026-12-02")]
alias twoRowMatrix_apply := ClassicalAnalysis.twoRowMatrix_apply

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_of_mem_twoRowXSchar_fischerRelationKernel (since := "2026-12-02")]
alias isWeightedHomogeneous_of_mem_twoRowXSchar_fischerRelationKernel := ClassicalAnalysis.isWeightedHomogeneous_of_mem_twoRowXSchar_fischerRelationKernel

@[deprecated ClassicalAnalysis.ScalarHarmonic.homogeneousComponent (since := "2026-12-02")]
alias ScalarHarmonic.homogeneousComponent := ClassicalAnalysis.ScalarHarmonic.homogeneousComponent

@[deprecated ClassicalAnalysis.fischerOperator_scalarRadiusSq (since := "2026-12-02")]
alias fischerOperator_scalarRadiusSq := ClassicalAnalysis.fischerOperator_scalarRadiusSq

@[deprecated ClassicalAnalysis.scalarHomogeneousMonomialBasis (since := "2026-12-02")]
alias scalarHomogeneousMonomialBasis := ClassicalAnalysis.scalarHomogeneousMonomialBasis

@[deprecated ClassicalAnalysis.exists_isWeightedHomogeneous_of_fischerOperator (since := "2026-12-02")]
alias exists_isWeightedHomogeneous_of_fischerOperator := ClassicalAnalysis.exists_isWeightedHomogeneous_of_fischerOperator

@[deprecated ClassicalAnalysis.polarRight (since := "2026-12-02")]
alias polarRight := ClassicalAnalysis.polarRight

@[deprecated ClassicalAnalysis.twoRowRank_eq_sInf_twoRowDetPoly (since := "2026-12-02")]
alias twoRowRank_eq_sInf_twoRowDetPoly := ClassicalAnalysis.twoRowRank_eq_sInf_twoRowDetPoly

@[deprecated ClassicalAnalysis.pseudoLaplacian (since := "2026-12-02")]
alias pseudoLaplacian := ClassicalAnalysis.pseudoLaplacian

@[deprecated ClassicalAnalysis.coeff_pderiv_pow (since := "2026-12-02")]
alias coeff_pderiv_pow := ClassicalAnalysis.coeff_pderiv_pow

@[deprecated ClassicalAnalysis.extraCoeff (since := "2026-12-02")]
alias extraCoeff := ClassicalAnalysis.extraCoeff

@[deprecated ClassicalAnalysis.integral_norm_rpow_neg_polyEval_smul_fourier (since := "2026-12-02")]
alias integral_norm_rpow_neg_polyEval_smul_fourier := ClassicalAnalysis.integral_norm_rpow_neg_polyEval_smul_fourier

@[deprecated ClassicalAnalysis.fischerMultiplePiece_sup_fischerKernelPiece (since := "2026-12-02")]
alias fischerMultiplePiece_sup_fischerKernelPiece := ClassicalAnalysis.fischerMultiplePiece_sup_fischerKernelPiece

@[deprecated ClassicalAnalysis.eq_of_kernelOp_eq (since := "2026-12-02")]
alias eq_of_kernelOp_eq := ClassicalAnalysis.eq_of_kernelOp_eq

@[deprecated ClassicalAnalysis.map_kernelOp_eq_twoRowXiSchar (since := "2026-12-02")]
alias map_kernelOp_eq_twoRowXiSchar := ClassicalAnalysis.map_kernelOp_eq_twoRowXiSchar

@[deprecated ClassicalAnalysis.polarOperator_rename_inl (since := "2026-12-02")]
alias polarOperator_rename_inl := ClassicalAnalysis.polarOperator_rename_inl

@[deprecated ClassicalAnalysis.kernelOp_kernelComp_swap_right (since := "2026-12-02")]
alias kernelOp_kernelComp_swap_right := ClassicalAnalysis.kernelOp_kernelComp_swap_right

@[deprecated ClassicalAnalysis.systemWeights (since := "2026-12-02")]
alias systemWeights := ClassicalAnalysis.systemWeights

@[deprecated ClassicalAnalysis.fischerOperator (since := "2026-12-02")]
alias fischerOperator := ClassicalAnalysis.fischerOperator

@[deprecated ClassicalAnalysis.fischerRelationAB (since := "2026-12-02")]
alias fischerRelationAB := ClassicalAnalysis.fischerRelationAB

@[deprecated ClassicalAnalysis.exists_scalarHarmonicFischer_decomposition (since := "2026-12-02")]
alias exists_scalarHarmonicFischer_decomposition := ClassicalAnalysis.exists_scalarHarmonicFischer_decomposition

@[deprecated ClassicalAnalysis.scalarLaplacian_scalarRadiusSq_pow_succ_mul (since := "2026-12-02")]
alias scalarLaplacian_scalarRadiusSq_pow_succ_mul := ClassicalAnalysis.scalarLaplacian_scalarRadiusSq_pow_succ_mul

@[deprecated ClassicalAnalysis.mem_twoRowXSchar_fischerRelationKernel_iff_orthogonal (since := "2026-12-02")]
alias mem_twoRowXSchar_fischerRelationKernel_iff_orthogonal := ClassicalAnalysis.mem_twoRowXSchar_fischerRelationKernel_iff_orthogonal

@[deprecated ClassicalAnalysis.exists_fischer_decomposition (since := "2026-12-02")]
alias exists_fischer_decomposition := ClassicalAnalysis.exists_fischer_decomposition

@[deprecated ClassicalAnalysis.fischerNullOrth_finrank_of_reciprocal (since := "2026-12-02")]
alias fischerNullOrth_finrank_of_reciprocal := ClassicalAnalysis.fischerNullOrth_finrank_of_reciprocal

@[deprecated ClassicalAnalysis.extraSum_mem_extraSchar (since := "2026-12-02")]
alias extraSum_mem_extraSchar := ClassicalAnalysis.extraSum_mem_extraSchar

@[deprecated ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_mem (since := "2026-12-02")]
alias existsUnique_fischerNormalOperator_eq_of_mem := ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_mem

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_aeval_fischerNormalOperator (since := "2026-12-02")]
alias isWeightedHomogeneous_aeval_fischerNormalOperator := ClassicalAnalysis.isWeightedHomogeneous_aeval_fischerNormalOperator

@[deprecated ClassicalAnalysis.polarShift (since := "2026-12-02")]
alias polarShift := ClassicalAnalysis.polarShift

@[deprecated ClassicalAnalysis.fischerMultiplePiece_disjoint (since := "2026-12-02")]
alias fischerMultiplePiece_disjoint := ClassicalAnalysis.fischerMultiplePiece_disjoint

@[deprecated ClassicalAnalysis.polarLeft_apply (since := "2026-12-02")]
alias polarLeft_apply := ClassicalAnalysis.polarLeft_apply

@[deprecated ClassicalAnalysis.extraSum_apply (since := "2026-12-02")]
alias extraSum_apply := ClassicalAnalysis.extraSum_apply

@[deprecated ClassicalAnalysis.exists_polynomial_fischerOperator_eq (since := "2026-12-02")]
alias exists_polynomial_fischerOperator_eq := ClassicalAnalysis.exists_polynomial_fischerOperator_eq

@[deprecated ClassicalAnalysis.kernelOp_reciprocal_pair (since := "2026-12-02")]
alias kernelOp_reciprocal_pair := ClassicalAnalysis.kernelOp_reciprocal_pair

@[deprecated ClassicalAnalysis.isobaricRelations (since := "2026-12-02")]
alias isobaricRelations := ClassicalAnalysis.isobaricRelations

@[deprecated ClassicalAnalysis.finrank_scalarHomogeneous_eq_sum_harmonic (since := "2026-12-02")]
alias finrank_scalarHomogeneous_eq_sum_harmonic := ClassicalAnalysis.finrank_scalarHomogeneous_eq_sum_harmonic

@[deprecated ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul (since := "2026-12-02")]
alias scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul := ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul

@[deprecated ClassicalAnalysis.polyEval (since := "2026-12-02")]
alias polyEval := ClassicalAnalysis.polyEval

@[deprecated ClassicalAnalysis.polarOperator_mul_X_inr (since := "2026-12-02")]
alias polarOperator_mul_X_inr := ClassicalAnalysis.polarOperator_mul_X_inr

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_degree_one (since := "2026-12-02")]
alias finrank_scalarHarmonic_degree_one := ClassicalAnalysis.finrank_scalarHarmonic_degree_one

@[deprecated ClassicalAnalysis.fischerInner_angular_left (since := "2026-12-02")]
alias fischerInner_angular_left := ClassicalAnalysis.fischerInner_angular_left

@[deprecated ClassicalAnalysis.fischerBijectionMap_mem_weightLeSubmodule (since := "2026-12-02")]
alias fischerBijectionMap_mem_weightLeSubmodule := ClassicalAnalysis.fischerBijectionMap_mem_weightLeSubmodule

@[deprecated ClassicalAnalysis.kernel_reciprocal_tfae (since := "2026-12-02")]
alias kernel_reciprocal_tfae := ClassicalAnalysis.kernel_reciprocal_tfae

@[deprecated ClassicalAnalysis.exists_polarOperator_eq_fischerOperator_mul (since := "2026-12-02")]
alias exists_polarOperator_eq_fischerOperator_mul := ClassicalAnalysis.exists_polarOperator_eq_fischerOperator_mul

@[deprecated ClassicalAnalysis.scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate (since := "2026-12-02")]
alias scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate := ClassicalAnalysis.scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate

@[deprecated ClassicalAnalysis.scalarLaplacian_X_mul (since := "2026-12-02")]
alias scalarLaplacian_X_mul := ClassicalAnalysis.scalarLaplacian_X_mul

@[deprecated ClassicalAnalysis.kernelOp_rename_fischerRelationKernel (since := "2026-12-02")]
alias kernelOp_rename_fischerRelationKernel := ClassicalAnalysis.kernelOp_rename_fischerRelationKernel

@[deprecated ClassicalAnalysis.fourier_polyGauss_C (since := "2026-12-02")]
alias fourier_polyGauss_C := ClassicalAnalysis.fourier_polyGauss_C

@[deprecated ClassicalAnalysis.exists_fischerOperator_eq_of_isWeightedHomogeneous (since := "2026-12-02")]
alias exists_fischerOperator_eq_of_isWeightedHomogeneous := ClassicalAnalysis.exists_fischerOperator_eq_of_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.finite_setOf_weight_le (since := "2026-12-02")]
alias finite_setOf_weight_le := ClassicalAnalysis.finite_setOf_weight_le

@[deprecated ClassicalAnalysis.scalarRadiusSq (since := "2026-12-02")]
alias scalarRadiusSq := ClassicalAnalysis.scalarRadiusSq

@[deprecated ClassicalAnalysis.twoRowSpecRight_rename_mul_rename (since := "2026-12-02")]
alias twoRowSpecRight_rename_mul_rename := ClassicalAnalysis.twoRowSpecRight_rename_mul_rename

@[deprecated ClassicalAnalysis.xPart_rename (since := "2026-12-02")]
alias xPart_rename := ClassicalAnalysis.xPart_rename

@[deprecated ClassicalAnalysis.exists_linearIndependent_comp_of_le_finrank (since := "2026-12-02")]
alias exists_linearIndependent_comp_of_le_finrank := ClassicalAnalysis.exists_linearIndependent_comp_of_le_finrank

@[deprecated ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_isHomogeneous (since := "2026-12-02")]
alias existsUnique_fischerNormalOperator_eq_of_isHomogeneous := ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_isHomogeneous

@[deprecated ClassicalAnalysis.hasFDerivAt_gaussian_one (since := "2026-12-02")]
alias hasFDerivAt_gaussian_one := ClassicalAnalysis.hasFDerivAt_gaussian_one

@[deprecated ClassicalAnalysis.exists_pseudoHarmonic_decomposition (since := "2026-12-02")]
alias exists_pseudoHarmonic_decomposition := ClassicalAnalysis.exists_pseudoHarmonic_decomposition

@[deprecated ClassicalAnalysis.weight_polarWeights (since := "2026-12-02")]
alias weight_polarWeights := ClassicalAnalysis.weight_polarWeights

@[deprecated ClassicalAnalysis.systemScharG (since := "2026-12-02")]
alias systemScharG := ClassicalAnalysis.systemScharG

@[deprecated ClassicalAnalysis.twoRowRank_twoRowRep_le (since := "2026-12-02")]
alias twoRowRank_twoRowRep_le := ClassicalAnalysis.twoRowRank_twoRowRep_le

@[deprecated ClassicalAnalysis.radialHarmonicPiece_sum_injective (since := "2026-12-02")]
alias radialHarmonicPiece_sum_injective := ClassicalAnalysis.radialHarmonicPiece_sum_injective

@[deprecated ClassicalAnalysis.mem_span_iff_aeval_fischerNormalOperator_eq (since := "2026-12-02")]
alias mem_span_iff_aeval_fischerNormalOperator_eq := ClassicalAnalysis.mem_span_iff_aeval_fischerNormalOperator_eq

@[deprecated ClassicalAnalysis.fischerInner_smul_right (since := "2026-12-02")]
alias fischerInner_smul_right := ClassicalAnalysis.fischerInner_smul_right

@[deprecated ClassicalAnalysis.derivationWeight_mul_fischerWeight (since := "2026-12-02")]
alias derivationWeight_mul_fischerWeight := ClassicalAnalysis.derivationWeight_mul_fischerWeight

@[deprecated ClassicalAnalysis.kernelOp_sub (since := "2026-12-02")]
alias kernelOp_sub := ClassicalAnalysis.kernelOp_sub

@[deprecated ClassicalAnalysis.twoRowDetPoly (since := "2026-12-02")]
alias twoRowDetPoly := ClassicalAnalysis.twoRowDetPoly

@[deprecated ClassicalAnalysis.polarShiftPoly (since := "2026-12-02")]
alias polarShiftPoly := ClassicalAnalysis.polarShiftPoly

@[deprecated ClassicalAnalysis.scalarFischer_internal_directSum (since := "2026-12-02")]
alias scalarFischer_internal_directSum := ClassicalAnalysis.scalarFischer_internal_directSum

@[deprecated ClassicalAnalysis.fischerGram (since := "2026-12-02")]
alias fischerGram := ClassicalAnalysis.fischerGram

@[deprecated ClassicalAnalysis.pseudoLaplacian_eq_zero_iff (since := "2026-12-02")]
alias pseudoLaplacian_eq_zero_iff := ClassicalAnalysis.pseudoLaplacian_eq_zero_iff

@[deprecated ClassicalAnalysis.polarOperator_systemPolarSymbol_transpose_extraSum (since := "2026-12-02")]
alias polarOperator_systemPolarSymbol_transpose_extraSum := ClassicalAnalysis.polarOperator_systemPolarSymbol_transpose_extraSum

@[deprecated ClassicalAnalysis.systemOpA_extraSum (since := "2026-12-02")]
alias systemOpA_extraSum := ClassicalAnalysis.systemOpA_extraSum

@[deprecated ClassicalAnalysis.exists_mem_support_of_mem_support_fischerOperator (since := "2026-12-02")]
alias exists_mem_support_of_mem_support_fischerOperator := ClassicalAnalysis.exists_mem_support_of_mem_support_fischerOperator

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_closedForm (since := "2026-12-02")]
alias finrank_scalarHarmonic_closedForm := ClassicalAnalysis.finrank_scalarHarmonic_closedForm

@[deprecated ClassicalAnalysis.scalarRadiusSq_pow_mul_mem (since := "2026-12-02")]
alias scalarRadiusSq_pow_mul_mem := ClassicalAnalysis.scalarRadiusSq_pow_mul_mem

@[deprecated ClassicalAnalysis.fischerOperator_eq_zero_of_lt (since := "2026-12-02")]
alias fischerOperator_eq_zero_of_lt := ClassicalAnalysis.fischerOperator_eq_zero_of_lt

@[deprecated ClassicalAnalysis.exists_rank_evalMatrix_eq (since := "2026-12-02")]
alias exists_rank_evalMatrix_eq := ClassicalAnalysis.exists_rank_evalMatrix_eq

@[deprecated ClassicalAnalysis.fischerInner (since := "2026-12-02")]
alias fischerInner := ClassicalAnalysis.fischerInner

@[deprecated ClassicalAnalysis.exists_twoRowRep_finrank (since := "2026-12-02")]
alias exists_twoRowRep_finrank := ClassicalAnalysis.exists_twoRowRep_finrank

@[deprecated ClassicalAnalysis.scalarHomogeneousMonomialBasis_apply (since := "2026-12-02")]
alias scalarHomogeneousMonomialBasis_apply := ClassicalAnalysis.scalarHomogeneousMonomialBasis_apply

@[deprecated ClassicalAnalysis.scalarHarmonicBasis_apply_coe (since := "2026-12-02")]
alias scalarHarmonicBasis_apply_coe := ClassicalAnalysis.scalarHarmonicBasis_apply_coe

@[deprecated ClassicalAnalysis.eval_twoRowDetPoly (since := "2026-12-02")]
alias eval_twoRowDetPoly := ClassicalAnalysis.eval_twoRowDetPoly

@[deprecated ClassicalAnalysis.twoRowUnitKernel (since := "2026-12-02")]
alias twoRowUnitKernel := ClassicalAnalysis.twoRowUnitKernel

@[deprecated ClassicalAnalysis.aeval_apply_eq_zero_of_apply_eq_zero (since := "2026-12-02")]
alias aeval_apply_eq_zero_of_apply_eq_zero := ClassicalAnalysis.aeval_apply_eq_zero_of_apply_eq_zero

@[deprecated ClassicalAnalysis.scalarHarmonicModuleFree (since := "2026-12-02")]
alias scalarHarmonicModuleFree := ClassicalAnalysis.scalarHarmonicModuleFree

@[deprecated ClassicalAnalysis.scalarRadiusSq_fischer_splitting (since := "2026-12-02")]
alias scalarRadiusSq_fischer_splitting := ClassicalAnalysis.scalarRadiusSq_fischer_splitting

@[deprecated ClassicalAnalysis.eq_of_forall_fischerInner_eq (since := "2026-12-02")]
alias eq_of_forall_fischerInner_eq := ClassicalAnalysis.eq_of_forall_fischerInner_eq

@[deprecated ClassicalAnalysis.eq_of_isWeightedHomogeneous_polarOperator (since := "2026-12-02")]
alias eq_of_isWeightedHomogeneous_polarOperator := ClassicalAnalysis.eq_of_isWeightedHomogeneous_polarOperator

@[deprecated ClassicalAnalysis.hasFDerivAt_polyEval (since := "2026-12-02")]
alias hasFDerivAt_polyEval := ClassicalAnalysis.hasFDerivAt_polyEval

@[deprecated ClassicalAnalysis.scalarHarmonicModuleFinite (since := "2026-12-02")]
alias scalarHarmonicModuleFinite := ClassicalAnalysis.scalarHarmonicModuleFinite

@[deprecated ClassicalAnalysis.eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero (since := "2026-12-02")]
alias eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero := ClassicalAnalysis.eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero

@[deprecated ClassicalAnalysis.scalarHarmonicProjection_apply (since := "2026-12-02")]
alias scalarHarmonicProjection_apply := ClassicalAnalysis.scalarHarmonicProjection_apply

@[deprecated ClassicalAnalysis.twoRowXSchar_eq_span_of_twoRowRank_eq (since := "2026-12-02")]
alias twoRowXSchar_eq_span_of_twoRowRank_eq := ClassicalAnalysis.twoRowXSchar_eq_span_of_twoRowRank_eq

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_eq_choose_sub_choose (since := "2026-12-02")]
alias finrank_scalarHarmonic_eq_choose_sub_choose := ClassicalAnalysis.finrank_scalarHarmonic_eq_choose_sub_choose

@[deprecated ClassicalAnalysis.exists_fischer_decomposition_forms (since := "2026-12-02")]
alias exists_fischer_decomposition_forms := ClassicalAnalysis.exists_fischer_decomposition_forms

@[deprecated ClassicalAnalysis.derivationWeight_tsub_eq_prod_descFactorial (since := "2026-12-02")]
alias derivationWeight_tsub_eq_prod_descFactorial := ClassicalAnalysis.derivationWeight_tsub_eq_prod_descFactorial

@[deprecated ClassicalAnalysis.radialHarmonicPiece_lt_iSupIndep (since := "2026-12-02")]
alias radialHarmonicPiece_lt_iSupIndep := ClassicalAnalysis.radialHarmonicPiece_lt_iSupIndep

@[deprecated ClassicalAnalysis.integrable_polyGauss (since := "2026-12-02")]
alias integrable_polyGauss := ClassicalAnalysis.integrable_polyGauss

@[deprecated ClassicalAnalysis.radialHarmonicPiece (since := "2026-12-02")]
alias radialHarmonicPiece := ClassicalAnalysis.radialHarmonicPiece

@[deprecated ClassicalAnalysis.span_range_eq_of_forall_eq_sum (since := "2026-12-02")]
alias span_range_eq_of_forall_eq_sum := ClassicalAnalysis.span_range_eq_of_forall_eq_sum

@[deprecated ClassicalAnalysis.exists_weight_eq_of_mem_support_mul (since := "2026-12-02")]
alias exists_weight_eq_of_mem_support_mul := ClassicalAnalysis.exists_weight_eq_of_mem_support_mul

@[deprecated ClassicalAnalysis.scalarSquarefreeExponent (since := "2026-12-02")]
alias scalarSquarefreeExponent := ClassicalAnalysis.scalarSquarefreeExponent

@[deprecated ClassicalAnalysis.ScalarHomogeneousPolynomial (since := "2026-12-02")]
alias ScalarHomogeneousPolynomial := ClassicalAnalysis.ScalarHomogeneousPolynomial

@[deprecated ClassicalAnalysis.integrableOn_pow_mul_one_add_pow_mul_exp (since := "2026-12-02")]
alias integrableOn_pow_mul_one_add_pow_mul_exp := ClassicalAnalysis.integrableOn_pow_mul_one_add_pow_mul_exp

@[deprecated ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne (since := "2026-12-02")]
alias fischerInner_radialHarmonicPiece_eq_zero_of_ne := ClassicalAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne

@[deprecated ClassicalAnalysis.scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece (since := "2026-12-02")]
alias scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece := ClassicalAnalysis.scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece

@[deprecated ClassicalAnalysis.existsUnique_decomposition_fischerRelationB (since := "2026-12-02")]
alias existsUnique_decomposition_fischerRelationB := ClassicalAnalysis.existsUnique_decomposition_fischerRelationB

@[deprecated ClassicalAnalysis.integral_gaussian_polyEval_smul_fourier (since := "2026-12-02")]
alias integral_gaussian_polyEval_smul_fourier := ClassicalAnalysis.integral_gaussian_polyEval_smul_fourier

@[deprecated ClassicalAnalysis.mem_twoRowXSchar_iff (since := "2026-12-02")]
alias mem_twoRowXSchar_iff := ClassicalAnalysis.mem_twoRowXSchar_iff

@[deprecated ClassicalAnalysis.ScalarHarmonicBasisIndex (since := "2026-12-02")]
alias ScalarHarmonicBasisIndex := ClassicalAnalysis.ScalarHarmonicBasisIndex

@[deprecated ClassicalAnalysis.pseudoRadiusSq (since := "2026-12-02")]
alias pseudoRadiusSq := ClassicalAnalysis.pseudoRadiusSq

@[deprecated ClassicalAnalysis.fischerInner_euler_left (since := "2026-12-02")]
alias fischerInner_euler_left := ClassicalAnalysis.fischerInner_euler_left

@[deprecated ClassicalAnalysis.pseudoHarmonic_step_unique (since := "2026-12-02")]
alias pseudoHarmonic_step_unique := ClassicalAnalysis.pseudoHarmonic_step_unique

@[deprecated ClassicalAnalysis.unitKernel (since := "2026-12-02")]
alias unitKernel := ClassicalAnalysis.unitKernel

@[deprecated ClassicalAnalysis.fischerOperator_smul (since := "2026-12-02")]
alias fischerOperator_smul := ClassicalAnalysis.fischerOperator_smul

@[deprecated ClassicalAnalysis.pseudoLaplacian_pseudoRadiusSq_mul (since := "2026-12-02")]
alias pseudoLaplacian_pseudoRadiusSq_mul := ClassicalAnalysis.pseudoLaplacian_pseudoRadiusSq_mul

@[deprecated ClassicalAnalysis.fischerRelationA_weightedHomogeneousComponent (since := "2026-12-02")]
alias fischerRelationA_weightedHomogeneousComponent := ClassicalAnalysis.fischerRelationA_weightedHomogeneousComponent

@[deprecated ClassicalAnalysis.extraCoeff_extraSum (since := "2026-12-02")]
alias extraCoeff_extraSum := ClassicalAnalysis.extraCoeff_extraSum

@[deprecated ClassicalAnalysis.finite_setOf_weight_eq (since := "2026-12-02")]
alias finite_setOf_weight_eq := ClassicalAnalysis.finite_setOf_weight_eq

@[deprecated ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric (since := "2026-12-02")]
alias mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric := ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric

@[deprecated ClassicalAnalysis.fischerInner_weightedHomogeneousComponent (since := "2026-12-02")]
alias fischerInner_weightedHomogeneousComponent := ClassicalAnalysis.fischerInner_weightedHomogeneousComponent

@[deprecated ClassicalAnalysis.fourier_clm_apply (since := "2026-12-02")]
alias fourier_clm_apply := ClassicalAnalysis.fourier_clm_apply

@[deprecated ClassicalAnalysis.polarShiftPoly_ne_zero (since := "2026-12-02")]
alias polarShiftPoly_ne_zero := ClassicalAnalysis.polarShiftPoly_ne_zero

@[deprecated ClassicalAnalysis.systemPolarSymbol (since := "2026-12-02")]
alias systemPolarSymbol := ClassicalAnalysis.systemPolarSymbol

@[deprecated ClassicalAnalysis.fischerNormalOperatorOn (since := "2026-12-02")]
alias fischerNormalOperatorOn := ClassicalAnalysis.fischerNormalOperatorOn

@[deprecated ClassicalAnalysis.diagonalScaling (since := "2026-12-02")]
alias diagonalScaling := ClassicalAnalysis.diagonalScaling

@[deprecated ClassicalAnalysis.fischerInner_sum_right (since := "2026-12-02")]
alias fischerInner_sum_right := ClassicalAnalysis.fischerInner_sum_right

@[deprecated ClassicalAnalysis.ScalarHarmonicTuple (since := "2026-12-02")]
alias ScalarHarmonicTuple := ClassicalAnalysis.ScalarHarmonicTuple

@[deprecated ClassicalAnalysis.existsUnique_kernel (since := "2026-12-02")]
alias existsUnique_kernel := ClassicalAnalysis.existsUnique_kernel

@[deprecated ClassicalAnalysis.pderiv_extraSum (since := "2026-12-02")]
alias pderiv_extraSum := ClassicalAnalysis.pderiv_extraSum

@[deprecated ClassicalAnalysis.exists_pseudoHarmonic_step (since := "2026-12-02")]
alias exists_pseudoHarmonic_step := ClassicalAnalysis.exists_pseudoHarmonic_step

@[deprecated ClassicalAnalysis.eq_twoRowUnitKernel (since := "2026-12-02")]
alias eq_twoRowUnitKernel := ClassicalAnalysis.eq_twoRowUnitKernel

@[deprecated ClassicalAnalysis.fischerInner_self_nonneg (since := "2026-12-02")]
alias fischerInner_self_nonneg := ClassicalAnalysis.fischerInner_self_nonneg

@[deprecated ClassicalAnalysis.fischerNormalOperator_apply (since := "2026-12-02")]
alias fischerNormalOperator_apply := ClassicalAnalysis.fischerNormalOperator_apply

@[deprecated ClassicalAnalysis.twoRowSpecRight_rename_mul (since := "2026-12-02")]
alias twoRowSpecRight_rename_mul := ClassicalAnalysis.twoRowSpecRight_rename_mul

@[deprecated ClassicalAnalysis.exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero (since := "2026-12-02")]
alias exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero := ClassicalAnalysis.exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero

@[deprecated ClassicalAnalysis.fischerOperator_eq_sum_aeval_divX (since := "2026-12-02")]
alias fischerOperator_eq_sum_aeval_divX := ClassicalAnalysis.fischerOperator_eq_sum_aeval_divX

@[deprecated ClassicalAnalysis.polarOperator_mul_ne_zero (since := "2026-12-02")]
alias polarOperator_mul_ne_zero := ClassicalAnalysis.polarOperator_mul_ne_zero

@[deprecated ClassicalAnalysis.pderiv_natAdd_rename (since := "2026-12-02")]
alias pderiv_natAdd_rename := ClassicalAnalysis.pderiv_natAdd_rename

@[deprecated ClassicalAnalysis.fischerInner_polarMonomialOperator (since := "2026-12-02")]
alias fischerInner_polarMonomialOperator := ClassicalAnalysis.fischerInner_polarMonomialOperator

@[deprecated ClassicalAnalysis.aeval_monomial_sumElim (since := "2026-12-02")]
alias aeval_monomial_sumElim := ClassicalAnalysis.aeval_monomial_sumElim

@[deprecated ClassicalAnalysis.existsUnique_fischerRelationA_eq (since := "2026-12-02")]
alias existsUnique_fischerRelationA_eq := ClassicalAnalysis.existsUnique_fischerRelationA_eq

@[deprecated ClassicalAnalysis.fischerInner_add_right (since := "2026-12-02")]
alias fischerInner_add_right := ClassicalAnalysis.fischerInner_add_right

@[deprecated ClassicalAnalysis.fischerInner_mul_left_eq_fischerOperator (since := "2026-12-02")]
alias fischerInner_mul_left_eq_fischerOperator := ClassicalAnalysis.fischerInner_mul_left_eq_fischerOperator

@[deprecated ClassicalAnalysis.existsUnique_polarOperator_transpose_mul (since := "2026-12-02")]
alias existsUnique_polarOperator_transpose_mul := ClassicalAnalysis.existsUnique_polarOperator_transpose_mul

@[deprecated ClassicalAnalysis.twoRowSpecRight_kernelComp (since := "2026-12-02")]
alias twoRowSpecRight_kernelComp := ClassicalAnalysis.twoRowSpecRight_kernelComp

@[deprecated ClassicalAnalysis.eq_sum_fischerOperator_aeval_divX (since := "2026-12-02")]
alias eq_sum_fischerOperator_aeval_divX := ClassicalAnalysis.eq_sum_fischerOperator_aeval_divX

@[deprecated ClassicalAnalysis.exists_polarOperator_eq_mulLeft_mul (since := "2026-12-02")]
alias exists_polarOperator_eq_mulLeft_mul := ClassicalAnalysis.exists_polarOperator_eq_mulLeft_mul

@[deprecated ClassicalAnalysis.twoRowRank_lt_iff_twoRowDetPoly (since := "2026-12-02")]
alias twoRowRank_lt_iff_twoRowDetPoly := ClassicalAnalysis.twoRowRank_lt_iff_twoRowDetPoly

@[deprecated ClassicalAnalysis.idealSchar (since := "2026-12-02")]
alias idealSchar := ClassicalAnalysis.idealSchar

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_systemPolarSymbol (since := "2026-12-02")]
alias isWeightedHomogeneous_systemPolarSymbol := ClassicalAnalysis.isWeightedHomogeneous_systemPolarSymbol

@[deprecated ClassicalAnalysis.polyGauss_add_C_mul (since := "2026-12-02")]
alias polyGauss_add_C_mul := ClassicalAnalysis.polyGauss_add_C_mul

@[deprecated ClassicalAnalysis.finrank_scalarHomogeneous_closedForm (since := "2026-12-02")]
alias finrank_scalarHomogeneous_closedForm := ClassicalAnalysis.finrank_scalarHomogeneous_closedForm

@[deprecated ClassicalAnalysis.polarMonomialOperator (since := "2026-12-02")]
alias polarMonomialOperator := ClassicalAnalysis.polarMonomialOperator

@[deprecated ClassicalAnalysis.scalarLaplacian_planeIm (since := "2026-12-02")]
alias scalarLaplacian_planeIm := ClassicalAnalysis.scalarLaplacian_planeIm

@[deprecated ClassicalAnalysis.fischerInner_mul_X (since := "2026-12-02")]
alias fischerInner_mul_X := ClassicalAnalysis.fischerInner_mul_X

@[deprecated ClassicalAnalysis.fischerInner_self_eq_zero_iff (since := "2026-12-02")]
alias fischerInner_self_eq_zero_iff := ClassicalAnalysis.fischerInner_self_eq_zero_iff

@[deprecated ClassicalAnalysis.fischerBijectionMap_apply (since := "2026-12-02")]
alias fischerBijectionMap_apply := ClassicalAnalysis.fischerBijectionMap_apply

@[deprecated ClassicalAnalysis.kernelOp_sum (since := "2026-12-02")]
alias kernelOp_sum := ClassicalAnalysis.kernelOp_sum

@[deprecated ClassicalAnalysis.diagonalScaling_inv_comp (since := "2026-12-02")]
alias diagonalScaling_inv_comp := ClassicalAnalysis.diagonalScaling_inv_comp

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule_eq_harmonicSubmodule (since := "2026-12-02")]
alias scalarHarmonicSubmodule_eq_harmonicSubmodule := ClassicalAnalysis.scalarHarmonicSubmodule_eq_harmonicSubmodule

@[deprecated ClassicalAnalysis.eval_polarShiftPoly (since := "2026-12-02")]
alias eval_polarShiftPoly := ClassicalAnalysis.eval_polarShiftPoly

@[deprecated ClassicalAnalysis.minWeight (since := "2026-12-02")]
alias minWeight := ClassicalAnalysis.minWeight

@[deprecated ClassicalAnalysis.existsUnique_aeval_eq (since := "2026-12-02")]
alias existsUnique_aeval_eq := ClassicalAnalysis.existsUnique_aeval_eq

@[deprecated ClassicalAnalysis.minWeight_lt_of_mem_support_sub (since := "2026-12-02")]
alias minWeight_lt_of_mem_support_sub := ClassicalAnalysis.minWeight_lt_of_mem_support_sub

@[deprecated ClassicalAnalysis.mem_twoRowXSchar_fischerRelationKernel_iff (since := "2026-12-02")]
alias mem_twoRowXSchar_fischerRelationKernel_iff := ClassicalAnalysis.mem_twoRowXSchar_fischerRelationKernel_iff

@[deprecated ClassicalAnalysis.exists_det_evalMatrix_ne_zero (since := "2026-12-02")]
alias exists_det_evalMatrix_ne_zero := ClassicalAnalysis.exists_det_evalMatrix_ne_zero

@[deprecated ClassicalAnalysis.polarShiftPoly_eq_zero (since := "2026-12-02")]
alias polarShiftPoly_eq_zero := ClassicalAnalysis.polarShiftPoly_eq_zero

@[deprecated ClassicalAnalysis.polyGauss_X_mul (since := "2026-12-02")]
alias polyGauss_X_mul := ClassicalAnalysis.polyGauss_X_mul

@[deprecated ClassicalAnalysis.sum_C_mul_X_sq_ne_zero (since := "2026-12-02")]
alias sum_C_mul_X_sq_ne_zero := ClassicalAnalysis.sum_C_mul_X_sq_ne_zero

@[deprecated ClassicalAnalysis.fischerInnerBilin (since := "2026-12-02")]
alias fischerInnerBilin := ClassicalAnalysis.fischerInnerBilin

@[deprecated ClassicalAnalysis.isobaric_reciprocal_pair (since := "2026-12-02")]
alias isobaric_reciprocal_pair := ClassicalAnalysis.isobaric_reciprocal_pair

@[deprecated ClassicalAnalysis.fischerInner_scalarRadiusSq_pow_mul (since := "2026-12-02")]
alias fischerInner_scalarRadiusSq_pow_mul := ClassicalAnalysis.fischerInner_scalarRadiusSq_pow_mul

@[deprecated ClassicalAnalysis.linearIndependent_iff_det_systemMatrix_ne_zero (since := "2026-12-02")]
alias linearIndependent_iff_det_systemMatrix_ne_zero := ClassicalAnalysis.linearIndependent_iff_det_systemMatrix_ne_zero

@[deprecated ClassicalAnalysis.exists_finset_isobaricRelations_solutions (since := "2026-12-02")]
alias exists_finset_isobaricRelations_solutions := ClassicalAnalysis.exists_finset_isobaricRelations_solutions

@[deprecated ClassicalAnalysis.twoRowXiSchar_eq (since := "2026-12-02")]
alias twoRowXiSchar_eq := ClassicalAnalysis.twoRowXiSchar_eq

@[deprecated ClassicalAnalysis.eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero (since := "2026-12-02")]
alias eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero := ClassicalAnalysis.eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero

@[deprecated ClassicalAnalysis.natCard_scalarHarmonicBasisIndex (since := "2026-12-02")]
alias natCard_scalarHarmonicBasisIndex := ClassicalAnalysis.natCard_scalarHarmonicBasisIndex

@[deprecated ClassicalAnalysis.fischerRelationA (since := "2026-12-02")]
alias fischerRelationA := ClassicalAnalysis.fischerRelationA

@[deprecated ClassicalAnalysis.rename_sumComm_twoRowUnitKernel (since := "2026-12-02")]
alias rename_sumComm_twoRowUnitKernel := ClassicalAnalysis.rename_sumComm_twoRowUnitKernel

@[deprecated ClassicalAnalysis.harmonicProjectionCoefficient_succ (since := "2026-12-02")]
alias harmonicProjectionCoefficient_succ := ClassicalAnalysis.harmonicProjectionCoefficient_succ

@[deprecated ClassicalAnalysis.twoRowXiSchar_fischerRelationKernel_le (since := "2026-12-02")]
alias twoRowXiSchar_fischerRelationKernel_le := ClassicalAnalysis.twoRowXiSchar_fischerRelationKernel_le

@[deprecated ClassicalAnalysis.scalarHarmonicProjection_of_mem (since := "2026-12-02")]
alias scalarHarmonicProjection_of_mem := ClassicalAnalysis.scalarHarmonicProjection_of_mem

@[deprecated ClassicalAnalysis.le_of_prod_descFactorial_ne_zero (since := "2026-12-02")]
alias le_of_prod_descFactorial_ne_zero := ClassicalAnalysis.le_of_prod_descFactorial_ne_zero

@[deprecated ClassicalAnalysis.exists_monomial_forall_polarOperator_ne_zero (since := "2026-12-02")]
alias exists_monomial_forall_polarOperator_ne_zero := ClassicalAnalysis.exists_monomial_forall_polarOperator_ne_zero

@[deprecated ClassicalAnalysis.fischerInner_eq_bilinFischer (since := "2026-12-02")]
alias fischerInner_eq_bilinFischer := ClassicalAnalysis.fischerInner_eq_bilinFischer

@[deprecated ClassicalAnalysis.twoRowSpecRight_rename_sumComm (since := "2026-12-02")]
alias twoRowSpecRight_rename_sumComm := ClassicalAnalysis.twoRowSpecRight_rename_sumComm

@[deprecated ClassicalAnalysis.mem_range_scalarLaplacian_of_isHomogeneous (since := "2026-12-02")]
alias mem_range_scalarLaplacian_of_isHomogeneous := ClassicalAnalysis.mem_range_scalarLaplacian_of_isHomogeneous

@[deprecated ClassicalAnalysis.eval_kernelOp (since := "2026-12-02")]
alias eval_kernelOp := ClassicalAnalysis.eval_kernelOp

@[deprecated ClassicalAnalysis.ScalarHarmonic (since := "2026-12-02")]
alias ScalarHarmonic := ClassicalAnalysis.ScalarHarmonic

@[deprecated ClassicalAnalysis.isobaricFischerGram_aeval_divX (since := "2026-12-02")]
alias isobaricFischerGram_aeval_divX := ClassicalAnalysis.isobaricFischerGram_aeval_divX

@[deprecated ClassicalAnalysis.support_subset_iff_isWeightedHomogeneous (since := "2026-12-02")]
alias support_subset_iff_isWeightedHomogeneous := ClassicalAnalysis.support_subset_iff_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.scalarHarmonicFischerComponent_of_harmonic (since := "2026-12-02")]
alias scalarHarmonicFischerComponent_of_harmonic := ClassicalAnalysis.scalarHarmonicFischerComponent_of_harmonic

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule (since := "2026-12-02")]
alias scalarHarmonicSubmodule := ClassicalAnalysis.scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.fischerInner_sum_left (since := "2026-12-02")]
alias fischerInner_sum_left := ClassicalAnalysis.fischerInner_sum_left

@[deprecated ClassicalAnalysis.exists_polarOperator_eq_prod_ne_zero (since := "2026-12-02")]
alias exists_polarOperator_eq_prod_ne_zero := ClassicalAnalysis.exists_polarOperator_eq_prod_ne_zero

@[deprecated ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous (since := "2026-12-02")]
alias existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous := ClassicalAnalysis.existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.pderivEnd_pairwise (since := "2026-12-02")]
alias pderivEnd_pairwise := ClassicalAnalysis.pderivEnd_pairwise

@[deprecated ClassicalAnalysis.fischerRelationB (since := "2026-12-02")]
alias fischerRelationB := ClassicalAnalysis.fischerRelationB

@[deprecated ClassicalAnalysis.exists_fischer_decomposition_all (since := "2026-12-02")]
alias exists_fischer_decomposition_all := ClassicalAnalysis.exists_fischer_decomposition_all

@[deprecated ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self (since := "2026-12-02")]
alias exists_polynomial_fischerNormalOperator_eq_self := ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq_self

@[deprecated ClassicalAnalysis.mem_extraSchar (since := "2026-12-02")]
alias mem_extraSchar := ClassicalAnalysis.mem_extraSchar

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_succ_eq_factorial (since := "2026-12-02")]
alias finrank_scalarHarmonic_succ_eq_factorial := ClassicalAnalysis.finrank_scalarHarmonic_succ_eq_factorial

@[deprecated ClassicalAnalysis.diagonalScaling_X (since := "2026-12-02")]
alias diagonalScaling_X := ClassicalAnalysis.diagonalScaling_X

@[deprecated ClassicalAnalysis.isFischerReciprocal_polarOperator (since := "2026-12-02")]
alias isFischerReciprocal_polarOperator := ClassicalAnalysis.isFischerReciprocal_polarOperator

@[deprecated ClassicalAnalysis.IsFischerReciprocal.restrict (since := "2026-12-02")]
alias IsFischerReciprocal.restrict := ClassicalAnalysis.IsFischerReciprocal.restrict

@[deprecated ClassicalAnalysis.exists_abs_polyEval_le_norm_pow (since := "2026-12-02")]
alias exists_abs_polyEval_le_norm_pow := ClassicalAnalysis.exists_abs_polyEval_le_norm_pow

@[deprecated ClassicalAnalysis.exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero (since := "2026-12-02")]
alias exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero := ClassicalAnalysis.exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero

@[deprecated ClassicalAnalysis.coeff_zero_fischerOperator (since := "2026-12-02")]
alias coeff_zero_fischerOperator := ClassicalAnalysis.coeff_zero_fischerOperator

@[deprecated ClassicalAnalysis.pderiv_X_mul_sub (since := "2026-12-02")]
alias pderiv_X_mul_sub := ClassicalAnalysis.pderiv_X_mul_sub

@[deprecated ClassicalAnalysis.exists_polynomial_isobaricFischerGram_eq (since := "2026-12-02")]
alias exists_polynomial_isobaricFischerGram_eq := ClassicalAnalysis.exists_polynomial_isobaricFischerGram_eq

@[deprecated ClassicalAnalysis.systemOp_isFischerReciprocal (since := "2026-12-02")]
alias systemOp_isFischerReciprocal := ClassicalAnalysis.systemOp_isFischerReciprocal

@[deprecated ClassicalAnalysis.twoRowSpecLeft_rename_sumComm (since := "2026-12-02")]
alias twoRowSpecLeft_rename_sumComm := ClassicalAnalysis.twoRowSpecLeft_rename_sumComm

@[deprecated ClassicalAnalysis.xPart (since := "2026-12-02")]
alias xPart := ClassicalAnalysis.xPart

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule_zero_eq_bot (since := "2026-12-02")]
alias scalarHarmonicSubmodule_zero_eq_bot := ClassicalAnalysis.scalarHarmonicSubmodule_zero_eq_bot

@[deprecated ClassicalAnalysis.polarLeft (since := "2026-12-02")]
alias polarLeft := ClassicalAnalysis.polarLeft

@[deprecated ClassicalAnalysis.muIdx (since := "2026-12-02")]
alias muIdx := ClassicalAnalysis.muIdx

@[deprecated ClassicalAnalysis.fischerRelationB_eq_aeval (since := "2026-12-02")]
alias fischerRelationB_eq_aeval := ClassicalAnalysis.fischerRelationB_eq_aeval

@[deprecated ClassicalAnalysis.eval_eq_coeff_zero_fischerOperator_unitKernel (since := "2026-12-02")]
alias eval_eq_coeff_zero_fischerOperator_unitKernel := ClassicalAnalysis.eval_eq_coeff_zero_fischerOperator_unitKernel

@[deprecated ClassicalAnalysis.isCompl_span_iInf_ker_fischerOperator (since := "2026-12-02")]
alias isCompl_span_iInf_ker_fischerOperator := ClassicalAnalysis.isCompl_span_iInf_ker_fischerOperator

@[deprecated ClassicalAnalysis.twoRowRep (since := "2026-12-02")]
alias twoRowRep := ClassicalAnalysis.twoRowRep

@[deprecated ClassicalAnalysis.polarOperator (since := "2026-12-02")]
alias polarOperator := ClassicalAnalysis.polarOperator

@[deprecated ClassicalAnalysis.eq_sum_monomial_coeff_of_support_subset (since := "2026-12-02")]
alias eq_sum_monomial_coeff_of_support_subset := ClassicalAnalysis.eq_sum_monomial_coeff_of_support_subset

@[deprecated ClassicalAnalysis.harmonicProjectionDenominator (since := "2026-12-02")]
alias harmonicProjectionDenominator := ClassicalAnalysis.harmonicProjectionDenominator

@[deprecated ClassicalAnalysis.sumElim_polarLeft_polarRight (since := "2026-12-02")]
alias sumElim_polarLeft_polarRight := ClassicalAnalysis.sumElim_polarLeft_polarRight

@[deprecated ClassicalAnalysis.polarOperator_X_mul_X (since := "2026-12-02")]
alias polarOperator_X_mul_X := ClassicalAnalysis.polarOperator_X_mul_X

@[deprecated ClassicalAnalysis.fischerInnerBilin_apply (since := "2026-12-02")]
alias fischerInnerBilin_apply := ClassicalAnalysis.fischerInnerBilin_apply

@[deprecated ClassicalAnalysis.mem_span_of_forall_fischerOperator_eq_zero_of_isWeightedHomogeneous (since := "2026-12-02")]
alias mem_span_of_forall_fischerOperator_eq_zero_of_isWeightedHomogeneous := ClassicalAnalysis.mem_span_of_forall_fischerOperator_eq_zero_of_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.iSup_radialHarmonicPiece (since := "2026-12-02")]
alias iSup_radialHarmonicPiece := ClassicalAnalysis.iSup_radialHarmonicPiece

@[deprecated ClassicalAnalysis.eq_fischerDetKernel (since := "2026-12-02")]
alias eq_fischerDetKernel := ClassicalAnalysis.eq_fischerDetKernel

@[deprecated ClassicalAnalysis.scalarHomogeneousModuleFinite (since := "2026-12-02")]
alias scalarHomogeneousModuleFinite := ClassicalAnalysis.scalarHomogeneousModuleFinite

@[deprecated ClassicalAnalysis.existsUnique_isobaric_system_fischerOperator_eq (since := "2026-12-02")]
alias existsUnique_isobaric_system_fischerOperator_eq := ClassicalAnalysis.existsUnique_isobaric_system_fischerOperator_eq

@[deprecated ClassicalAnalysis.isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous (since := "2026-12-02")]
alias isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous := ClassicalAnalysis.isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.finiteDimensional_twoRowXiSchar (since := "2026-12-02")]
alias finiteDimensional_twoRowXiSchar := ClassicalAnalysis.finiteDimensional_twoRowXiSchar

@[deprecated ClassicalAnalysis.idealOp_isFischerReciprocal (since := "2026-12-02")]
alias idealOp_isFischerReciprocal := ClassicalAnalysis.idealOp_isFischerReciprocal

@[deprecated ClassicalAnalysis.signedForm (since := "2026-12-02")]
alias signedForm := ClassicalAnalysis.signedForm

@[deprecated ClassicalAnalysis.twoRowXiSchar_eq_span_of_twoRowRank_eq (since := "2026-12-02")]
alias twoRowXiSchar_eq_span_of_twoRowRank_eq := ClassicalAnalysis.twoRowXiSchar_eq_span_of_twoRowRank_eq

@[deprecated ClassicalAnalysis.twoRowXSchar_eq (since := "2026-12-02")]
alias twoRowXSchar_eq := ClassicalAnalysis.twoRowXSchar_eq

@[deprecated ClassicalAnalysis.unitaryFourier_polyEval_mul_gaussian (since := "2026-12-02")]
alias unitaryFourier_polyEval_mul_gaussian := ClassicalAnalysis.unitaryFourier_polyEval_mul_gaussian

@[deprecated ClassicalAnalysis.fischerInner_kernelOp (since := "2026-12-02")]
alias fischerInner_kernelOp := ClassicalAnalysis.fischerInner_kernelOp

@[deprecated ClassicalAnalysis.lowestComponent_isWeightedHomogeneous (since := "2026-12-02")]
alias lowestComponent_isWeightedHomogeneous := ClassicalAnalysis.lowestComponent_isWeightedHomogeneous

@[deprecated ClassicalAnalysis.homogeneousComponent_scalarLaplacian (since := "2026-12-02")]
alias homogeneousComponent_scalarLaplacian := ClassicalAnalysis.homogeneousComponent_scalarLaplacian

@[deprecated ClassicalAnalysis.scalarHarmonic_pderiv (since := "2026-12-02")]
alias scalarHarmonic_pderiv := ClassicalAnalysis.scalarHarmonic_pderiv

@[deprecated ClassicalAnalysis.exists_twoRowRep_mem_iff (since := "2026-12-02")]
alias exists_twoRowRep_mem_iff := ClassicalAnalysis.exists_twoRowRep_mem_iff

@[deprecated ClassicalAnalysis.scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (since := "2026-12-02")]
alias scalarLaplacian_eq_zero_of_isHomogeneous_lt_two := ClassicalAnalysis.scalarLaplacian_eq_zero_of_isHomogeneous_lt_two

@[deprecated ClassicalAnalysis.fischerNormalOperator_mem_span (since := "2026-12-02")]
alias fischerNormalOperator_mem_span := ClassicalAnalysis.fischerNormalOperator_mem_span

@[deprecated ClassicalAnalysis.integrable_ofReal_polyGauss (since := "2026-12-02")]
alias integrable_ofReal_polyGauss := ClassicalAnalysis.integrable_ofReal_polyGauss

@[deprecated ClassicalAnalysis.continuous_polyEval (since := "2026-12-02")]
alias continuous_polyEval := ClassicalAnalysis.continuous_polyEval

@[deprecated ClassicalAnalysis.mem_scalarHarmonicSubmodule (since := "2026-12-02")]
alias mem_scalarHarmonicSubmodule := ClassicalAnalysis.mem_scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.rename_sumComm_twoRowRep (since := "2026-12-02")]
alias rename_sumComm_twoRowRep := ClassicalAnalysis.rename_sumComm_twoRowRep

@[deprecated ClassicalAnalysis.twoRowSpecRight_twoRowRep (since := "2026-12-02")]
alias twoRowSpecRight_twoRowRep := ClassicalAnalysis.twoRowSpecRight_twoRowRep

@[deprecated ClassicalAnalysis.existsUnique_isobaric_fischerOperator_eq (since := "2026-12-02")]
alias existsUnique_isobaric_fischerOperator_eq := ClassicalAnalysis.existsUnique_isobaric_fischerOperator_eq

@[deprecated ClassicalAnalysis.planeRe_zero (since := "2026-12-02")]
alias planeRe_zero := ClassicalAnalysis.planeRe_zero

@[deprecated ClassicalAnalysis.fischerKernelPiece (since := "2026-12-02")]
alias fischerKernelPiece := ClassicalAnalysis.fischerKernelPiece

@[deprecated ClassicalAnalysis.kernelOp_kernelComp_swap_left (since := "2026-12-02")]
alias kernelOp_kernelComp_swap_left := ClassicalAnalysis.kernelOp_kernelComp_swap_left

@[deprecated ClassicalAnalysis.twoRowRank_twoRowRep_eq_iff (since := "2026-12-02")]
alias twoRowRank_twoRowRep_eq_iff := ClassicalAnalysis.twoRowRank_twoRowRep_eq_iff

@[deprecated ClassicalAnalysis.existsUnique_kernel_reciprocal_pair (since := "2026-12-02")]
alias existsUnique_kernel_reciprocal_pair := ClassicalAnalysis.existsUnique_kernel_reciprocal_pair

@[deprecated ClassicalAnalysis.scalarHarmonicSubmodule_ne_bot_of_le (since := "2026-12-02")]
alias scalarHarmonicSubmodule_ne_bot_of_le := ClassicalAnalysis.scalarHarmonicSubmodule_ne_bot_of_le

@[deprecated ClassicalAnalysis.range_fischerRelationA (since := "2026-12-02")]
alias range_fischerRelationA := ClassicalAnalysis.range_fischerRelationA

@[deprecated ClassicalAnalysis.mul_pseudoScaling_pow_four (since := "2026-12-02")]
alias mul_pseudoScaling_pow_four := ClassicalAnalysis.mul_pseudoScaling_pow_four

@[deprecated ClassicalAnalysis.exists_polynomial_projection (since := "2026-12-02")]
alias exists_polynomial_projection := ClassicalAnalysis.exists_polynomial_projection

@[deprecated ClassicalAnalysis.fischerWeight_add_single (since := "2026-12-02")]
alias fischerWeight_add_single := ClassicalAnalysis.fischerWeight_add_single

@[deprecated ClassicalAnalysis.fischerOperator_aeval_fischerNormalOperator_eq (since := "2026-12-02")]
alias fischerOperator_aeval_fischerNormalOperator_eq := ClassicalAnalysis.fischerOperator_aeval_fischerNormalOperator_eq

@[deprecated ClassicalAnalysis.mem_fischerKernelPiece (since := "2026-12-02")]
alias mem_fischerKernelPiece := ClassicalAnalysis.mem_fischerKernelPiece

@[deprecated ClassicalAnalysis.ker_scalarLaplacian_pow_inf_homogeneous (since := "2026-12-02")]
alias ker_scalarLaplacian_pow_inf_homogeneous := ClassicalAnalysis.ker_scalarLaplacian_pow_inf_homogeneous

@[deprecated ClassicalAnalysis.systemScharF (since := "2026-12-02")]
alias systemScharF := ClassicalAnalysis.systemScharF

@[deprecated ClassicalAnalysis.fischerOperator_eq_of_fischerNormalOperator_eq (since := "2026-12-02")]
alias fischerOperator_eq_of_fischerNormalOperator_eq := ClassicalAnalysis.fischerOperator_eq_of_fischerNormalOperator_eq

@[deprecated ClassicalAnalysis.polarOperator_one (since := "2026-12-02")]
alias polarOperator_one := ClassicalAnalysis.polarOperator_one

@[deprecated ClassicalAnalysis.aeval_apply_comm (since := "2026-12-02")]
alias aeval_apply_comm := ClassicalAnalysis.aeval_apply_comm

@[deprecated ClassicalAnalysis.planeIm_zero (since := "2026-12-02")]
alias planeIm_zero := ClassicalAnalysis.planeIm_zero

@[deprecated ClassicalAnalysis.fourier_polyGauss_add_C_mul (since := "2026-12-02")]
alias fourier_polyGauss_add_C_mul := ClassicalAnalysis.fourier_polyGauss_add_C_mul

@[deprecated ClassicalAnalysis.linearIndependent_planePow (since := "2026-12-02")]
alias linearIndependent_planePow := ClassicalAnalysis.linearIndependent_planePow

@[deprecated ClassicalAnalysis.twoRowSpecRight_mem_twoRowXSchar (since := "2026-12-02")]
alias twoRowSpecRight_mem_twoRowXSchar := ClassicalAnalysis.twoRowSpecRight_mem_twoRowXSchar

@[deprecated ClassicalAnalysis.fischerInner_comm (since := "2026-12-02")]
alias fischerInner_comm := ClassicalAnalysis.fischerInner_comm

@[deprecated ClassicalAnalysis.exists_kernel_iff (since := "2026-12-02")]
alias exists_kernel_iff := ClassicalAnalysis.exists_kernel_iff

@[deprecated ClassicalAnalysis.idealOpA_apply (since := "2026-12-02")]
alias idealOpA_apply := ClassicalAnalysis.idealOpA_apply

@[deprecated ClassicalAnalysis.rename_sumComm_systemPolarSymbol (since := "2026-12-02")]
alias rename_sumComm_systemPolarSymbol := ClassicalAnalysis.rename_sumComm_systemPolarSymbol

@[deprecated ClassicalAnalysis.det_fischerGram_ne_zero (since := "2026-12-02")]
alias det_fischerGram_ne_zero := ClassicalAnalysis.det_fischerGram_ne_zero

@[deprecated ClassicalAnalysis.fischerInner_scalarHarmonic_eq_zero (since := "2026-12-02")]
alias fischerInner_scalarHarmonic_eq_zero := ClassicalAnalysis.fischerInner_scalarHarmonic_eq_zero

@[deprecated ClassicalAnalysis.scalarHarmonicFischer_components_unique (since := "2026-12-02")]
alias scalarHarmonicFischer_components_unique := ClassicalAnalysis.scalarHarmonicFischer_components_unique

@[deprecated ClassicalAnalysis.apply_aeval_of_comm (since := "2026-12-02")]
alias apply_aeval_of_comm := ClassicalAnalysis.apply_aeval_of_comm

@[deprecated ClassicalAnalysis.fischerInner_scalarRadiusSq_mul (since := "2026-12-02")]
alias fischerInner_scalarRadiusSq_mul := ClassicalAnalysis.fischerInner_scalarRadiusSq_mul

@[deprecated ClassicalAnalysis.polarRight_swap (since := "2026-12-02")]
alias polarRight_swap := ClassicalAnalysis.polarRight_swap

@[deprecated ClassicalAnalysis.exists_sub_scalarHarmonicProjection_eq_mul (since := "2026-12-02")]
alias exists_sub_scalarHarmonicProjection_eq_mul := ClassicalAnalysis.exists_sub_scalarHarmonicProjection_eq_mul

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_aeval_monomial_of_mem (since := "2026-12-02")]
alias isWeightedHomogeneous_aeval_monomial_of_mem := ClassicalAnalysis.isWeightedHomogeneous_aeval_monomial_of_mem

@[deprecated ClassicalAnalysis.polarOperator_systemPolarSymbol_extraSum (since := "2026-12-02")]
alias polarOperator_systemPolarSymbol_extraSum := ClassicalAnalysis.polarOperator_systemPolarSymbol_extraSum

@[deprecated ClassicalAnalysis.scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule (since := "2026-12-02")]
alias scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule := ClassicalAnalysis.scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule

@[deprecated ClassicalAnalysis.fischerRelationBA (since := "2026-12-02")]
alias fischerRelationBA := ClassicalAnalysis.fischerRelationBA

@[deprecated ClassicalAnalysis.coe_aeval_of_coe_apply (since := "2026-12-02")]
alias coe_aeval_of_coe_apply := ClassicalAnalysis.coe_aeval_of_coe_apply

@[deprecated ClassicalAnalysis.twoRowDetMatrix_twoRowRep (since := "2026-12-02")]
alias twoRowDetMatrix_twoRowRep := ClassicalAnalysis.twoRowDetMatrix_twoRowRep

@[deprecated ClassicalAnalysis.polarOperator_sub (since := "2026-12-02")]
alias polarOperator_sub := ClassicalAnalysis.polarOperator_sub

@[deprecated ClassicalAnalysis.fischerOperator_signedForm (since := "2026-12-02")]
alias fischerOperator_signedForm := ClassicalAnalysis.fischerOperator_signedForm

@[deprecated ClassicalAnalysis.exists_fischerRelationA_eq_iff (since := "2026-12-02")]
alias exists_fischerRelationA_eq_iff := ClassicalAnalysis.exists_fischerRelationA_eq_iff

@[deprecated ClassicalAnalysis.eval_det_systemMatrix (since := "2026-12-02")]
alias eval_det_systemMatrix := ClassicalAnalysis.eval_det_systemMatrix

@[deprecated ClassicalAnalysis.coeff_fischerOperator_monomial_tsub (since := "2026-12-02")]
alias coeff_fischerOperator_monomial_tsub := ClassicalAnalysis.coeff_fischerOperator_monomial_tsub

@[deprecated ClassicalAnalysis.integrable_norm_rpow_neg_polyEval_smul (since := "2026-12-02")]
alias integrable_norm_rpow_neg_polyEval_smul := ClassicalAnalysis.integrable_norm_rpow_neg_polyEval_smul

@[deprecated ClassicalAnalysis.kernelOpHom (since := "2026-12-02")]
alias kernelOpHom := ClassicalAnalysis.kernelOpHom

@[deprecated ClassicalAnalysis.pderivEnd_commute (since := "2026-12-02")]
alias pderivEnd_commute := ClassicalAnalysis.pderivEnd_commute

@[deprecated ClassicalAnalysis.lowestComponent_ne_zero (since := "2026-12-02")]
alias lowestComponent_ne_zero := ClassicalAnalysis.lowestComponent_ne_zero

@[deprecated ClassicalAnalysis.extraSchar (since := "2026-12-02")]
alias extraSchar := ClassicalAnalysis.extraSchar

@[deprecated ClassicalAnalysis.fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero (since := "2026-12-02")]
alias fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero := ClassicalAnalysis.fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero

@[deprecated ClassicalAnalysis.aeval_divX_apply_eq (since := "2026-12-02")]
alias aeval_divX_apply_eq := ClassicalAnalysis.aeval_divX_apply_eq

@[deprecated ClassicalAnalysis.polarMonomialOperator_monomial (since := "2026-12-02")]
alias polarMonomialOperator_monomial := ClassicalAnalysis.polarMonomialOperator_monomial

@[deprecated ClassicalAnalysis.polarRight_add_single_inr (since := "2026-12-02")]
alias polarRight_add_single_inr := ClassicalAnalysis.polarRight_add_single_inr

@[deprecated ClassicalAnalysis.polarOperator_C (since := "2026-12-02")]
alias polarOperator_C := ClassicalAnalysis.polarOperator_C

@[deprecated ClassicalAnalysis.idealOpB (since := "2026-12-02")]
alias idealOpB := ClassicalAnalysis.idealOpB

@[deprecated ClassicalAnalysis.polarOperator_monomial_ne_zero_iff (since := "2026-12-02")]
alias polarOperator_monomial_ne_zero_iff := ClassicalAnalysis.polarOperator_monomial_ne_zero_iff

@[deprecated ClassicalAnalysis.fischerInner_X_mul_pderiv (since := "2026-12-02")]
alias fischerInner_X_mul_pderiv := ClassicalAnalysis.fischerInner_X_mul_pderiv

@[deprecated ClassicalAnalysis.finrank_scalarHarmonic_two_dim (since := "2026-12-02")]
alias finrank_scalarHarmonic_two_dim := ClassicalAnalysis.finrank_scalarHarmonic_two_dim

@[deprecated ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq (since := "2026-12-02")]
alias exists_polynomial_fischerNormalOperator_eq := ClassicalAnalysis.exists_polynomial_fischerNormalOperator_eq

@[deprecated ClassicalAnalysis.coeff_polarOperator_eq_sum (since := "2026-12-02")]
alias coeff_polarOperator_eq_sum := ClassicalAnalysis.coeff_polarOperator_eq_sum

@[deprecated ClassicalAnalysis.existsUnique_isobaric_decomposition (since := "2026-12-02")]
alias existsUnique_isobaric_decomposition := ClassicalAnalysis.existsUnique_isobaric_decomposition

@[deprecated ClassicalAnalysis.forall_isWeightedHomogeneous_mul_iff (since := "2026-12-02")]
alias forall_isWeightedHomogeneous_mul_iff := ClassicalAnalysis.forall_isWeightedHomogeneous_mul_iff

@[deprecated ClassicalAnalysis.idealOpB_extraSum (since := "2026-12-02")]
alias idealOpB_extraSum := ClassicalAnalysis.idealOpB_extraSum

@[deprecated ClassicalAnalysis.two_le_degreeOf_scalarRadiusSq (since := "2026-12-02")]
alias two_le_degreeOf_scalarRadiusSq := ClassicalAnalysis.two_le_degreeOf_scalarRadiusSq

@[deprecated ClassicalAnalysis.scalarHarmonicProjection (since := "2026-12-02")]
alias scalarHarmonicProjection := ClassicalAnalysis.scalarHarmonicProjection

@[deprecated ClassicalAnalysis.fischerDetKernel_eq_sum (since := "2026-12-02")]
alias fischerDetKernel_eq_sum := ClassicalAnalysis.fischerDetKernel_eq_sum

@[deprecated ClassicalAnalysis.forall_isWeightedHomogeneous_fischerOperator_iff (since := "2026-12-02")]
alias forall_isWeightedHomogeneous_fischerOperator_iff := ClassicalAnalysis.forall_isWeightedHomogeneous_fischerOperator_iff

@[deprecated ClassicalAnalysis.twoRowXSchar_fischerDetKernel_le (since := "2026-12-02")]
alias twoRowXSchar_fischerDetKernel_le := ClassicalAnalysis.twoRowXSchar_fischerDetKernel_le

@[deprecated ClassicalAnalysis.twoRowXSchar_sup_inf_ker_kernelOp (since := "2026-12-02")]
alias twoRowXSchar_sup_inf_ker_kernelOp := ClassicalAnalysis.twoRowXSchar_sup_inf_ker_kernelOp

@[deprecated ClassicalAnalysis.systemOpA (since := "2026-12-02")]
alias systemOpA := ClassicalAnalysis.systemOpA

@[deprecated ClassicalAnalysis.radialLaplacianIterateConstant_ne_zero (since := "2026-12-02")]
alias radialLaplacianIterateConstant_ne_zero := ClassicalAnalysis.radialLaplacianIterateConstant_ne_zero

@[deprecated ClassicalAnalysis.polyGauss (since := "2026-12-02")]
alias polyGauss := ClassicalAnalysis.polyGauss

@[deprecated ClassicalAnalysis.twoRowSpecRight_smul (since := "2026-12-02")]
alias twoRowSpecRight_smul := ClassicalAnalysis.twoRowSpecRight_smul

@[deprecated ClassicalAnalysis.fischerOperator_eq_zero_of_weight_lt (since := "2026-12-02")]
alias fischerOperator_eq_zero_of_weight_lt := ClassicalAnalysis.fischerOperator_eq_zero_of_weight_lt

@[deprecated ClassicalAnalysis.exists_scalarAlmansi_of_isHomogeneous (since := "2026-12-02")]
alias exists_scalarAlmansi_of_isHomogeneous := ClassicalAnalysis.exists_scalarAlmansi_of_isHomogeneous

@[deprecated ClassicalAnalysis.fischerNullOrth (since := "2026-12-02")]
alias fischerNullOrth := ClassicalAnalysis.fischerNullOrth

@[deprecated ClassicalAnalysis.fischer_decomposition_unique (since := "2026-12-02")]
alias fischer_decomposition_unique := ClassicalAnalysis.fischer_decomposition_unique

@[deprecated ClassicalAnalysis.twoRowRightExps (since := "2026-12-02")]
alias twoRowRightExps := ClassicalAnalysis.twoRowRightExps

@[deprecated ClassicalAnalysis.fischerInner_add_left (since := "2026-12-02")]
alias fischerInner_add_left := ClassicalAnalysis.fischerInner_add_left

@[deprecated ClassicalAnalysis.exists_finset_isobaricRelations (since := "2026-12-02")]
alias exists_finset_isobaricRelations := ClassicalAnalysis.exists_finset_isobaricRelations

@[deprecated ClassicalAnalysis.exists_polynomial_fischerRelation_decomposition (since := "2026-12-02")]
alias exists_polynomial_fischerRelation_decomposition := ClassicalAnalysis.exists_polynomial_fischerRelation_decomposition

@[deprecated ClassicalAnalysis.fischerRelationBA_apply (since := "2026-12-02")]
alias fischerRelationBA_apply := ClassicalAnalysis.fischerRelationBA_apply

@[deprecated ClassicalAnalysis.finrank_map_kernelOp (since := "2026-12-02")]
alias finrank_map_kernelOp := ClassicalAnalysis.finrank_map_kernelOp

@[deprecated ClassicalAnalysis.planeIm (since := "2026-12-02")]
alias planeIm := ClassicalAnalysis.planeIm

@[deprecated ClassicalAnalysis.finiteDimensional_idealSchar (since := "2026-12-02")]
alias finiteDimensional_idealSchar := ClassicalAnalysis.finiteDimensional_idealSchar

@[deprecated ClassicalAnalysis.fischerOperator_sum_apply (since := "2026-12-02")]
alias fischerOperator_sum_apply := ClassicalAnalysis.fischerOperator_sum_apply

@[deprecated ClassicalAnalysis.coe_aeval_fischerNormalOperatorOn (since := "2026-12-02")]
alias coe_aeval_fischerNormalOperatorOn := ClassicalAnalysis.coe_aeval_fischerNormalOperatorOn

@[deprecated ClassicalAnalysis.kernelOp_kernelComp (since := "2026-12-02")]
alias kernelOp_kernelComp := ClassicalAnalysis.kernelOp_kernelComp

@[deprecated ClassicalAnalysis.isWeightedHomogeneous_extraSum (since := "2026-12-02")]
alias isWeightedHomogeneous_extraSum := ClassicalAnalysis.isWeightedHomogeneous_extraSum

@[deprecated ClassicalAnalysis.finrank_scalarHarmonicSubmodule_two (since := "2026-12-02")]
alias finrank_scalarHarmonicSubmodule_two := ClassicalAnalysis.finrank_scalarHarmonicSubmodule_two

@[deprecated ClassicalAnalysis.homogeneousComponent_scalarRadiusSq_pow_mul (since := "2026-12-02")]
alias homogeneousComponent_scalarRadiusSq_pow_mul := ClassicalAnalysis.homogeneousComponent_scalarRadiusSq_pow_mul

@[deprecated ClassicalAnalysis.derivationWeight_zero_left (since := "2026-12-02")]
alias derivationWeight_zero_left := ClassicalAnalysis.derivationWeight_zero_left

@[deprecated ClassicalAnalysis.eval_kernelOp_eq_coeff_zero_fischerOperator (since := "2026-12-02")]
alias eval_kernelOp_eq_coeff_zero_fischerOperator := ClassicalAnalysis.eval_kernelOp_eq_coeff_zero_fischerOperator

@[deprecated ClassicalAnalysis.linearIndependent_scalarHarmonicProjection (since := "2026-12-02")]
alias linearIndependent_scalarHarmonicProjection := ClassicalAnalysis.linearIndependent_scalarHarmonicProjection

@[deprecated ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic (since := "2026-12-02")]
alias scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic := ClassicalAnalysis.scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic

@[deprecated ClassicalAnalysis.pseudoLaplacian_apply (since := "2026-12-02")]
alias pseudoLaplacian_apply := ClassicalAnalysis.pseudoLaplacian_apply

@[deprecated ClassicalAnalysis.kernelOp_apply (since := "2026-12-02")]
alias kernelOp_apply := ClassicalAnalysis.kernelOp_apply

@[deprecated ClassicalAnalysis.coeff_unitKernel (since := "2026-12-02")]
alias coeff_unitKernel := ClassicalAnalysis.coeff_unitKernel

@[deprecated ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff (since := "2026-12-02")]
alias mem_twoRowXiSchar_fischerRelationKernel_iff := ClassicalAnalysis.mem_twoRowXiSchar_fischerRelationKernel_iff

@[deprecated ClassicalAnalysis.coeff_sum_C_mul_X_sq (since := "2026-12-02")]
alias coeff_sum_C_mul_X_sq := ClassicalAnalysis.coeff_sum_C_mul_X_sq

@[deprecated ClassicalAnalysis.fischerOperator_aeval_monomial_eq_C (since := "2026-12-02")]
alias fischerOperator_aeval_monomial_eq_C := ClassicalAnalysis.fischerOperator_aeval_monomial_eq_C

@[deprecated ClassicalAnalysis.coeff_fischerOperator_monomial (since := "2026-12-02")]
alias coeff_fischerOperator_monomial := ClassicalAnalysis.coeff_fischerOperator_monomial

@[deprecated ClassicalAnalysis.planeRe (since := "2026-12-02")]
alias planeRe := ClassicalAnalysis.planeRe

@[deprecated ClassicalAnalysis.fourierPolyGauss (since := "2026-12-02")]
alias fourierPolyGauss := ClassicalAnalysis.fourierPolyGauss

@[deprecated ClassicalAnalysis.fourier_comp_smul (since := "2026-12-02")]
alias fourier_comp_smul := ClassicalAnalysis.fourier_comp_smul

@[deprecated ClassicalAnalysis.systemOpB (since := "2026-12-02")]
alias systemOpB := ClassicalAnalysis.systemOpB

@[deprecated ClassicalAnalysis.twoRowSpecRight_fischerRelationKernel (since := "2026-12-02")]
alias twoRowSpecRight_fischerRelationKernel := ClassicalAnalysis.twoRowSpecRight_fischerRelationKernel

@[deprecated ClassicalAnalysis.weightedHomogeneousComponent_polarOperator (since := "2026-12-02")]
alias weightedHomogeneousComponent_polarOperator := ClassicalAnalysis.weightedHomogeneousComponent_polarOperator

@[deprecated ClassicalAnalysis.fischerOperator_rename (since := "2026-12-02")]
alias fischerOperator_rename := ClassicalAnalysis.fischerOperator_rename

@[deprecated ClassicalAnalysis.scalarHarmonicBasis_apply (since := "2026-12-02")]
alias scalarHarmonicBasis_apply := ClassicalAnalysis.scalarHarmonicBasis_apply

@[deprecated ClassicalAnalysis.exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul (since := "2026-12-02")]
alias exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul := ClassicalAnalysis.exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul

@[deprecated ClassicalAnalysis.coeff_zero_fischerOperator_kernelOp (since := "2026-12-02")]
alias coeff_zero_fischerOperator_kernelOp := ClassicalAnalysis.coeff_zero_fischerOperator_kernelOp

@[deprecated ClassicalAnalysis.kernelOp_fischerRelationKernel (since := "2026-12-02")]
alias kernelOp_fischerRelationKernel := ClassicalAnalysis.kernelOp_fischerRelationKernel

@[deprecated ClassicalAnalysis.exists_fischerInner_eq (since := "2026-12-02")]
alias exists_fischerInner_eq := ClassicalAnalysis.exists_fischerInner_eq

end CliffordAnalysis
