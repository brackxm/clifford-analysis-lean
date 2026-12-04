/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Analysis.ParametricSchur
public import ClassicalAnalysis.SzegoDiagonals.Analysis.ParametricL2

@[expose] public section

/-!
# A bounded integration map from continuous compact kernels

For finite measure on a compact space, the continuous operator-valued
kernel sup norm controls the actual L² integral operator norm by the
total measure. Thus smooth parameter dependence in the continuous
kernel space implies operator-norm differentiation by a FIXED
continuous linear map. This is the nonsingular version of the
released Schur construction.

-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory ClassicalAnalysis
open scoped Topology NNReal ENNReal ContDiff

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingCompactKernelOperator

open ExistingParametricSchur ExistingParametricL2

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology (E →L[ℝ] E)]

variable (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous operator-valued kernel on `X × X`. -/
abbrev CompactKernel (X E : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(X × X, E →L[ℝ] E)

/-- The total mass `μ X` of the finite measure, as a nonnegative real. -/
def compactKernelMass : ℝ≥0 := (μ Set.univ).toNNReal

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem compactKernelMass_coe :
    (compactKernelMass μ : ℝ≥0∞) = μ Set.univ :=
  ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)

omit [CompactSpace X] [IsFiniteMeasure μ] in
theorem compactKernel_measurable (K : CompactKernel X E) :
    AEStronglyMeasurable (Function.uncurry (fun x y => K (x,y))) (μ.prod μ) :=
  K.continuous.aestronglyMeasurable

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [SecondCountableTopology (E →L[ℝ] E)] in
theorem compactKernel_enorm_le (K : CompactKernel X E) (x y : X) :
    ‖K (x,y)‖ₑ ≤ (‖K‖₊ : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm,ENNReal.coe_le_coe]
  exact_mod_cast K.norm_coe_le_norm (x,y)

omit [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology (E →L[ℝ] E)] in
theorem compactKernel_row (K : CompactKernel X E) (x : X) :
    ∫⁻ y, ‖K (x,y)‖ₑ ∂μ ≤ (‖K‖₊ * compactKernelMass μ : ℝ≥0) := by
  calc
    _ ≤ ∫⁻ _ : X, (‖K‖₊ : ℝ≥0∞) ∂μ :=
      lintegral_mono (compactKernel_enorm_le K x)
    _ = _ := by rw [lintegral_const,ENNReal.coe_mul,compactKernelMass_coe]

omit [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology (E →L[ℝ] E)] in
theorem compactKernel_column (K : CompactKernel X E) (y : X) :
    ∫⁻ x, ‖K (x,y)‖ₑ ∂μ ≤ (‖K‖₊ * compactKernelMass μ : ℝ≥0) := by
  calc
    _ ≤ ∫⁻ _ : X, (‖K‖₊ : ℝ≥0∞) ∂μ :=
      lintegral_mono (fun x => compactKernel_enorm_le K x y)
    _ = _ := by rw [lintegral_const,ENNReal.coe_mul,compactKernelMass_coe]

/-- The integral operator `f ↦ ∫ K(·, y) f(y) dμ(y)` on `L²(μ; E)` of a continuous kernel `K`. -/
def compactKernelOperatorValue (K : CompactKernel X E) :
    Operator μ E E :=
  schurOperator (compactKernel_measurable μ K) (compactKernel_row μ K)
    (compactKernel_column μ K)

theorem compactKernelOperatorValue_rep (K : CompactKernel X E) :
    IntegralRepresentation (compactKernelOperatorValue μ K) (fun x y => K (x,y)) :=
  IntegralRepresentation.schur (compactKernel_measurable μ K)
    (compactKernel_row μ K) (compactKernel_column μ K)

theorem norm_compactKernelOperatorValue_le (K : CompactKernel X E) :
    ‖compactKernelOperatorValue μ K‖ ≤ (compactKernelMass μ : ℝ)*‖K‖ := by
  have h := norm_schurOperator_le (compactKernel_measurable μ K)
    (compactKernel_row μ K) (compactKernel_column μ K)
  simpa only [compactKernelOperatorValue,NNReal.coe_mul,coe_nnNorm,mul_comm] using h

theorem compactKernelOperatorValue_add (K J : CompactKernel X E) :
    compactKernelOperatorValue μ (K+J) =
      compactKernelOperatorValue μ K + compactKernelOperatorValue μ J := by
  ext f : 1
  apply Lp.ext
  have hK := compactKernelOperatorValue_rep μ K
  have hJ := compactKernelOperatorValue_rep μ J
  have hS := compactKernelOperatorValue_rep μ (K+J)
  filter_upwards [hK.ae_eq f,hJ.ae_eq f,hS.ae_eq f,hK.integrable f,hJ.integrable f,
    Lp.coeFn_add (compactKernelOperatorValue μ K f) (compactKernelOperatorValue μ J f)]
    with x hx hy hs hi hj hsum
  change (compactKernelOperatorValue μ (K+J) f) x =
    (compactKernelOperatorValue μ K f+compactKernelOperatorValue μ J f) x
  rw [hs,hsum,Pi.add_apply,hx,hy]
  simp only [schurIntegral,ContinuousMap.add_apply,add_apply]
  exact integral_add hi hj

theorem compactKernelOperatorValue_smul (c : ℝ) (K : CompactKernel X E) :
    compactKernelOperatorValue μ (c • K) = c • compactKernelOperatorValue μ K := by
  ext f : 1
  apply Lp.ext
  have h := compactKernelOperatorValue_rep μ (c • K)
  have hK := compactKernelOperatorValue_rep μ K
  filter_upwards [h.ae_eq f,hK.ae_eq f,Lp.coeFn_smul c (compactKernelOperatorValue μ K f)]
    with x hx hy hs
  change (compactKernelOperatorValue μ (c • K) f) x = (c • compactKernelOperatorValue μ K f) x
  rw [hx,hs,Pi.smul_apply,hy]
  simp only [schurIntegral,ContinuousMap.smul_apply,smul_apply]
  exact integral_smul c _

/-- Fixed bounded linear integration map. -/
def compactKernelOperator : CompactKernel X E →L[ℝ] Operator μ E E := by
  let L : CompactKernel X E →ₗ[ℝ] Operator μ E E :=
    { toFun := compactKernelOperatorValue μ
      map_add' := fun K J => compactKernelOperatorValue_add μ K J
      map_smul' := by
        intro c K
        simpa only [RingHom.id_apply] using
          (compactKernelOperatorValue_smul μ c K) }
  exact L.mkContinuous (compactKernelMass μ : ℝ)
    (fun K => norm_compactKernelOperatorValue_le μ K)

theorem compactKernelOperator_rep (K : CompactKernel X E) :
    IntegralRepresentation (compactKernelOperator μ K) (fun x y => K (x,y)) :=
  compactKernelOperatorValue_rep μ K

/-- Evaluation at one input after integration is also a fixed bounded
linear map, which is useful for projecting the radial derivative. -/
def compactKernelApply (f : Lp E 2 μ) : CompactKernel X E →L[ℝ] Lp E 2 μ :=
  (ContinuousLinearMap.apply ℝ (Lp E 2 μ) f).comp (compactKernelOperator μ)

theorem compactKernelApply_ae (K : CompactKernel X E) (f : Lp E 2 μ) :
    compactKernelApply μ f K =ᵐ[μ] fun x => ∫ y, K (x,y) (f y) ∂μ :=
  (compactKernelOperator_rep μ K).ae_eq f

end ClassicalAnalysis.SzegoDiagonals.ExistingCompactKernelOperator
