/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.WeightedAbelKernel
public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.OrderedCapIntegrabilityCore

@[expose] public section

/-!
# Actual weighted Abel cap chains as ordinary fourfold integrals

At strictly interior radii every differentiated kernel is continuous
on the compact sphere product. The four normalized physical cap
multipliers may be moved into their respective density measures.
The three interior Hardy projections are already absorbed into the
weighted integral operators. The leftmost projection disappears
against the genuine degree-zero evaluation column.

This yields absolutely integrable scalar fourfold products with
precisely the two constant endpoint columns, the three weighted
Abel kernels, and the ordered four cap marginals. Fubini is applied
only at interior radii, never across the boundary singularity.

Uncompiled Lean source candidates.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelCapFubini

open ExistingWeightedAbelKernel ExistingCompactKernelOperator ExistingParametricSchur
open ExistingEulerianAbelEdges ExistingEulerianAbelConvergence
open ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence ExistingEulerianDiagonalPairing
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingRoundSphereEndpoints ExistingMonogenicReproduction ExistingResolventJets
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCapIntegral ExistingCenters
open FiniteCoefficient

/-- The unit sphere `S^{m-1}` of `ℝ^m`. -/
abbrev X (m : ℕ) := unitSphere m
/-- Continuous functions on the unit sphere with values in the Clifford coefficient space. -/
abbrev CV (m : ℕ) := C(X m,V m)

/-- Integrability and the integral of the weighted sum follow together
by finite additivity, with no change of the measure or of term multiplicity. -/
theorem integral_sumWeightedEdgePatterns {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Y → ℝ)
    (h : ∀ a b c d e f, Integrable (F a b c d e f) μ) :
    Integrable (sumWeightedEdgePatterns F) μ ∧
      (∫ y, sumWeightedEdgePatterns F y ∂μ) =
        sumWeightedEdgePatterns (fun a b c d e f => ∫ y, F a b c d e f y ∂μ) := by
  unfold sumWeightedEdgePatterns
  generalize weightedEdgePatterns = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := h p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      refine ⟨hp.add ih.1, ?_⟩
      rw [integral_add' hp ih.1, ih.2]

/-- A continuous compact kernel integrated against any finite
marginal gives a continuous vector-valued function. -/
def capKernelAction {m : ℕ} (ν : Measure (X m)) [IsFiniteMeasure ν]
    (K : CompactKernel (X m) (V m)) (F : CV m) : CV m :=
  ⟨fun x => ∫ y, K (x,y) (F y) ∂ν,by
    have h : Continuous (Function.uncurry (fun x y => K (x,y) (F y))) :=
      K.continuous.clm_apply (F.continuous.comp continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ⟩

theorem capKernelAction_apply {m : ℕ} (ν : Measure (X m)) [IsFiniteMeasure ν]
    (K : CompactKernel (X m) (V m)) (F : CV m) (x : X m) :
    capKernelAction ν K F x = ∫ y, K (x,y) (F y) ∂ν := rfl

theorem integrable_capKernel_row {m : ℕ} (ν : Measure (X m)) [IsFiniteMeasure ν]
    (K : CompactKernel (X m) (V m)) (F : CV m) (x : X m) :
    Integrable (fun y => K (x,y) (F y)) ν :=
  ((K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The constant function on the sphere equal to the ball kernel constant at the origin. -/
def ballConstantCM (n : ℕ) : CV (n+1) :=
  ContinuousMap.const _ (cliffordEuclideanCoord (n+1) (ballKernelConstant n))

/-- The round evaluation column at the origin, the ball kernel constant times the monomial `e_T`,
in Euclidean coordinates. -/
def evaluationConstant (n : ℕ) (T : Finset (Fin (n+1))) : V (n+1) :=
  cliffordEuclideanCoord (n+1) (ballKernelConstant n * euclideanCliffordMonomial (n+1) T)

/-- Ordered four-point configurations on the unit sphere. -/
abbrev Quad (m : ℕ) := X m × X m × X m × X m

/-- Four-point scalar product of the three continuous kernels
in their actual operator-composition order. -/
def compactChainScalar {m : ℕ} (b v : V m)
    (K₁ K₂ K₃ : CompactKernel (X m) (V m)) (q : Quad m) : ℝ :=
  inner ℝ b (K₁ (q.1,q.2.1)
    (K₂ (q.2.1,q.2.2.1) (K₃ (q.2.2.1,q.2.2.2) v)))

theorem continuous_compactChainScalar {m : ℕ} (b v : V m)
    (K₁ K₂ K₃ : CompactKernel (X m) (V m)) :
    Continuous (compactChainScalar b v K₁ K₂ K₃) := by
  unfold compactChainScalar
  exact continuous_const.inner
    ((K₁.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
      ((K₂.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).clm_apply
        ((K₃.continuous.comp (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)).clm_apply
          continuous_const)))

/-- Fubini for the genuine continuous compact kernel action. In
particular the outer scalar integrand is absolutely integrable
under the ordered product of the four cap probability measures. -/
theorem nested_capKernelAction_eq_quadIntegral {m : ℕ}
    (ν₁ ν₂ ν₃ ν₄ : Measure (X m))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    (b v : V m) (K₁ K₂ K₃ : CompactKernel (X m) (V m)) :
    (∫ x, inner ℝ b
      (capKernelAction ν₂ K₁ (capKernelAction ν₃ K₂
        (capKernelAction ν₄ K₃ (ContinuousMap.const _ v))) x) ∂ν₁) =
      ∫ q : Quad m, compactChainScalar b v K₁ K₂ K₃ q
        ∂ν₁.prod (ν₂.prod (ν₃.prod ν₄)) := by
  let F₄ : CV m := ContinuousMap.const _ v
  let F₃ := capKernelAction ν₄ K₃ F₄
  let F₂ := capKernelAction ν₃ K₂ F₃
  let F := compactChainScalar b v K₁ K₂ K₃
  let : IsFiniteMeasure (ν₃.prod ν₄) := Measure.prod.instIsFiniteMeasure ν₃ ν₄
  let : IsFiniteMeasure (ν₂.prod (ν₃.prod ν₄)) :=
    Measure.prod.instIsFiniteMeasure ν₂ (ν₃.prod ν₄)
  let : SFinite (ν₃.prod ν₄) := by infer_instance
  let : SFinite (ν₂.prod (ν₃.prod ν₄)) := by infer_instance
  have hF : Integrable F (ν₁.prod (ν₂.prod (ν₃.prod ν₄))) :=
    (continuous_compactChainScalar b v K₁ K₂ K₃).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ (integral_prod (μ := ν₁) (ν := ν₂.prod (ν₃.prod ν₄)) F hF).symm
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with x hx
  refine Eq.trans ?_
    (integral_prod (μ := ν₂) (ν := ν₃.prod ν₄)
      (fun p : X m × X m × X m => F (x,p)) hx).symm
  change inner ℝ b (∫ y, K₁ (x,y) (F₂ y) ∂ν₂) = _
  refine ((innerSL ℝ b).integral_comp_comm
    (integrable_capKernel_row ν₂ K₁ F₂ x)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  refine Eq.trans ?_
    (integral_prod (μ := ν₃) (ν := ν₄) (fun p : X m × X m => F (x,y,p)) hy).symm
  change inner ℝ b (K₁ (x,y) (∫ z, K₂ (y,z) (F₃ z) ∂ν₃)) = _
  refine (((innerSL ℝ b).comp (K₁ (x,y))).integral_comp_comm
    (integrable_capKernel_row ν₃ K₂ F₃ y)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  change inner ℝ b (K₁ (x,y) (K₂ (y,z) (∫ t, K₃ (z,t) v ∂ν₄))) = _
  exact ((((innerSL ℝ b).comp (K₁ (x,y))).comp (K₂ (y,z))).integral_comp_comm
    (integrable_capKernel_row ν₄ K₃ F₄ z)).symm

/-- The scalar fourfold integrand of one weighted Abel cap chain: the evaluation column against the
three weighted Abel kernels at radii `r` applied to the constant ball column. -/
def weightedQuadScalar (n : ℕ) (T : Finset (Fin (n+1))) (r : Radii)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : Quad (n+1) → ℝ :=
  compactChainScalar (evaluationConstant n T)
    (cliffordEuclideanCoord (n+1) (ballKernelConstant n))
    (weightedAbelCM (n+1) (edgeWord n a₁ b₁) r.1)
    (weightedAbelCM (n+1) (edgeWord n a₂ b₂) r.2.1)
    (weightedAbelCM (n+1) (edgeWord n a₃ b₃) r.2.2)

/-- The full regularized ordered pairing is one integrable scalar
four-point sum, with exactly four weighted edge patterns. -/
def regularizedQuadScalar (n : ℕ) (T : Finset (Fin (n+1))) (r : Radii)
    (q : Quad (n+1)) : ℝ :=
  weightedQuadScalar n T r 1 1 1 0 0 1 q +
    weightedQuadScalar n T r 1 1 0 0 0 2 q +
    weightedQuadScalar n T r 0 1 1 1 0 1 q +
    weightedQuadScalar n T r 0 1 0 1 0 2 q

end CliffordAnalysis.SzegoDiagonals.ExistingAbelCapFubini

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelCapFubini ExistingWeightedAbelKernel
open ExistingCompactKernelOperator ExistingParametricSchur ExistingAbelKernel
open ExistingEulerianAbelConvergence ExistingEulerianAbelEdges
open ExistingEulerianSubsetRecurrence ExistingEulerianTransportCorrection
open ExistingSmoothMultiplierDegree ExistingMonogenicReproduction
open ExistingCauchyColumn ExistingSphereTransport
open FiniteCoefficient


/-- The actual nonnegative profile's density on the fixed unit sphere. -/
def capMarginal (n : ℕ) (_hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1)) (i : Fin 4) :
    Measure (X (n+1)) :=
  (sphereMeasure (n+1)).withDensity (fun θ => ENNReal.ofReal (Pprof.bump i θ.1))

instance capMarginal_finite (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) : IsFiniteMeasure (capMarginal n hm Pprof i) :=
  isFiniteMeasure_withDensity_ofReal
    (integrable_sphereMeasure_of_continuous
      ((Pprof.smooth i).continuous.comp continuous_subtype_val)).2

theorem capMarginal_eq_density (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) :
    capMarginal n hm Pprof i = (sphereMeasure (n+1)).withDensity
      (fun θ => ENNReal.ofReal (Pprof.bump i θ.1)) := rfl

theorem integral_capMarginal {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (i : Fin 4)
    (F : X (n+1) → W) :
    (∫ θ, F θ ∂capMarginal n hm Pprof i) =
      ∫ θ, (Pprof).bump i θ.1 • F θ ∂sphereMeasure (n+1) := by
  have hmeas : Measurable (fun θ : X (n+1) =>
      ENNReal.ofReal ((Pprof).bump i θ.1)) :=
    (((Pprof).smooth i).continuous.comp continuous_subtype_val).measurable.ennreal_ofReal
  rw [capMarginal_eq_density]
  refine (integral_withDensity_eq_integral_toReal_smul
    (μ := sphereMeasure (n+1)) hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    have hnonneg : 0 ≤ (Pprof).bump i θ.1 :=
      SeparatedProfileAssumptions.nonneg (P := Pprof) i θ.1
    change (ENNReal.ofReal ((Pprof).bump i θ.1)).toReal • F θ =
      (Pprof).bump i θ.1 • F θ
    exact congrArg (fun a : ℝ => a • F θ) (ENNReal.toReal_ofReal hnonneg)

theorem compactKernel_capMultiplier_ae (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (i : Fin 4) (K : CompactKernel (X (n+1)) (V (n+1)))
    (f : CliffordSphereL2 (n+1)) (F : CV (n+1))
    (hf : f =ᵐ[sphereMeasure (n+1)] F) :
    compactKernelOperator (sphereMeasure (n+1)) K (capMultiplier n hm Pprof i f)
      =ᵐ[sphereMeasure (n+1)] capKernelAction (capMarginal n hm Pprof i) K F := by
  let M := capMultiplier n hm Pprof i
  let ν := capMarginal n hm Pprof i
  have hrep := (compactKernelOperator_rep (sphereMeasure (n+1)) K).ae_eq (M f)
  have hcap := capMultiplier_ae n hm Pprof i f
  filter_upwards [hrep] with θ hθ
  rw [hθ,capKernelAction_apply,integral_capMarginal n hm Pprof i]
  unfold schurIntegral
  apply integral_congr_ae
  filter_upwards [hcap,hf] with η hη hF
  change K (θ,η) ((M f) η) = _
  rw [hη,hF,map_smul]

theorem weightedRapidEdge_capHom_ae (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (i : Fin 4) (r : ℝ) (hr : r ∈ U) (a b : ℕ)
    (f : Rapid (n+1)) (F : CV (n+1))
    (hf : f.1 =ᵐ[sphereMeasure (n+1)] F) :
    (weightedRapidEdge n r a b (capHom n hm Pprof i f)).1
      =ᵐ[sphereMeasure (n+1)]
        capKernelAction (capMarginal n hm Pprof i) (weightedAbelCM (n+1) (edgeWord n a b) r) F := by
  rw [weightedRapidEdge_capHom_eq_kernel n hm Pprof i r hr]
  exact compactKernel_capMultiplier_ae n hm Pprof i _ f.1 F hf

theorem ballRapid_ae_constantCM (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    (ballRapid n).1 =ᵐ[sphereMeasure (n+1)] ballConstantCM n := by
  rw [ballRapid_eq_actual n hm Pprof,radialSzegoColumn_zero]
  filter_upwards [radialCauchyColumn_zero_ae_eq_constant n hm Pprof] with θ hθ
  change radialCauchyColumn n hm Pprof 0 θ =
    cliffordEuclideanCoord (n+1) (ballKernelConstant n)
  rw [hθ]
  simp only [ballKernelConstant,map_smul]

theorem roundEvaluationColumn_ae_constant (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) :
    radialRightCauchyColumn n hm Pprof T 0 =ᵐ[sphereMeasure (n+1)]
      fun _ => evaluationConstant n T := by
  rw [roundEvaluationColumn_eq_constTrace]
  filter_upwards [sphereRestrictL2_ae_eq
    (CliffordPolynomial.ofClifford (ballKernelConstant n * euclideanCliffordMonomial (n+1) T))]
    with θ hθ
  rw [hθ]
  simp [evaluationConstant,cliffordEuclideanCoord_apply,sphereRestrict_apply,
    CliffordPolynomial.ofClifford,cliffordPolynomialRealize_tmul]

/-- The last Hardy projection disappears against the actual
constant evaluation column. The final physical multiplier then
becomes the leftmost cap density. -/
theorem evaluationHom_capHom_eq_capIntegral (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (T : Finset (Fin (n+1))) (i : Fin 4) (f : Rapid (n+1)) (F : CV (n+1))
    (hf : f.1 =ᵐ[sphereMeasure (n+1)] F) :
    evaluationHom n hm Pprof T (capHom n hm Pprof i f) =
      ∫ θ, inner ℝ (evaluationConstant n T) (F θ) ∂capMarginal n hm Pprof i := by
  let b := radialRightCauchyColumn n hm Pprof T 0
  let g := capMultiplier n hm Pprof i f.1
  have hb : b ∈ hardyL2 (n+1) := by
    dsimp only [b]
    rw [roundEvaluationColumn_eq_constTrace]
    exact sphericalMonogenicL2_le_hardyL2 0 (sphereRestrictL2_ofClifford_mem _)
  change inner ℝ b (hardyProjection (n+1) g) = _
  rw [show inner ℝ b (hardyProjection (n+1) g) = inner ℝ b g by
    change inner ℝ b ((hardyL2 (n+1)).starProjection g) = _
    rw [← Submodule.inner_starProjection_left_eq_right,
      (hardyL2 (n+1)).starProjection_eq_self_iff.mpr hb]]
  rw [L2.inner_def,integral_capMarginal n hm Pprof i]
  apply integral_congr_ae
  filter_upwards [roundEvaluationColumn_ae_constant n hm Pprof T,
    capMultiplier_ae n hm Pprof i f.1,hf] with θ hθ hg hF
  change inner ℝ (b θ) (g θ) = _
  rw [hθ,hg,hF,real_inner_smul_right] ; rfl

/-- The product of the four cap marginals in the order `o`, a measure on four-point
configurations. -/
def orderedQuadMeasure (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (o : Order4) :
    Measure (Quad (n+1)) :=
  (capMarginal n hm Pprof o.1).prod
    ((capMarginal n hm Pprof o.2.1).prod
      ((capMarginal n hm Pprof o.2.2.1).prod (capMarginal n hm Pprof o.2.2.2)))

instance orderedQuadMeasure_finite (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (o : Order4) :
    IsFiniteMeasure (orderedQuadMeasure n hm Pprof o) := by
  unfold orderedQuadMeasure
  infer_instance

theorem integrable_weightedQuadScalar (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    Integrable (weightedQuadScalar n T r a₁ b₁ a₂ b₂ a₃ b₃)
      (orderedQuadMeasure n hm Pprof o) :=
  (continuous_compactChainScalar _ _ _ _ _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Each genuine weighted operator term is the corresponding
absolutely integrable three-kernel, four-marginal scalar integral.
The cap order is the actual noncommuting operator order. -/
theorem weightedEdgePairing_eq_quadIntegral (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (hr₁ : r.1 ∈ U) (hr₂ : r.2.1 ∈ U) (hr₃ : r.2.2 ∈ U)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    weightedEdgePairing n hm Pprof T o r a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ q, weightedQuadScalar n T r a₁ b₁ a₂ b₂ a₃ b₃ q
        ∂orderedQuadMeasure n hm Pprof o := by
  let f₄ := ballRapid n
  let F₄ := ballConstantCM n
  let f₃ := weightedRapidEdge n r.2.2 a₃ b₃ (capHom n hm Pprof o.2.2.2 f₄)
  let K₃ := weightedAbelCM (n+1) (edgeWord n a₃ b₃) r.2.2
  let F₃ := capKernelAction (capMarginal n hm Pprof o.2.2.2) K₃ F₄
  have h₃ : f₃.1 =ᵐ[sphereMeasure (n+1)] F₃ :=
    weightedRapidEdge_capHom_ae n hm Pprof o.2.2.2 r.2.2 hr₃ a₃ b₃ f₄ F₄
      (ballRapid_ae_constantCM n hm Pprof)
  let f₂ := weightedRapidEdge n r.2.1 a₂ b₂ (capHom n hm Pprof o.2.2.1 f₃)
  let K₂ := weightedAbelCM (n+1) (edgeWord n a₂ b₂) r.2.1
  let F₂ := capKernelAction (capMarginal n hm Pprof o.2.2.1) K₂ F₃
  have h₂ : f₂.1 =ᵐ[sphereMeasure (n+1)] F₂ :=
    weightedRapidEdge_capHom_ae n hm Pprof o.2.2.1 r.2.1 hr₂ a₂ b₂ f₃ F₃ h₃
  let f₁ := weightedRapidEdge n r.1 a₁ b₁ (capHom n hm Pprof o.2.1 f₂)
  let K₁ := weightedAbelCM (n+1) (edgeWord n a₁ b₁) r.1
  let F₁ := capKernelAction (capMarginal n hm Pprof o.2.1) K₁ F₂
  have h₁ : f₁.1 =ᵐ[sphereMeasure (n+1)] F₁ :=
    weightedRapidEdge_capHom_ae n hm Pprof o.2.1 r.1 hr₁ a₁ b₁ f₂ F₂ h₂
  change evaluationHom n hm Pprof T (capHom n hm Pprof o.1 f₁) = _
  rw [evaluationHom_capHom_eq_capIntegral n hm Pprof T o.1 f₁ F₁ h₁]
  exact nested_capKernelAction_eq_quadIntegral
    (capMarginal n hm Pprof o.1) (capMarginal n hm Pprof o.2.1)
    (capMarginal n hm Pprof o.2.2.1) (capMarginal n hm Pprof o.2.2.2)
    (evaluationConstant n T) _ K₁ K₂ K₃

theorem regularizedEulerianPairing_eq_quadIntegral (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (hr₁ : r.1 ∈ U) (hr₂ : r.2.1 ∈ U) (hr₃ : r.2.2 ∈ U) :
    regularizedEulerianPairing n hm Pprof T o r =
      ∫ q, regularizedQuadScalar n T r q ∂orderedQuadMeasure n hm Pprof o := by
  rw [regularizedEulerianPairing_eq_weightedEdges]
  simp only [weightedEdgePairing_eq_quadIntegral n hm Pprof T o r hr₁ hr₂ hr₃]
  have hi := integral_sumWeightedEdgePatterns (orderedQuadMeasure n hm Pprof o)
    (weightedQuadScalar n T r) (integrable_weightedQuadScalar n hm Pprof T o r)
  simpa only [sumWeightedEdgePatterns_eq, Pi.add_apply, regularizedQuadScalar]
    using hi.2.symm

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelCapFubini

open ExistingWeightedAbelKernel ExistingCompactKernelOperator ExistingParametricSchur
open ExistingEulerianAbelEdges ExistingEulerianAbelConvergence
open ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence ExistingEulerianDiagonalPairing
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingRoundSphereEndpoints ExistingMonogenicReproduction ExistingResolventJets
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCapIntegral ExistingCenters
open FiniteCoefficient

/-- The normalized cap marginal of the `i`-th plateau cap at width index `k`, a probability
measure on the sphere. -/
def capMarginal (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) : Measure (X (n+1)) :=
  capMeasures (sphereInDimension (n+1) hm) k i

instance capMarginal_probability (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    IsProbabilityMeasure (capMarginal n hm k i) :=
  capMeasures_isProbabilityMeasure _ _ _

theorem capMarginal_eq_density (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    capMarginal n hm k i = (sphereMeasure (n+1)).withDensity
      (fun θ => ENNReal.ofReal ((profiles (n+1) hm k).bump i θ.1)) := rfl

/-- An actual cap multiplier is exactly its normalized density
when placed under a Bochner integral. -/
theorem integral_capMarginal {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (F : X (n+1) → W) :
    (∫ θ, F θ ∂capMarginal n hm k i) =
      ∫ θ, (profiles (n+1) hm k).bump i θ.1 • F θ ∂sphereMeasure (n+1) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.integral_capMarginal n hm (profiles (n+1) hm k) i F

/-- The actual weighted operator on a cap times a continuous
representative has the continuous cap-marginal action as its
genuine almost-everywhere representative. -/
theorem compactKernel_capMultiplier_ae (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (K : CompactKernel (X (n+1)) (V (n+1)))
    (f : CliffordSphereL2 (n+1)) (F : CV (n+1))
    (hf : f =ᵐ[sphereMeasure (n+1)] F) :
    compactKernelOperator (sphereMeasure (n+1)) K (capMultiplier n hm k i f)
      =ᵐ[sphereMeasure (n+1)] capKernelAction (capMarginal n hm k i) K F := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.compactKernel_capMultiplier_ae n hm (profiles (n+1) hm k) i K f F hf

theorem weightedRapidEdge_capHom_ae (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (r : ℝ) (hr : r ∈ U) (a b : ℕ)
    (f : Rapid (n+1)) (F : CV (n+1))
    (hf : f.1 =ᵐ[sphereMeasure (n+1)] F) :
    (weightedRapidEdge n r a b (capHom n hm k i f)).1
      =ᵐ[sphereMeasure (n+1)]
        capKernelAction (capMarginal n hm k i) (weightedAbelCM (n+1) (edgeWord n a b) r) F := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.weightedRapidEdge_capHom_ae n hm (profiles (n+1) hm k) i r hr a b f F hf

theorem ballRapid_ae_constantCM (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    (ballRapid n).1 =ᵐ[sphereMeasure (n+1)] ballConstantCM n :=
  ExistingGeneralRadial.ballRapid_ae_constantCM n hm (profiles (n+1) hm k)

theorem roundEvaluationColumn_ae_constant (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) :
    radialRightCauchyColumn n hm k T 0 =ᵐ[sphereMeasure (n+1)]
      fun _ => evaluationConstant n T :=
  ExistingGeneralRadial.roundEvaluationColumn_ae_constant n hm (profiles (n+1) hm k) T

/-- The last Hardy projection disappears against the actual
constant evaluation column. The final physical multiplier then
becomes the leftmost cap density. -/
theorem evaluationHom_capHom_eq_capIntegral (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (i : Fin 4) (f : Rapid (n+1)) (F : CV (n+1))
    (hf : f.1 =ᵐ[sphereMeasure (n+1)] F) :
    evaluationHom n hm k T (capHom n hm k i f) =
      ∫ θ, inner ℝ (evaluationConstant n T) (F θ) ∂capMarginal n hm k i := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.evaluationHom_capHom_eq_capIntegral n hm (profiles (n+1) hm k) T i f F hf

/-- The product of the four plateau cap marginals in the order `o`, a measure on four-point
configurations. -/
def orderedQuadMeasure (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (o : Order4) :
    Measure (Quad (n+1)) :=
  (capMarginal n hm k o.1).prod
    ((capMarginal n hm k o.2.1).prod
      ((capMarginal n hm k o.2.2.1).prod (capMarginal n hm k o.2.2.2)))

instance orderedQuadMeasure_finite (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (o : Order4) :
    IsFiniteMeasure (orderedQuadMeasure n hm k o) := by
  unfold orderedQuadMeasure
  infer_instance

theorem integrable_weightedQuadScalar (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    Integrable (weightedQuadScalar n T r a₁ b₁ a₂ b₂ a₃ b₃)
      (orderedQuadMeasure n hm k o) :=
  ExistingGeneralRadial.integrable_weightedQuadScalar n hm (profiles (n+1) hm k) T o r a₁ b₁ a₂ b₂ a₃ b₃

/-- Each genuine weighted operator term is the corresponding
absolutely integrable three-kernel, four-marginal scalar integral.
The cap order is the actual noncommuting operator order. -/
theorem weightedEdgePairing_eq_quadIntegral (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (hr₁ : r.1 ∈ U) (hr₂ : r.2.1 ∈ U) (hr₃ : r.2.2 ∈ U)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    weightedEdgePairing n hm k T o r a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ q, weightedQuadScalar n T r a₁ b₁ a₂ b₂ a₃ b₃ q
        ∂orderedQuadMeasure n hm k o := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.weightedEdgePairing_eq_quadIntegral n hm (profiles (n+1) hm k) T o r hr₁ hr₂ hr₃ a₁ b₁ a₂ b₂ a₃ b₃

theorem regularizedEulerianPairing_eq_quadIntegral (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii)
    (hr₁ : r.1 ∈ U) (hr₂ : r.2.1 ∈ U) (hr₃ : r.2.2 ∈ U) :
    regularizedEulerianPairing n hm k T o r =
      ∫ q, regularizedQuadScalar n T r q ∂orderedQuadMeasure n hm k o := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.regularizedEulerianPairing_eq_quadIntegral n hm (profiles (n+1) hm k) T o r hr₁ hr₂ hr₃

end CliffordAnalysis.SzegoDiagonals.ExistingAbelCapFubini
