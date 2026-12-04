/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.ExponentialCaps
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.StrictConvexity

@[expose] public section

/-!
# Profile-independent separated Abel endpoint integrals

The last measure-theoretic stage of the verified Eulerian/Abel proof
requires only probability marginals supported in the fixed separated
tube, not the particular plateau profile or a discrete index.
Prove this stage for arbitrary such marginals, then specialize it to
the manuscript's exponential profiles at every small positive width.

The operator-to-regularized-integral identity for the new moving
kernel remains a distinct upstream obligation.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperSeparatedMarginals

open ExistingAbelCapFubini ExistingAbelSeparatedLimit ExistingAbelOrderedMeasure
open ExistingAbelPointwiseCoefficient ExistingOrderedCapIntegrability
open ExistingChainCoefficient ExistingCenters ExistingCapIntegral ExistingClifford
open ExistingPaperExponentialCaps ExistingEulerianAbelEdges ExistingEulerianAbelConvergence
open ExistingWeightedAbelKernel FiniteCoefficient

variable {n : ℕ}

/-- Four marginals supported in the fixed separated cap tube. -/
theorem ae_capTube_of_marginals (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8) :
    ∀ᵐ u ∂Measure.pi ν, u ∈ capTube n hm := by
  have hcoord : ∀ i : Fin 4, ∀ᵐ u ∂Measure.pi ν,
      dist (u i) (sphereInDimension (n+1) hm i) ≤ 1/8 :=
    fun i => (Measure.tendsto_eval_ae_ae (μ := ν) (i := i)).eventually (hs i)
  filter_upwards [Filter.eventually_all.mpr hcoord] with u hu
  exact hu

/-- The product of the four marginals `ν_{o₀} ⊗ ν_{o₁} ⊗ ν_{o₂} ⊗ ν_{o₃}` taken in the order `o`. -/
def orderedMarginalMeasure (ν : Fin 4 → Measure (unitSphere (n+1))) (o : Order4) :
    Measure (Quad (n+1)) :=
  (ν o.1).prod ((ν o.2.1).prod ((ν o.2.2.1).prod (ν o.2.2.2)))

instance orderedMarginalMeasure_probability
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (o : Order4) : IsProbabilityMeasure (orderedMarginalMeasure ν o) := by
  unfold orderedMarginalMeasure
  infer_instance

theorem measurePreserving_orderedMarginals
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (o : Order4) (ho : o ∈ orders) :
    MeasurePreserving (orderedQuadEquiv (n+1) o)
      (orderedMarginalMeasure ν o) (Measure.pi ν) := by
  let ν' : Fin 4 → Measure (unitSphere (n+1)) := fun i => ν (orderPerm o i)
  let : ∀ i, IsProbabilityMeasure (ν' i) := fun i => inferInstance
  have h := (measurePreserving_labelPiEquiv ν (orderPerm o)).comp
    (measurePreserving_quadPiEquiv ν')
  change MeasurePreserving (orderedQuadEquiv (n+1) o)
    ((ν' 0).prod ((ν' 1).prod ((ν' 2).prod (ν' 3)))) (Measure.pi ν) at h
  simpa [ν',orderPerm_apply o ho,orderFunction,orderedMarginalMeasure] using h

theorem ae_orderedTube_of_marginals (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8)
    (o : Order4) (ho : o ∈ orders) :
    ∀ᵐ q ∂orderedMarginalMeasure ν o, q ∈ orderedQuadTube n hm o := by
  have he := measurePreserving_orderedMarginals ν o ho
  filter_upwards [he.quasiMeasurePreserving.ae (ae_capTube_of_marginals hm ν hs)] with q hq
  have hc (i : Fin 4) :
      dist (quadPiEquiv (unitSphere (n+1)) q i)
        (sphereInDimension (n+1) hm (orderFunction o i)) ≤ 1/8 := by
    rw [← orderedQuadEquiv_apply_order (n+1) o ho q i]
    exact hq (orderFunction o i)
  exact ⟨hc 0,hc 1,hc 2,hc 3⟩

/-- Every literal ordered chain is integrable on arbitrary such marginals. -/
theorem integrable_orderedMarginalCoefficient (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8)
    (o : Order4) (ho : o ∈ orders) :
    Integrable (fun u : Fin 4 → unitSphere (n+1) =>
      orderedChainCoefficient hm ((sphereMeasure (n+1)).real univ) (configuration u) o)
      (Measure.pi ν) := by
  let μ := Measure.pi ν
  let S := capTube n hm
  let f : (Fin 4 → unitSphere (n+1)) → ℝ :=
    fun u => orderedChainCoefficient hm ((sphereMeasure (n+1)).real univ) (configuration u) o
  have hclosed : IsClosed S := isClosed_capTube n hm
  have hcont : ContinuousOn f S :=
    continuousOn_orderedCapCoefficient n hm _ o ho
  have hint : IntegrableOn f S μ := hcont.integrableOn_compact hclosed.isCompact
  have hIndicator : Integrable (S.indicator f) μ :=
    (integrable_indicator_iff hclosed.measurableSet).mpr hint
  have hEq : S.indicator f =ᵐ[μ] f := by
    filter_upwards [ae_capTube_of_marginals hm ν hs] with u hu
    exact Set.indicator_of_mem hu _
  exact hIndicator.congr hEq

/-- The integral of the regularized four-point scalar against the ordered product of the marginals. -/
def marginalBoundaryIntegral (n : ℕ) (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) (o : Order4) : ℝ :=
  ∫ q, ambientRegularizedQuadScalar n (firstFourBlade (n+1) hm) (1,1,1) q
    ∂orderedMarginalMeasure ν o

/-- The boundary-integral equality does not depend on the radial profile. -/
theorem marginalBoundaryIntegral_eq_ordered (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8)
    (o : Order4) (ho : o ∈ orders) :
    marginalBoundaryIntegral n hm ν o =
      ∫ u, orderedChainCoefficient hm ((sphereMeasure (n+1)).real univ)
        (configuration u) o ∂Measure.pi ν := by
  let F := fun u : Fin 4 → unitSphere (n+1) =>
    orderedChainCoefficient hm ((sphereMeasure (n+1)).real univ) (configuration u) o
  let e := orderedQuadEquiv (n+1) o
  have he := measurePreserving_orderedMarginals ν o ho
  change (∫ q, ambientRegularizedQuadScalar n (firstFourBlade (n+1) hm) (1,1,1) q
    ∂orderedMarginalMeasure ν o) = ∫ u, F u ∂Measure.pi ν
  rw [← he.integral_comp' F]
  apply integral_congr_ae
  filter_upwards [ae_orderedTube_of_marginals hm ν hs o ho] with q hq
  obtain ⟨h₁,h₂,h₃⟩ := orderedQuadTube_adjacent_ne n hm o ho q hq
  rw [ambientBoundaryQuadScalar_eq_fourOperator n hm q h₁ h₂ h₃,
    quadConfiguration_eq_orderedConfiguration (n+1) o ho q] ; rfl

private theorem integral_list_sum_aux
    {α β : Type*} [MeasurableSpace α] (μ : Measure α) (f : β → α → ℝ)
    (l : List β) (h : ∀ b ∈ l, Integrable (f b) μ) :
    Integrable (fun x => (l.map (fun b => f b x)).sum) μ ∧
    (∫ x, (l.map (fun b => f b x)).sum ∂μ) =
      (l.map (fun b => ∫ x, f b x ∂μ)).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have htail : ∀ a ∈ bs, Integrable (f a) μ :=
      fun a ha => h a (List.mem_cons_of_mem b ha)
    obtain ⟨hi,he⟩ := ih htail
    refine ⟨hb.add hi,?_⟩
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add hb hi,he]

/-- The full scalar cap integral is the sum of the 24 separated
boundary Abel integrals, for ANY four marginals satisfying the
same actual geometric support bound. -/
theorem capIntegral_eq_marginalBoundary_sum (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8) :
    capIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) ν =
      (orders.map (marginalBoundaryIntegral n hm ν)).sum := by
  let σ := (sphereMeasure (n+1)).real univ
  let f := fun o (u : Fin 4 → unitSphere (n+1)) =>
    orderedChainCoefficient hm σ (configuration u) o
  calc
    _ = ∫ u, (orders.map (fun o => f o u)).sum ∂Measure.pi ν := by
      apply integral_congr_ae
      filter_upwards [ae_capTube_of_marginals hm ν hs] with u hu
      exact (sum_orderedChainCoefficient_sphere hm σ u (capTube_injective n hm u hu)).symm
    _ = (orders.map (fun o => ∫ u, f o u ∂Measure.pi ν)).sum :=
      (integral_list_sum_aux (Measure.pi ν) f orders
        (fun o ho => integrable_orderedMarginalCoefficient hm ν hs o ho)).2
    _ = _ := by
      congr 1
      apply List.map_congr_left
      intro o ho
      exact (marginalBoundaryIntegral_eq_ordered hm ν hs o ho).symm

/-- Joint interior-radius Abel convergence on the separated marginals.
The proof does not invoke any shape-derivative or discrete-cap identity. -/
theorem tendsto_regularizedMarginalIntegral (hm : 4 ≤ n+1)
    (ν : Fin 4 → Measure (unitSphere (n+1))) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8)
    (o : Order4) (ho : o ∈ orders) :
    Tendsto (fun r : Radii => ∫ q, regularizedQuadScalar n (firstFourBlade (n+1) hm) r q
      ∂orderedMarginalMeasure ν o)
      (𝓝[insideRadii] ((1,1,1) : Radii))
      (𝓝 (marginalBoundaryIntegral n hm ν o)) := by
  let T := firstFourBlade (n+1) hm
  let μ := orderedMarginalMeasure ν o
  let l := 𝓝[insideRadii] ((1,1,1) : Radii)
  have hTube := ae_orderedTube_of_marginals hm ν hs o ho
  have hInside : ∀ᶠ r : Radii in l, r ∈ insideRadii := self_mem_nhdsWithin
  have hBox : ∀ᶠ r : Radii in l, r ∈ radiusBox :=
    nhdsWithin_le_nhds radiusBox_mem_nhds
  obtain ⟨C,hC⟩ := exists_ambientRegularizedQuadScalar_bound n hm T o ho
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · refine Eventually.of_forall fun r => ?_
    have h (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
        Integrable (weightedQuadScalar n T r a₁ b₁ a₂ b₂ a₃ b₃) μ :=
      (continuous_compactChainScalar _ _ _ _ _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ((((h 1 1 1 0 0 1).add (h 1 1 0 0 0 2)).add
      (h 0 1 1 1 0 1)).add (h 0 1 0 1 0 2)).aestronglyMeasurable
  · filter_upwards [hInside,hBox] with r hr hb
    filter_upwards [hTube] with q hq
    rw [regularizedQuadScalar_eq_ambient n T r hr.1 hr.2.1 hr.2.2]
    exact hC r hb q hq
  · exact integrable_const C
  · filter_upwards [hTube] with q hq
    have hmem : (((1,1,1) : Radii),q) ∈ ambientQuadRegion (n+1) :=
      radiusBox_prod_tube_subset n hm o ho ⟨by norm_num [radiusBox],hq⟩
    have hc := (continuousOn_ambientRegularizedQuadScalar n T).continuousAt
      ((isOpen_ambientQuadRegion (n+1)).mem_nhds hmem)
    have hp : Continuous (fun r : Radii => (r,q)) :=
      continuous_id.prodMk continuous_const
    have hc' : Tendsto
        (fun p : Radii × Quad (n+1) => ambientRegularizedQuadScalar n T p.1 p.2)
        (𝓝 (((1,1,1) : Radii),q)) (𝓝 (ambientRegularizedQuadScalar n T (1,1,1) q)) := hc
    have ht : Tendsto (fun r : Radii => ambientRegularizedQuadScalar n T r q) l
        (𝓝 (ambientRegularizedQuadScalar n T (1,1,1) q)) :=
      (hc'.comp (hp.tendsto ((1,1,1) : Radii))).mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [hInside] with r hr
    exact (regularizedQuadScalar_eq_ambient n T r hr.1 hr.2.1 hr.2.2 q).symm

/-- The four exponential cap probability measures of width `δ` at the four centers. -/
def exponentialMarginals (n : ℕ) (hm : 4 ≤ n+1) (δ : ℝ) :
    Fin 4 → Measure (unitSphere (n+1)) :=
  fun i => exponentialMeasure (sphereInDimension (n+1) hm i) δ

instance exponentialMarginals_probability (n : ℕ) (hm : 4 ≤ n+1) (δ : ℝ) (i : Fin 4) :
    IsProbabilityMeasure (exponentialMarginals n hm δ i) :=
  exponentialMeasure_isProbabilityMeasure _ _

theorem exponentialMarginals_support (n : ℕ) (hm : 4 ≤ n+1)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/8) (i : Fin 4) :
    ∀ᵐ x ∂exponentialMarginals n hm δ i, dist x (sphereInDimension (n+1) hm i) ≤ 1/8 :=
  (ae_exponentialMeasure_dist_le (sphereInDimension (n+1) hm i) hδ).mono
    (fun _ hx => hx.trans hsmall)

theorem exponentialCapIntegral_eq_boundary_sum (n : ℕ) (hm : 4 ≤ n+1)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/8) :
    exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ =
      (orders.map (marginalBoundaryIntegral n hm (exponentialMarginals n hm δ))).sum :=
  capIntegral_eq_marginalBoundary_sum hm (exponentialMarginals n hm δ)
    (exponentialMarginals_support n hm hδ hsmall)

end CliffordAnalysis.SzegoDiagonals.ExistingPaperSeparatedMarginals
