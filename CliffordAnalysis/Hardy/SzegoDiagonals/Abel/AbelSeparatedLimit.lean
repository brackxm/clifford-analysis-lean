/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelCapFubini

@[expose] public section

/-!
# Boundary convergence on the separated ordered cap products

Never take the continuous kernel on the entire sphere product at r=1.
Instead use the ambient differentiated formula, which remains smooth
on distinct adjacent sphere pairs. The four actual cap probability
marginals are supported in compact, pairwise separated tubes for every
order in the 24-term list. A compact radius neighborhood supplies a
uniform dominating constant on each tube. The dominated convergence
theorem then gives the joint one-sided boundary limit of the genuine
regularized scalar pairings.

This does not yet identify the pointwise boundary scalar with
the separately proved fourOperator grade-four coefficient.

Uncompiled Lean source candidates.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelSeparatedLimit

open ExistingAbelCapFubini ExistingWeightedAbelKernel ExistingCompactKernelOperator
open ExistingParametricL2 ExistingEulerianAbelConvergence
open ExistingEulerianAbelEdges ExistingChainCoefficient
open ExistingEulerianDiagonalPairing ExistingEulerianSubsetRecurrence OrderedVariation
open ExistingOrderedCapIntegrability ExistingLocalizedFamilies ExistingCapIntegral
open ExistingCenters ExistingRadialFamily FiniteCoefficient

/-- The product of the closed balls of radius `1/8` about the four cap centers taken in the order
`o`, a compact tube of separated sphere quadruples. -/
def orderedQuadTube (n : ℕ) (hm : 4 ≤ n+1) (o : Order4) : Set (Quad (n+1)) :=
  let v := sphereInDimension (n+1) hm
  closedBall (v o.1) (1/8) ×ˢ
    (closedBall (v o.2.1) (1/8) ×ˢ
      (closedBall (v o.2.2.1) (1/8) ×ˢ closedBall (v o.2.2.2) (1/8)))

theorem isClosed_orderedQuadTube (n : ℕ) (hm : 4 ≤ n+1) (o : Order4) :
    IsClosed (orderedQuadTube n hm o) := by
  unfold orderedQuadTube
  exact isClosed_closedBall.prod
    (isClosed_closedBall.prod (isClosed_closedBall.prod isClosed_closedBall))

theorem isCompact_orderedQuadTube (n : ℕ) (hm : 4 ≤ n+1) (o : Order4) :
    IsCompact (orderedQuadTube n hm o) :=
  (isClosed_orderedQuadTube n hm o).isCompact

theorem ae_capMarginal_tube (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    ∀ᵐ θ ∂capMarginal n hm k i,
      θ ∈ closedBall (sphereInDimension (n+1) hm i) (1/8) := by
  filter_upwards [ae_capMeasures_dist_le (sphereInDimension (n+1) hm) k i] with θ hθ
  change dist θ (sphereInDimension (n+1) hm i) ≤ 1/8
  linarith [capWidth_le k]

/-- Almost-everywhere support of a product of two probability measures.
The statement needs no measurability assumption on the supporting sets. -/
theorem ae_prod_mem_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} {t : Set β} (hs : ∀ᵐ x ∂μ, x ∈ s) (ht : ∀ᵐ y ∂ν, y ∈ t) :
    ∀ᵐ p ∂μ.prod ν, p ∈ s ×ˢ t := by
  have h₁ : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae hs, h₂.quasiMeasurePreserving.ae ht]
    with p hp hq
  exact ⟨hp, hq⟩

/-- Product support of the actual ordered probability marginals. -/
theorem ae_orderedQuadTube (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (o : Order4) :
    ∀ᵐ q ∂orderedQuadMeasure n hm k o, q ∈ orderedQuadTube n hm o := by
  unfold orderedQuadMeasure orderedQuadTube
  exact ae_prod_mem_of_ae (ae_capMarginal_tube n hm k o.1)
    (ae_prod_mem_of_ae (ae_capMarginal_tube n hm k o.2.1)
      (ae_prod_mem_of_ae (ae_capMarginal_tube n hm k o.2.2.1)
        (ae_capMarginal_tube n hm k o.2.2.2)))

theorem capTube_points_ne (n : ℕ) (hm : 4 ≤ n+1)
    (i j : Fin 4) (hij : i ≠ j) (x y : X (n+1))
    (hx : x ∈ closedBall (sphereInDimension (n+1) hm i) (1/8))
    (hy : y ∈ closedBall (sphereInDimension (n+1) hm j) (1/8)) : x ≠ y := by
  intro he
  have hsep := sphereInDimension_separation (n+1) hm hij
  have htri := dist_triangle (sphereInDimension (n+1) hm i) x (sphereInDimension (n+1) hm j)
  have hx' : dist x (sphereInDimension (n+1) hm i) ≤ 1/8 := hx
  have hy' : dist y (sphereInDimension (n+1) hm j) ≤ 1/8 := hy
  rw [dist_comm (sphereInDimension (n+1) hm i) x] at htri
  rw [← he] at hy'
  linarith

theorem orderedQuadTube_adjacent_ne (n : ℕ) (hm : 4 ≤ n+1) (o : Order4)
    (ho : o ∈ orders) (q : Quad (n+1)) (hq : q ∈ orderedQuadTube n hm o) :
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 := by
  have hi := orderFunction_injective o ho
  have h₁ : o.1 ≠ o.2.1 := hi.ne (by decide : (0 : Fin 4) ≠ 1)
  have h₂ : o.2.1 ≠ o.2.2.1 := hi.ne (by decide : (1 : Fin 4) ≠ 2)
  have h₃ : o.2.2.1 ≠ o.2.2.2 := hi.ne (by decide : (2 : Fin 4) ≠ 3)
  exact ⟨capTube_points_ne n hm _ _ h₁ _ _ hq.1 hq.2.1,
    capTube_points_ne n hm _ _ h₂ _ _ hq.2.1 hq.2.2.1,
    capTube_points_ne n hm _ _ h₃ _ _ hq.2.2.1 hq.2.2.2⟩

/-- For distinct unit points every positive radius is in the
finite-data regular region, including radius one. -/
theorem separated_mem_abelRegion (m : ℕ) {r : ℝ} (hr : 0 < r)
    (x y : X m) (hxy : x ≠ y) :
    (r,spherePairData m (x,y)) ∈ abelRegion m := by
  intro he
  have heq : r • x.1 = y.1 := sub_eq_zero.mp he
  have h := congrArg norm heq
  rw [norm_smul,Real.norm_of_nonneg hr.le,mem_unitSphere_iff.mp x.2,
    mem_unitSphere_iff.mp y.2,mul_one] at h
  apply hxy
  apply Subtype.ext
  simpa only [h,one_smul] using heq

/-- The weighted Abel kernel edge at radius `r` and sphere points `x, y`: the radial Euler word `w`
applied to the ambient Abel kernel, which stays smooth at `r = 1` for `x ≠ y`. -/
def ambientWeightedEdge (m : ℕ) (w : List ℝ) (r : ℝ) (x y : X m) : B m :=
  ambientRadialWord w (ambientAbelCLM m ((sphereMeasure m).real Set.univ))
    (r,spherePairData m (x,y))

theorem weightedAbelCM_apply_ambient (m : ℕ) (w : List ℝ) {r : ℝ} (hr : r ∈ U)
    (x y : X m) :
    weightedAbelCM m w r (x,y) = ambientWeightedEdge m w r x y :=
  kernelCM_apply (smooth_ambientRadialWord (abelRegion_isOpen m)
    (smooth_ambientAbelCLM m _) w).continuousOn (continuous_spherePairData m)
    (spherePair_mem_abelRegion m hr) (x,y)

/-- The scalar four-point pairing of the evaluation constant with the product of three ambient
weighted Abel edges, with edge words of exponents `(a₁, b₁)`, `(a₂, b₂)`, `(a₃, b₃)`. -/
def ambientWeightedQuadScalar (n : ℕ) (T : Finset (Fin (n+1))) (r : Radii)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) (q : Quad (n+1)) : ℝ :=
  inner ℝ (evaluationConstant n T)
    (ambientWeightedEdge (n+1) (edgeWord n a₁ b₁) r.1 q.1 q.2.1
      (ambientWeightedEdge (n+1) (edgeWord n a₂ b₂) r.2.1 q.2.1 q.2.2.1
        (ambientWeightedEdge (n+1) (edgeWord n a₃ b₃) r.2.2 q.2.2.1 q.2.2.2
          (cliffordEuclideanCoord (n+1) (ExistingMonogenicReproduction.ballKernelConstant n)))))

/-- The ambient form of the regularized four-point scalar: the sum of the four weighted edge
patterns of the four-operator expansion. -/
def ambientRegularizedQuadScalar (n : ℕ) (T : Finset (Fin (n+1))) (r : Radii)
    (q : Quad (n+1)) : ℝ :=
  ambientWeightedQuadScalar n T r 1 1 1 0 0 1 q +
    ambientWeightedQuadScalar n T r 1 1 0 0 0 2 q +
    ambientWeightedQuadScalar n T r 0 1 1 1 0 1 q +
    ambientWeightedQuadScalar n T r 0 1 0 1 0 2 q

theorem regularizedQuadScalar_eq_ambient (n : ℕ) (T : Finset (Fin (n+1))) (r : Radii)
    (hr₁ : r.1 ∈ U) (hr₂ : r.2.1 ∈ U) (hr₃ : r.2.2 ∈ U) (q : Quad (n+1)) :
    regularizedQuadScalar n T r q = ambientRegularizedQuadScalar n T r q := by
  simp only [regularizedQuadScalar,weightedQuadScalar,compactChainScalar,
    ambientRegularizedQuadScalar,ambientWeightedQuadScalar,
    weightedAbelCM_apply_ambient _ _ hr₁,weightedAbelCM_apply_ambient _ _ hr₂,
    weightedAbelCM_apply_ambient _ _ hr₃]

/-- The three-edge nonsingular region in actual radius/path space. -/
def ambientQuadRegion (m : ℕ) : Set (Radii × Quad m) :=
  {p | (p.1.1,spherePairData m (p.2.1,p.2.2.1)) ∈ abelRegion m ∧
    (p.1.2.1,spherePairData m (p.2.2.1,p.2.2.2.1)) ∈ abelRegion m ∧
    (p.1.2.2,spherePairData m (p.2.2.2.1,p.2.2.2.2)) ∈ abelRegion m}

theorem isOpen_ambientQuadRegion (m : ℕ) : IsOpen (ambientQuadRegion m) := by
  let F₁ := fun p : Radii × Quad m => (p.1.1,spherePairData m (p.2.1,p.2.2.1))
  let F₂ := fun p : Radii × Quad m => (p.1.2.1,spherePairData m (p.2.2.1,p.2.2.2.1))
  let F₃ := fun p : Radii × Quad m => (p.1.2.2,spherePairData m (p.2.2.2.1,p.2.2.2.2))
  have h₁ : Continuous F₁ := continuous_fst.fst.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.fst.prodMk continuous_snd.snd.fst))
  have h₂ : Continuous F₂ := continuous_fst.snd.fst.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.fst))
  have h₃ : Continuous F₃ := continuous_fst.snd.snd.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd))
  change IsOpen (F₁ ⁻¹' abelRegion m ∩ (F₂ ⁻¹' abelRegion m ∩ F₃ ⁻¹' abelRegion m))
  exact ((abelRegion_isOpen m).preimage h₁).inter
    (((abelRegion_isOpen m).preimage h₂).inter ((abelRegion_isOpen m).preimage h₃))

theorem continuousOn_ambientWeightedQuadScalar (n : ℕ) (T : Finset (Fin (n+1)))
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    ContinuousOn (fun p : Radii × Quad (n+1) =>
      ambientWeightedQuadScalar n T p.1 a₁ b₁ a₂ b₂ a₃ b₃ p.2)
      (ambientQuadRegion (n+1)) := by
  let m := n+1
  have hK (w : List ℝ) := (smooth_ambientRadialWord (abelRegion_isOpen m)
    (smooth_ambientAbelCLM m ((sphereMeasure m).real Set.univ)) w).continuousOn
  let F₁ := fun p : Radii × Quad m => (p.1.1,spherePairData m (p.2.1,p.2.2.1))
  let F₂ := fun p : Radii × Quad m => (p.1.2.1,spherePairData m (p.2.2.1,p.2.2.2.1))
  let F₃ := fun p : Radii × Quad m => (p.1.2.2,spherePairData m (p.2.2.2.1,p.2.2.2.2))
  have hF₁ : Continuous F₁ := continuous_fst.fst.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.fst.prodMk continuous_snd.snd.fst))
  have hF₂ : Continuous F₂ := continuous_fst.snd.fst.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.fst))
  have hF₃ : Continuous F₃ := continuous_fst.snd.snd.prodMk
    ((continuous_spherePairData m).comp (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd))
  have hm₁ : MapsTo F₁ (ambientQuadRegion m) (abelRegion m) := by
    intro p hp
    exact hp.1
  have hm₂ : MapsTo F₂ (ambientQuadRegion m) (abelRegion m) := by
    intro p hp
    exact hp.2.1
  have hm₃ : MapsTo F₃ (ambientQuadRegion m) (abelRegion m) := by
    intro p hp
    exact hp.2.2
  have h₁ : ContinuousOn (fun p : Radii × Quad m =>
      ambientWeightedEdge m (edgeWord n a₁ b₁) p.1.1 p.2.1 p.2.2.1)
      (ambientQuadRegion m) :=
    (hK (edgeWord n a₁ b₁)).comp' hF₁.continuousOn hm₁
  have h₂ : ContinuousOn (fun p : Radii × Quad m =>
      ambientWeightedEdge m (edgeWord n a₂ b₂) p.1.2.1 p.2.2.1 p.2.2.2.1)
      (ambientQuadRegion m) :=
    (hK (edgeWord n a₂ b₂)).comp' hF₂.continuousOn hm₂
  have h₃ : ContinuousOn (fun p : Radii × Quad m =>
      ambientWeightedEdge m (edgeWord n a₃ b₃) p.1.2.2 p.2.2.2.1 p.2.2.2.2)
      (ambientQuadRegion m) :=
    (hK (edgeWord n a₃ b₃)).comp' hF₃.continuousOn hm₃
  have hv : ContinuousOn (fun _ : Radii × Quad m =>
      cliffordEuclideanCoord m (ExistingMonogenicReproduction.ballKernelConstant n))
      (ambientQuadRegion m) := continuousOn_const
  have hb : ContinuousOn (fun _ : Radii × Quad m => evaluationConstant n T)
      (ambientQuadRegion m) := continuousOn_const
  exact hb.inner (h₁.clm_apply (h₂.clm_apply (h₃.clm_apply hv)))

theorem continuousOn_ambientRegularizedQuadScalar (n : ℕ) (T : Finset (Fin (n+1))) :
    ContinuousOn (fun p : Radii × Quad (n+1) => ambientRegularizedQuadScalar n T p.1 p.2)
      (ambientQuadRegion (n+1)) := by
  let F := fun a b c d e f (p : Radii × Quad (n+1)) =>
    ambientWeightedQuadScalar n T p.1 a b c d e f p.2
  have hc : ContinuousOn (sumWeightedEdgePatterns F) (ambientQuadRegion (n+1)) := by
    unfold sumWeightedEdgePatterns
    generalize weightedEdgePatterns = ps
    induction ps with
    | nil => exact continuousOn_const
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuousOn_ambientWeightedQuadScalar n T
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).add ih
  have he : sumWeightedEdgePatterns F =
      (fun p : Radii × Quad (n+1) => ambientRegularizedQuadScalar n T p.1 p.2) := by
    funext p
    simp only [sumWeightedEdgePatterns_eq, Pi.add_apply, F, ambientRegularizedQuadScalar]
  rw [← he]
  exact hc

/-- The compact radius box `[1/2, 3/2]³` about `(1, 1, 1)`. -/
def radiusBox : Set Radii :=
  Set.Icc (1/2 : ℝ) (3/2) ×ˢ (Set.Icc (1/2 : ℝ) (3/2) ×ˢ Set.Icc (1/2 : ℝ) (3/2))

theorem radiusBox_compact : IsCompact radiusBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem radiusBox_mem_nhds : radiusBox ∈ 𝓝 ((1,1,1) : Radii) := by
  have h : Set.Icc (1/2 : ℝ) (3/2) ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact prod_mem_nhds h (prod_mem_nhds h h)

theorem radiusBox_prod_tube_subset (n : ℕ) (hm : 4 ≤ n+1) (o : Order4) (ho : o ∈ orders) :
    radiusBox ×ˢ orderedQuadTube n hm o ⊆ ambientQuadRegion (n+1) := by
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := orderedQuadTube_adjacent_ne n hm o ho p.2 hp.2
  have hr₁ : 0 < p.1.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp.1.1.1
  have hr₂ : 0 < p.1.2.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp.1.2.1.1
  have hr₃ : 0 < p.1.2.2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp.1.2.2.1
  exact ⟨separated_mem_abelRegion _ hr₁ _ _ h₁,separated_mem_abelRegion _ hr₂ _ _ h₂,
    separated_mem_abelRegion _ hr₃ _ _ h₃⟩

theorem exists_ambientRegularizedQuadScalar_bound (n : ℕ) (hm : 4 ≤ n+1)
    (T : Finset (Fin (n+1))) (o : Order4) (ho : o ∈ orders) :
    ∃ C : ℝ, ∀ r ∈ radiusBox, ∀ q ∈ orderedQuadTube n hm o,
      ‖ambientRegularizedQuadScalar n T r q‖ ≤ C := by
  have hK := radiusBox_compact.prod (isCompact_orderedQuadTube n hm o)
  have hc : ContinuousOn (fun p : Radii × Quad (n+1) =>
      ‖ambientRegularizedQuadScalar n T p.1 p.2‖)
      (radiusBox ×ˢ orderedQuadTube n hm o) :=
    ((continuousOn_ambientRegularizedQuadScalar n T).mono
      (radiusBox_prod_tube_subset n hm o ho)).norm
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc
  refine ⟨C,?_⟩
  intro r hr q hq
  exact hC ⟨(r,q),⟨hr,hq⟩,rfl⟩

/-- The triples of radii in `(0, 1)³`. -/
def insideRadii : Set Radii := U ×ˢ (U ×ˢ U)

/-- The boundary value `r = (1, 1, 1)` of the regularized four-point scalar, integrated against the
ordered cap product measure of the order `o`. -/
def boundaryQuadIntegral (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) : ℝ :=
  ∫ q, ambientRegularizedQuadScalar n T (1,1,1) q ∂orderedQuadMeasure n hm k o

/-- Joint convergence at the boundary of the genuine regularized
ordered scalar pairing. Domination is on the actual separated
cap tube, not on all four sphere points. -/
theorem tendsto_regularizedEulerianPairing_boundaryQuadIntegral
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (o : Order4) (ho : o ∈ orders) :
    Tendsto (regularizedEulerianPairing n hm k T o)
      (𝓝[insideRadii] ((1,1,1) : Radii)) (𝓝 (boundaryQuadIntegral n hm k T o)) := by
  let μ := orderedQuadMeasure n hm k o
  let l := 𝓝[insideRadii] ((1,1,1) : Radii)
  have hTube := ae_orderedQuadTube n hm k o
  have hInside : ∀ᶠ r : Radii in l, r ∈ insideRadii := self_mem_nhdsWithin
  have hBox : ∀ᶠ r : Radii in l, r ∈ radiusBox :=
    nhdsWithin_le_nhds radiusBox_mem_nhds
  obtain ⟨C,hC⟩ := exists_ambientRegularizedQuadScalar_bound n hm T o ho
  have hD : Tendsto (fun r : Radii => ∫ q, regularizedQuadScalar n T r q ∂μ) l
      (𝓝 (boundaryQuadIntegral n hm k T o)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · refine Eventually.of_forall fun r => ?_
      have hs := (integral_sumWeightedEdgePatterns μ (weightedQuadScalar n T r)
        (integrable_weightedQuadScalar n hm k T o r)).1
      have hreg : Integrable (regularizedQuadScalar n T r) μ := by
        have he : sumWeightedEdgePatterns (weightedQuadScalar n T r) =
            regularizedQuadScalar n T r := by
          funext q
          simp only [sumWeightedEdgePatterns_eq, Pi.add_apply, regularizedQuadScalar]
        rwa [he] at hs
      exact hreg.aestronglyMeasurable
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
          (𝓝 (((1,1,1) : Radii),q))
          (𝓝 (ambientRegularizedQuadScalar n T (1,1,1) q)) := hc
      have ht : Tendsto (fun r : Radii => ambientRegularizedQuadScalar n T r q) l
          (𝓝 (ambientRegularizedQuadScalar n T (1,1,1) q)) :=
        (hc'.comp (hp.tendsto ((1,1,1) : Radii))).mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [hInside] with r hr
      exact (regularizedQuadScalar_eq_ambient n T r hr.1 hr.2.1 hr.2.2 q).symm
  apply hD.congr'
  filter_upwards [hInside] with r hr
  exact (regularizedEulerianPairing_eq_quadIntegral n hm k T o r hr.1 hr.2.1 hr.2.2).symm

/-- The interior approach filter is nontrivial. It suffices to embed
the one-dimensional interior approach diagonally; the convergence
theorems above are still joint, not merely diagonal. -/
theorem insideRadii_nhdsWithin_neBot :
    (𝓝[insideRadii] ((1,1,1) : Radii)).NeBot := by
  have hu : (1 : ℝ) ∈ closure U := by
    rw [show U = Set.Ioo (0 : ℝ) 1 from rfl,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  let : (𝓝[U] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  let d : ℝ → Radii := fun t => (t,t,t)
  have hd : Continuous d := continuous_id.prodMk (continuous_id.prodMk continuous_id)
  have ht : Tendsto d (𝓝[U] (1 : ℝ)) (𝓝[insideRadii] ((1,1,1) : Radii)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hd.tendsto 1).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := U) (a := (1 : ℝ))] with t ht
    exact ⟨ht,ht,ht⟩
  exact neBot_of_le ht

/-- The two genuine limits identify each unregularized operator
pairing with its ambient boundary integral on the compact ordered
cap support. No limit at the singular diagonal is taken. -/
theorem orderedEulerianPairing_eq_boundaryQuadIntegral
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (o : Order4) (ho : o ∈ orders) :
    cauchyEvaluation n hm k T 0
      (orderedChain (rapidEulerianL n hm k) (ballRapid n) o).1 =
      boundaryQuadIntegral n hm k T o := by
  let := insideRadii_nhdsWithin_neBot
  exact tendsto_nhds_unique
    ((tendsto_regularizedEulerianPairing n hm k T o).mono_left nhdsWithin_le_nhds)
    (tendsto_regularizedEulerianPairing_boundaryQuadIntegral n hm k T o ho)

/-- The ORIGINAL mixed coefficient is exactly a sum of the 24
boundary four-point weighted kernel integrals. The pointwise
identification of their grade-four coefficients with fourOperator
and the finite-product measure reindexing remain separate. -/
theorem mixedCoefficient_eq_boundaryQuadIntegral_sum
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k =
      (orders.map (boundaryQuadIntegral n hm k
        (ExistingClifford.firstFourBlade (n+1) hm))).sum := by
  rw [mixedCoefficient_eq_eulerian_orderedPairings]
  congr 1
  apply List.map_congr_left
  intro o ho
  exact orderedEulerianPairing_eq_boundaryQuadIntegral n hm k _ o ho

end CliffordAnalysis.SzegoDiagonals.ExistingAbelSeparatedLimit
