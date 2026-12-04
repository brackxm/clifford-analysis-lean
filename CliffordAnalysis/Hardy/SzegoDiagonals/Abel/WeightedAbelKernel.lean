/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Analysis.CompactKernelOperator
public import ClassicalAnalysis.SzegoDiagonals.Abel.WeightedAbelKernel
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.EulerianAbelEdges

@[expose] public section

/-!
# Actual weighted Abel operators are radial derivatives of the literal kernel

On every interior radius the literal Abel kernel is jointly smooth
on compact sphere pairs. Differentiate in the sup norm of continuous
operator-valued kernels and apply the bounded integration map. Its
continuous spectral projections give precisely the differentiated
monomials r^d. This identifies all finite words of radial Euler
shifts, in particular every edge of the four-term expansion.

The same finite-data weighted kernels are smooth at radius one
when the two sphere points are separated. No differentiation of a
singular boundary integral is used.

-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

open ClassicalAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

open ExistingCompactKernelOperator ExistingParametricL2 ExistingParametricSchur
open ExistingAbelRegularity ExistingAbelOperatorKernel ExistingAbelKernel
open ExistingEulerianAbelEdges ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingChainCoefficient ExistingCauchyColumn ExistingRadialFamily
open ExistingMonogenicReproduction
open ReproducingDifferentiation

/-- The Euclidean coordinate space `ℝ^(2^m)` of the Clifford algebra `ℝ_{0,m}`, indexed by
blades. -/
abbrev V (m : ℕ) := EuclideanSpace ℝ (Finset (Fin m))
/-- Bounded real-linear operators on the Clifford coordinate space `V m`. -/
abbrev B (m : ℕ) := V m →L[ℝ] V m
/-- Ordered pairs of ambient points, the finite data of a two-point kernel. -/
abbrev Q (m : ℕ) := Ambient m × Ambient m


/-- Finite-data nonsingular region, also valid at separated pairs
on the boundary of the radius interval. -/
def abelRegion (m : ℕ) : Set (ℝ × Q m) :=
  {z | z.1 • z.2.1 - z.2.2 ≠ 0}

theorem abelRegion_isOpen (m : ℕ) : IsOpen (abelRegion m) := by
  have h : Continuous (fun z : ℝ × Q m => z.1 • z.2.1 - z.2.2) :=
    (continuous_fst.smul continuous_snd.fst).sub continuous_snd.snd
  change IsOpen ((fun z : ℝ × Q m => z.1 • z.2.1 - z.2.2) ⁻¹'
    {v : Ambient m | v ≠ 0})
  exact (isOpen_ne : IsOpen {v : Ambient m | v ≠ 0}).preimage h

/-- Euclidean coordinates of the Abel kernel `σ⁻¹ |r x − y|^(−m) (1 + r x y)` at radius `r`
and ambient points `x`, `y`, with `σ` the area of the sphere. -/
def ambientAbelCoord (m : ℕ) (σ : ℝ) (z : ℝ × Q m) : V m :=
  (σ⁻¹ * (‖z.1 • z.2.1-z.2.2‖^m)⁻¹) •
    (cliffordEuclideanCoord m 1 +
      z.1 • cliffordMulE2 m (vectorCoordinates m z.2.1) (vectorCoordinates m z.2.2))

theorem smooth_ambientAbelCoord (m : ℕ) (σ : ℝ) :
    ContDiffOn ℝ ∞ (ambientAbelCoord m σ) (abelRegion m) := by
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Q m => z.1 • z.2.1-z.2.2) :=
    (contDiff_fst.smul contDiff_snd.fst).sub contDiff_snd.snd
  have hne : ∀ z ∈ abelRegion m, z.1 • z.2.1-z.2.2 ≠ 0 := fun _ hz => hz
  have hnorm := hd.contDiffOn.norm ℝ hne
  have hinv := (hnorm.pow m).inv
    (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne z hz)))
  have hv := (vectorCoordinates m).contDiff (n := ∞)
  have hmul := (cliffordMulE2 m).contDiff (n := ∞)
  have hleft : ContDiff ℝ ∞ (fun z : ℝ × Q m => vectorCoordinates m z.2.1) :=
    hv.comp contDiff_snd.fst
  have hright : ContDiff ℝ ∞ (fun z : ℝ × Q m => vectorCoordinates m z.2.2) :=
    hv.comp contDiff_snd.snd
  have hprod : ContDiff ℝ ∞ (fun z : ℝ × Q m =>
      cliffordMulE2 m (vectorCoordinates m z.2.1) (vectorCoordinates m z.2.2)) :=
    (hmul.comp hleft).clm_apply hright
  exact ((contDiffOn_const (c := σ⁻¹)).mul hinv).smul
    ((contDiffOn_const (c := cliffordEuclideanCoord m 1)).add
      (contDiffOn_fst.smul hprod.contDiffOn))

/-- Left Clifford multiplication by the Abel kernel `ambientAbelCoord m σ z`, as an operator on
the coordinate space. -/
def ambientAbelCLM (m : ℕ) (σ : ℝ) (z : ℝ × Q m) : B m :=
  cliffordMulE2 m (ambientAbelCoord m σ z)

theorem smooth_ambientAbelCLM (m : ℕ) (σ : ℝ) :
    ContDiffOn ℝ ∞ (ambientAbelCLM m σ) (abelRegion m) :=
  (cliffordMulE2 m).contDiff.comp_contDiffOn (smooth_ambientAbelCoord m σ)

/-- The pair of ambient points underlying a pair of points of the unit sphere. -/
def spherePairData (m : ℕ) (p : unitSphere m × unitSphere m) : Q m :=
  (p.1.1,p.2.1)

theorem continuous_spherePairData (m : ℕ) : Continuous (spherePairData m) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem spherePair_mem_abelRegion (m : ℕ) {r : ℝ} (hr : r ∈ U)
    (p : unitSphere m × unitSphere m) :
    (r,spherePairData m p) ∈ abelRegion m := by
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  change ‖r • p.1.1‖ = ‖p.2.1‖ at h
  rw [norm_smul,Real.norm_of_nonneg hr.1.le,mem_unitSphere_iff.mp p.1.2,
    mem_unitSphere_iff.mp p.2.2,mul_one] at h
  exact hr.2.ne h

theorem ambientAbelCoord_eq_literal (m : ℕ) (σ : ℝ) (r : ℝ)
    (θ η : unitSphere m) :
    ambientAbelCoord m σ (r,spherePairData m (θ,η)) =
      cliffordEuclideanCoord m (abelKernel σ (euclideanSpaceEquiv m θ)
        (euclideanSpaceEquiv m η) r) := by
  rw [abelKernel_eq_norm_formula]
  simp only [ambientAbelCoord,spherePairData,vectorCoordinates_apply,
    cliffordMulE2_apply,map_smul,map_add,mul_inv_rev]
  rw [mul_comm]

/-- The Abel kernel at radius `r`, restricted to pairs of sphere points, as a continuous
operator-valued kernel on the sphere. -/
def abelCM (m : ℕ) (r : ℝ) : CompactKernel (unitSphere m) (V m) :=
  kernelCM (ambientAbelCLM m ((sphereMeasure m).real Set.univ)) (spherePairData m) r

theorem smooth_abelCM (m : ℕ) : ContDiffOn ℝ ∞ (abelCM m) U :=
  smoothOn_kernelCM (abelRegion_isOpen m) (smooth_ambientAbelCLM m _)
    (continuous_spherePairData m) isOpen_Ioo (fun _r hr p => spherePair_mem_abelRegion m hr p)

theorem abelCM_apply_literal (m : ℕ) {r : ℝ} (hr : r ∈ U) (θ η : unitSphere m) :
    abelCM m r (θ,η) = cliffordMulE2 m (cliffordEuclideanCoord m
      (abelKernel ((sphereMeasure m).real Set.univ)
        (euclideanSpaceEquiv m θ) (euclideanSpaceEquiv m η) r)) := by
  rw [abelCM,kernelCM_apply (smooth_ambientAbelCLM m _).continuousOn
    (continuous_spherePairData m) (spherePair_mem_abelRegion m hr)]
  rw [ambientAbelCLM,ambientAbelCoord_eq_literal]

/-- The radial word `w` of Euler shifts applied to the Abel kernel at radius `r`, as a continuous
operator-valued kernel on the sphere. -/
def weightedAbelCM (m : ℕ) (w : List ℝ) (r : ℝ) :
    CompactKernel (unitSphere m) (V m) :=
  kernelCM (ambientRadialWord w (ambientAbelCLM m ((sphereMeasure m).real Set.univ)))
    (spherePairData m) r

theorem weightedAbelCM_eq_radialWord (m : ℕ) (w : List ℝ) {r : ℝ} (hr : r ∈ U) :
    weightedAbelCM m w r = radialWord w (abelCM m) r := by
  ext p : 1
  have h := radialWord_clm isOpen_Ioo (smooth_abelCM m)
    (ContinuousMap.evalCLM ℝ p) w hr
  have hbase : EqOn (fun t => abelCM m t p)
      (fun t => ambientAbelCLM m ((sphereMeasure m).real Set.univ)
        (t,spherePairData m p)) U := by
    intro t ht
    exact kernelCM_apply (smooth_ambientAbelCLM m _).continuousOn
      (continuous_spherePairData m) (spherePair_mem_abelRegion m ht) p
  have hslice := ambientRadialWord_slice (abelRegion_isOpen m)
    (smooth_ambientAbelCLM m ((sphereMeasure m).real Set.univ))
    (spherePairData m p) w (spherePair_mem_abelRegion m hr p)
  rw [weightedAbelCM,kernelCM_apply
    (smooth_ambientRadialWord (abelRegion_isOpen m) (smooth_ambientAbelCLM m _) w).continuousOn
    (continuous_spherePairData m) (spherePair_mem_abelRegion m hr)]
  exact hslice.symm.trans ((radialWord_congr_on isOpen_Ioo hbase w hr).symm.trans h)

/-- The integral operator on `L²` of the sphere with kernel `weightedAbelCM m w r`. -/
def weightedAbelOperator (m : ℕ) (w : List ℝ) (r : ℝ) :
    CliffordSphereL2 m →L[ℝ] CliffordSphereL2 m :=
  compactKernelOperator (sphereMeasure m) (weightedAbelCM m w r)

/-- Coordinate conversion for the existing Clifford-valued integral,
under actual integrability of the Euclidean-coordinate integrand. -/
theorem cliffordEuclideanCoord_sphereIntegral {m : ℕ}
    (F : unitSphere m → EuclideanCliffordAlgebra m)
    (hF : Integrable (fun η => cliffordEuclideanCoord m (F η)) (sphereMeasure m)) :
    cliffordEuclideanCoord m (sphereIntegral F) =
      ∫ η, cliffordEuclideanCoord m (F η) ∂sphereMeasure m := by
  let L := cliffordCoordinatesEuclideanEquiv m
  have hF' : Integrable (sphereCoordinates F) (sphereMeasure m) := by
    have h := L.symm.toContinuousLinearMap.integrable_comp hF
    have he : (fun η : unitSphere m => L.symm.toContinuousLinearMap
        (cliffordEuclideanCoord m (F η))) = sphereCoordinates F := by
      funext η
      change L.symm (cliffordEuclideanCoord m (F η)) =
        euclideanCliffordCoordinateEquiv m (F η)
      rw [cliffordEuclideanCoord_apply]
      exact L.symm_apply_apply _
    change Integrable (fun η : unitSphere m => L.symm.toContinuousLinearMap
      (cliffordEuclideanCoord m (F η))) (sphereMeasure m) at h
    rw [he] at h
    exact h
  rw [cliffordEuclideanCoord_apply,euclideanCliffordCoordinateEquiv_sphereIntegral]
  exact (L.toContinuousLinearMap.integral_comp_comm hF').symm

/-- The undifferentiated compact integration operator is exactly the
already identified spherical Abel operator after Hardy projection. -/
theorem compactAbelOperator_eq_actual (m : ℕ) (hm : 3 ≤ m) {r : ℝ} (hr : r ∈ U) :
    compactKernelOperator (sphereMeasure m) (abelCM m r) = abelKernelOperator m r := by
  ext f : 1
  apply Lp.ext
  have hrep := compactKernelOperator_rep (sphereMeasure m) (abelCM m r)
  have hA := abelKernelOperator_ae_eq_integral hm f r hr.1.le hr.2
  filter_upwards [hrep.ae_eq f,hrep.integrable f,hA] with θ hθ hi ha
  rw [hθ]
  have hpoint (η : unitSphere m) :
      abelCM m r (θ,η) (f η) =
        cliffordEuclideanCoord m
          (abelKernel ((sphereMeasure m).real Set.univ)
            (euclideanSpaceEquiv m θ) (euclideanSpaceEquiv m η) r *
              sphereL2Clifford f η) := by
    rw [abelCM_apply_literal m hr,← (cliffordEuclideanCoord m).apply_symm_apply (f η),
      cliffordMulE2_apply]
    rfl
  change Integrable (fun η => abelCM m r (θ,η) (f η)) _ at hi
  simp_rw [hpoint] at hi
  simp only [schurIntegral]
  simp_rw [hpoint]
  rw [← cliffordEuclideanCoord_sphereIntegral _ hi,← ha]
  exact (cliffordEuclideanCoord m).apply_symm_apply _

/-- Exact mode identity for every weighted compact kernel operator
on arbitrary L² input, including exterior modes. -/
theorem weightedAbelOperator_projection (m : ℕ) (hm : 3 ≤ m) (w : List ℝ)
    (r : ℝ) (hr : r ∈ U) (f : CliffordSphereL2 m) (j : ℕ ⊕ ℕ) :
    (sphericalDiracPiece m j).starProjection (weightedAbelOperator m w r f) =
      match j with
      | .inl d => (wordWeight w d*r^d) • (sphericalDiracPiece m (.inl d)).starProjection f
      | .inr _ => 0 := by
  let L := (sphericalDiracPiece m j).starProjection.comp
    (compactKernelApply (sphereMeasure m) f)
  have h := radialWord_clm isOpen_Ioo (smooth_abelCM m) L w hr
  change radialWord w (fun t => L (abelCM m t)) r =
    (sphericalDiracPiece m j).starProjection
      (compactKernelOperator (sphereMeasure m) (radialWord w (abelCM m) r) f) at h
  rw [weightedAbelOperator,weightedAbelCM_eq_radialWord m w hr,← h]
  cases j with
  | inl d =>
      have he : EqOn (fun t => L (abelCM m t))
          (fun t : ℝ => t^d • (sphericalDiracPiece m (.inl d)).starProjection f) U := by
        intro t ht
        change (sphericalDiracPiece m (.inl d)).starProjection
          (compactKernelOperator (sphereMeasure m) (abelCM m t) f) = _
        rw [compactAbelOperator_eq_actual m hm ht,abelKernelOperator,
          ContinuousLinearMap.comp_apply,starProjection_sphereAbelL2,
          starProjection_inl_hardyProjection]
        simp [ExistingAbelRegularity.abelCoeff,abelDegree,abelRadius_eq ⟨ht.1.le,ht.2.le⟩]
      exact (radialWord_congr_on isOpen_Ioo he w hr).trans (radialWord_pow_smul w d _ hr)
  | inr d =>
      have he : EqOn (fun t => L (abelCM m t)) (fun _ => (0 : CliffordSphereL2 m)) U := by
        intro t ht
        change (sphericalDiracPiece m (.inr d)).starProjection
          (compactKernelOperator (sphereMeasure m) (abelCM m t) f) = 0
        rw [compactAbelOperator_eq_actual m hm ht,abelKernelOperator,
          ContinuousLinearMap.comp_apply,starProjection_sphereAbelL2]
        have hh : hardyProjection m f ∈ hardyL2 m :=
          (hardyL2 m).starProjection_apply_mem f
        rw [starProjection_inr_eq_zero_of_mem_hardyL2 hh d,smul_zero]
      have hz : radialWord w (fun _ : ℝ => (0 : CliffordSphereL2 m)) r = 0 :=
        congrFun (radialWord_zero w) r
      exact (radialWord_congr_on isOpen_Ioo he w hr).trans hz

/-- The radial word of `b` shifts by `n` followed by `a` shifts by `0`, of eigenvalue
`(d + n)^b d^a` on `r ^ d`. -/
def edgeWord (n a b : ℕ) : List ℝ :=
  List.replicate b (n : ℝ) ++ List.replicate a 0

theorem wordWeight_edgeWord (n a b d : ℕ) :
    wordWeight (edgeWord n a b) d = ((d : ℝ)+(n : ℝ))^b*(d : ℝ)^a := by
  simp [wordWeight,edgeWord,List.map_replicate,List.prod_append,List.prod_replicate]

/-- Main edge identification on arbitrary L² input: the weighted
radial derivative automatically includes the Hardy projection. -/
theorem weightedAbelOperator_eq_weightedRapidEdge (n : ℕ) (hm : 3 ≤ n+1)
    (r : ℝ) (hr : r ∈ U) (a b : ℕ) (f : CliffordSphereL2 (n+1)) (g : Rapid (n+1))
    (hg : g.1 = hardyProjection (n+1) f) :
    weightedAbelOperator (n+1) (edgeWord n a b) r f =
      (weightedRapidEdge n r a b g).1 := by
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  cases j with
  | inl d =>
      rw [weightedAbelOperator_projection _ hm _ r hr,starProjection_weightedRapidEdge_inl,
        hg,starProjection_inl_hardyProjection]
      change (wordWeight (edgeWord n a b) d * r^d) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection f = _
      rw [wordWeight_edgeWord]
      simp [ExistingAbelRegularity.abelCoeff,abelDegree,abelRadius_eq ⟨hr.1.le,hr.2.le⟩]
  | inr d =>
      rw [weightedAbelOperator_projection _ hm _ r hr,
        starProjection_inr_eq_zero_of_mem_hardyL2 (rapid_mem (weightedRapidEdge n r a b g)).1]

end CliffordAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingEulerianAbelEdges ExistingWeightedAbelKernel
open ExistingEulerianSubsetRecurrence

theorem weightedRapidEdge_capHom_eq_kernel (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (i : Fin 4) (r : ℝ) (hr : r ∈ U) (a b : ℕ) (f : Rapid (n+1)) :
    (weightedRapidEdge n r a b (capHom n hm Pprof i f)).1 =
      weightedAbelOperator (n+1) (edgeWord n a b) r (capMultiplier n hm Pprof i f.1) :=
  (weightedAbelOperator_eq_weightedRapidEdge n (by omega) r hr a b _ _ rfl).symm

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

open ClassicalAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

open ExistingCompactKernelOperator ExistingParametricL2 ExistingParametricSchur
open ExistingAbelRegularity ExistingAbelOperatorKernel ExistingAbelKernel
open ExistingEulerianAbelEdges ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingChainCoefficient ExistingCauchyColumn ExistingRadialFamily
open ExistingMonogenicReproduction
open ReproducingDifferentiation

/-- Actual cap input, so that all intervening Hardy projections can
be absorbed into the three weighted integral operators. -/
theorem weightedRapidEdge_capHom_eq_kernel (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (r : ℝ) (hr : r ∈ U) (a b : ℕ) (f : Rapid (n+1)) :
    (weightedRapidEdge n r a b (capHom n hm k i f)).1 =
      weightedAbelOperator (n+1) (edgeWord n a b) r (capMultiplier n hm k i f.1) :=
  ExistingGeneralRadial.weightedRapidEdge_capHom_eq_kernel n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i r hr a b f

end CliffordAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel
