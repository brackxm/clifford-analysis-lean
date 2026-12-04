/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Paravector.EvenSubalgebra
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.StrictConvexity

@[expose] public section

/-!
# Full-algebra paravector Hardy space and reproducing kernel

The paravector Hardy subspace is defined independently: take the closed
real linear span in the actual Cl(0,3)-valued boundary L² space of
traces of globally smooth functions satisfying the paravector
Cauchy--Riemann equation in the domain. The trace uses the original
surface measure.

The two already verified coefficient maps transport smooth traces,
hence their closures. The image is precisely the even part of the
actual vector Hardy space. Define the paravector Cauchy evaluation
column by decoding the even vector Cauchy representative; its pairing
is independently the Cl(0,3)-valued integral. Orthogonally project this
evaluation column onto the independently defined Hardy space. The
projection is exactly the decoded vector Szego column, and reproduces
the smooth monogenic tests as well as the Cauchy extensions of all
Hardy classes. The full Clifford pairing gives uniqueness.

The resulting paravector kernel is the pairing of its actual columns.
In dimension four the strictly convex plateau-profile theorem transfers
with the same two coefficients and reciprocal boundary-area bound.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorHardy

open ExistingPaperParavectorAlgebra ExistingPaperParavectorTransport
open ExistingPaperParavectorEven
open ExistingPaperEqualAmplitude ExistingPaperSymmetryConclusion
open ExistingPaperConvexity

/-! ## General-dimensional closed Hardy space and kernel -/

/-- Integrability of actual paravector smooth traces. The already proved
linear decoder of the embedded smooth vector trace gives the estimate. -/
theorem memLp_paravectorTraceN {n : ℕ} (D : SmoothDomain (n+1))
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n} (hf : ParavectorSmoothN f) :
    MemLp (fun x => cliffordEuclideanCoord n (f (euclideanSpaceEquiv (n+1) x)))
      2 D.surfaceMeasure := by
  have h := memLp_boundary_of_cliffordSmooth (D := D) (paravectorSmooth_embedN hf)
  apply ((decodeE2MapN n).comp_memLp' h).ae_eq
  filter_upwards [] with x
  change (decodeE2MapN n) (cliffordEuclideanCoord (n+1)
    ((paravectorEmbedN n) (f (euclideanSpaceEquiv (n+1) x)))) = _
  rw [decodeE2Map_applyN,paravectorDecode_embedN]

/-- The actual trace in the paravector coefficient space. -/
def paravectorTraceN {n : ℕ} (D : SmoothDomain (n+1)) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n)
    (hf : ParavectorSmoothN f) : ParavectorBoundaryL2N D :=
  (memLp_paravectorTraceN D hf).toLp _

theorem paravectorTrace_aeN {n : ℕ} (D : SmoothDomain (n+1)) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n)
    (hf : ParavectorSmoothN f) :
    paravectorTraceN D f hf =ᵐ[D.surfaceMeasure]
      fun x => cliffordEuclideanCoord n (f (euclideanSpaceEquiv (n+1) x)) :=
  (memLp_paravectorTraceN D hf).coeFn_toLp

theorem paravectorTrace_embedN {n : ℕ} (D : SmoothDomain (n+1)) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n)
    (hf : ParavectorSmoothN f) :
    paravectorBoundaryMapN D (paravectorTraceN D f hf) =
      boundaryL2 D (fun x => (paravectorEmbedN n) (f (euclideanSpaceEquiv (n+1) x))) := by
  apply Lp.ext
  filter_upwards [paravectorBoundaryMap_aeN D (paravectorTraceN D f hf),
    paravectorTrace_aeN D f hf,
    boundaryL2_ae_eq (memLp_boundary_of_cliffordSmooth (D := D)
      (paravectorSmooth_embedN hf))] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,paravectorE2MapN_apply]

theorem decodeBoundary_traceN {n : ℕ} (D : SmoothDomain (n+1)) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hf : CliffordSmooth f) :
    decodeBoundaryMapN D (boundaryL2 D (fun x => f (euclideanSpaceEquiv (n+1) x))) =
      paravectorTraceN D (fun y => (paravectorDecodeN n) (f y)) (paravectorSmooth_decodeN hf) := by
  apply Lp.ext
  filter_upwards [decodeBoundaryMap_aeN D (boundaryL2 D (fun x => f (euclideanSpaceEquiv (n+1) x))),
    boundaryL2_ae_eq (memLp_boundary_of_cliffordSmooth (D := D) hf),
    paravectorTrace_aeN D (fun y => (paravectorDecodeN n) (f y)) (paravectorSmooth_decodeN hf)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,decodeE2Map_applyN]

/-- The generating set is specified using the independent paravector
differential equation, not using membership in the vector Hardy space. -/
def paravectorTraceGeneratorsN {n : ℕ} (D : SmoothDomain (n+1)) : Set (ParavectorBoundaryL2N D) :=
  {g | ∃ f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n,
    ∃ hf : ParavectorMonogenicOnN (domainInner D) f, paravectorTraceN D f hf.1 = g}

/-- The paravector Hardy space: the closed span of the boundary traces of paravector monogenic
functions on the domain. -/
def paravectorHardyN {n : ℕ} (D : SmoothDomain (n+1)) : Submodule ℝ (ParavectorBoundaryL2N D) :=
  (Submodule.span ℝ (paravectorTraceGeneratorsN D)).topologicalClosure

theorem paravectorHardy_isClosedN {n : ℕ} (D : SmoothDomain (n+1)) :
    IsClosed (paravectorHardyN D : Set (ParavectorBoundaryL2N D)) :=
  (Submodule.span ℝ (paravectorTraceGeneratorsN D)).isClosed_topologicalClosure

instance paravectorHardy_hasOrthogonalProjectionN {n : ℕ} (D : SmoothDomain (n+1)) :
    (paravectorHardyN D).HasOrthogonalProjection := by
  let : CompleteSpace (paravectorHardyN D) :=
    (paravectorHardy_isClosedN D).completeSpace_coe
  infer_instance

theorem paravectorTrace_mem_hardyN {n : ℕ} (D : SmoothDomain (n+1)) {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n}
    (hf : ParavectorMonogenicOnN (domainInner D) f) :
    paravectorTraceN D f hf.1 ∈ paravectorHardyN D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f,hf,rfl⟩)

/-- Forward transport on the entire closed Hardy space. -/
theorem paravectorBoundaryMap_mem_hardyN {n : ℕ} (D : SmoothDomain (n+1))
    {f : ParavectorBoundaryL2N D} (hf : f ∈ paravectorHardyN D) :
    paravectorBoundaryMapN D f ∈ hardyPlusBoundary D := by
  let W := Submodule.span ℝ (paravectorTraceGeneratorsN D)
  let K := hardyPlusBoundary D
  let E := paravectorBoundaryMapN D
  have hK : IsClosed (K : Set (HypersurfaceL2 D)) :=
    (LinearMap.range (boundaryTraceL2 D (monogenicInner D) fun _ hg => hg.1)).isClosed_topologicalClosure
  have hc : IsClosed ((K.comap E.toLinearMap : Submodule ℝ
      (ParavectorBoundaryL2N D)) : Set (ParavectorBoundaryL2N D)) :=
    hK.preimage E.continuous
  have hle : W ≤ K.comap E.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change E (paravectorTraceN D g hg.1) ∈ K
    rw [show E (paravectorTraceN D g hg.1) =
      boundaryL2 D (fun x => (paravectorEmbedN n) (g (euclideanSpaceEquiv (n+1) x))) from
      paravectorTrace_embedN D g hg.1]
    exact Submodule.le_topologicalClosure _
      ⟨⟨fun x => (paravectorEmbedN n) (g x),paravectorMonogenicOn_embedN D hg⟩,rfl⟩
  exact (W.topologicalClosure_minimal hle hc hf : f ∈ K.comap E.toLinearMap)

/-- Reverse transport on the entire vector Hardy closure; the odd part
is removed by the decoder. -/
theorem decodeBoundaryMap_mem_hardyN {n : ℕ} (D : SmoothDomain (n+1))
    {f : HypersurfaceL2 D} (hf : f ∈ hardyPlusBoundary D) :
    decodeBoundaryMapN D f ∈ paravectorHardyN D := by
  let W := LinearMap.range (boundaryTraceL2 D (monogenicInner D) fun _ hg => hg.1)
  let K := paravectorHardyN D
  let R := decodeBoundaryMapN D
  have hc : IsClosed ((K.comap R.toLinearMap : Submodule ℝ
      (HypersurfaceL2 D)) : Set (HypersurfaceL2 D)) :=
    (paravectorHardy_isClosedN D).preimage R.continuous
  have hle : W ≤ K.comap R.toLinearMap := by
    rintro _ ⟨g,rfl⟩
    change R (boundaryL2 D (fun x => g.1 (euclideanSpaceEquiv (n+1) x))) ∈ K
    rw [show R (boundaryL2 D (fun x => g.1 (euclideanSpaceEquiv (n+1) x))) =
      paravectorTraceN D (fun y => (paravectorDecodeN n) (g.1 y))
        (paravectorSmooth_decodeN g.2.1) from decodeBoundary_traceN D g.1 g.2.1]
    exact paravectorTrace_mem_hardyN D (paravectorMonogenicOn_decodeN D g.2)
  exact (W.topologicalClosure_minimal hle hc hf : f ∈ K.comap R.toLinearMap)

/-- The image of the independent paravector Hardy space is precisely
the involution-fixed part of the actual vector Hardy space. -/
theorem paravectorHardy_image_iffN {n : ℕ} (D : SmoothDomain (n+1)) (f : HypersurfaceL2 D) :
    f ∈ (paravectorHardyN D).map (paravectorBoundaryMapN D).toLinearMap ↔
      f ∈ hardyPlusBoundary D ∧ involuteL2 D f = f := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨paravectorBoundaryMap_mem_hardyN D hg,embedBoundary_fixedN D g⟩
  · rintro ⟨hf,he⟩
    exact ⟨decodeBoundaryMapN D f,decodeBoundaryMap_mem_hardyN D hf,
      embedBoundary_decode_of_fixedN D he⟩

/-- The Cauchy evaluation representative in the full paravector
coefficient space. The actual vector representative is even; decoding
it does not introduce any scale factor. -/
def paravectorCauchyColumnN {n : ℕ} (D : SmoothDomain (n+1)) (x : EuclideanPoint (n+1)) :
    ParavectorBoundaryL2N D :=
  decodeBoundaryMapN D (cauchyKernelL2 D x)

theorem paravectorCauchyColumn_embedN {n : ℕ} (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)}
    (hx : x ∈ domainInner D) :
    paravectorBoundaryMapN D (paravectorCauchyColumnN D x) = cauchyKernelL2 D x :=
  embedBoundary_decode_of_fixedN D
    (involuteL2_cauchyKernelL2 (notMem_domainBoundary_of_mem_domainInner D hx))

/-- Evaluation of a boundary class through its paravector Cauchy
extension, using the independently defined full Clifford pairing. -/
def paravectorEvaluationN {n : ℕ} (D : SmoothDomain (n+1)) (x : EuclideanPoint (n+1))
    (g : ParavectorBoundaryL2N D) : EuclideanCliffordAlgebra n :=
  paravectorBoundaryPairingN D (paravectorCauchyColumnN D x) g

/-- The actual orthogonal projection in the independent paravector
Hardy space. It is not defined as a decoded Szego column. -/
def paravectorSzegoColumnN {n : ℕ} (D : SmoothDomain (n+1)) (x : EuclideanPoint (n+1)) :
    ParavectorBoundaryL2N D :=
  (paravectorHardyN D).starProjection (paravectorCauchyColumnN D x)

theorem paravectorSzegoColumn_memN {n : ℕ} (D : SmoothDomain (n+1)) (x : EuclideanPoint (n+1)) :
    paravectorSzegoColumnN D x ∈ paravectorHardyN D :=
  Submodule.starProjection_apply_mem _ _

/-- Uniqueness of the orthogonal projection identifies the independently
constructed paravector Szego column with the decoded vector column. -/
theorem paravectorSzegoColumn_eq_decodeN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)}
    (hx : x ∈ domainInner D) :
    paravectorSzegoColumnN D x = decodeBoundaryMapN D (szegoKernelL2 D hn x) := by
  unfold paravectorSzegoColumnN
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact decodeBoundaryMap_mem_hardyN D (szegoKernelL2_mem hn x)
  · intro g hg
    have hK := paravectorBoundaryMap_mem_hardyN D hg
    have hC := paravectorCauchyColumn_embedN D hx
    have hS : paravectorBoundaryMapN D (decodeBoundaryMapN D (szegoKernelL2 D hn x)) =
        szegoKernelL2 D hn x :=
      embedBoundary_decode_of_fixedN D
        (involuteL2_szegoKernelL2 hn (notMem_domainBoundary_of_mem_domainInner D hx))
    rw [← paravectorBoundaryMap_innerN D,map_sub,hC,hS,inner_sub_left]
    have hpair := congrArg (cliffordScalarCoord (n+1))
      (cliffordInnerL2_szegoKernelL2 (D := D) hn x hK)
    rw [cliffordScalarCoord_cliffordInnerL2,cliffordScalarCoord_cliffordInnerL2] at hpair
    rw [hpair,sub_self]

theorem paravectorSzegoColumn_embedN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)}
    (hx : x ∈ domainInner D) :
    paravectorBoundaryMapN D (paravectorSzegoColumnN D x) =
      szegoKernelL2 D hn x := by
  rw [paravectorSzegoColumn_eq_decodeN hn D hx]
  exact embedBoundary_decode_of_fixedN D
    (involuteL2_szegoKernelL2 hn (notMem_domainBoundary_of_mem_domainInner D hx))

/-- Reproduction in the full paravector algebra, for every Hardy class. -/
theorem paravectorSzegoColumn_reproducesN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)}
    (hx : x ∈ domainInner D) {g : ParavectorBoundaryL2N D} (hg : g ∈ paravectorHardyN D) :
    paravectorBoundaryPairingN D (paravectorSzegoColumnN D x) g =
      paravectorEvaluationN D x g := by
  apply (paravectorEmbedN_injective n)
  rw [paravectorEvaluationN,paravectorBoundaryPairing_embedN,paravectorBoundaryPairing_embedN,
    paravectorSzegoColumn_embedN hn D hx,paravectorCauchyColumn_embedN D hx]
  exact cliffordInnerL2_szegoKernelL2 hn x (paravectorBoundaryMap_mem_hardyN D hg)

/-- This is evaluation of the independently defined smooth monogenic
functions, not merely an abstract equality of two boundary pairings. -/
theorem paravectorSzegoColumn_reproduces_traceN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1))
    {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D)
    {g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n} (hg : ParavectorMonogenicOnN (domainInner D) g) :
    paravectorBoundaryPairingN D (paravectorSzegoColumnN D x) (paravectorTraceN D g hg.1) = g x := by
  apply (paravectorEmbedN_injective n)
  rw [paravectorBoundaryPairing_embedN,paravectorSzegoColumn_embedN hn D hx,
    paravectorTrace_embedN]
  exact cliffordInnerL2_szegoKernelL2_monogenicInner
    (D := D) (n := n) hn hx
    (g := fun y => (paravectorEmbedN n) (g y)) (paravectorMonogenicOn_embedN D hg)

theorem scalarCoord_paravectorBoundaryPairingN {n : ℕ} (D : SmoothDomain (n+1))
    (f g : ParavectorBoundaryL2N D) :
    cliffordScalarCoord n (paravectorBoundaryPairingN D f g) = inner ℝ f g := by
  rw [← scalarCoord_embedN,paravectorBoundaryPairing_embedN,
    cliffordScalarCoord_cliffordInnerL2,paravectorBoundaryMap_innerN]

/-- The reproducing column is unique in the independent Hardy space. -/
theorem paravectorSzegoColumn_uniqueN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1))
    {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D)
    {u : ParavectorBoundaryL2N D} (hu : u ∈ paravectorHardyN D)
    (hrepro : ∀ g ∈ paravectorHardyN D,
      paravectorBoundaryPairingN D u g = paravectorEvaluationN D x g) :
    u = paravectorSzegoColumnN D x := by
  let S := paravectorSzegoColumnN D x
  have hS : S ∈ paravectorHardyN D := paravectorSzegoColumn_memN D x
  have hd : u-S ∈ paravectorHardyN D := (paravectorHardyN D).sub_mem hu hS
  have hp : paravectorBoundaryPairingN D u (u-S) = paravectorBoundaryPairingN D S (u-S) :=
    (hrepro _ hd).trans (paravectorSzegoColumn_reproducesN hn D hx hd).symm
  have h := congrArg (cliffordScalarCoord n) hp
  rw [scalarCoord_paravectorBoundaryPairingN,scalarCoord_paravectorBoundaryPairingN,
    ← sub_eq_zero,← inner_sub_left] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- The full paravector kernel in the same ordered-column convention
as the manuscript. The independent Hardy projection was used above. -/
def paravectorSzegoKernelN {n : ℕ} (D : SmoothDomain (n+1)) (y x : EuclideanPoint (n+1)) : EuclideanCliffordAlgebra n :=
  paravectorBoundaryPairingN D (paravectorSzegoColumnN D y) (paravectorSzegoColumnN D x)

theorem paravectorSzegoKernel_embedN {n : ℕ} (hn : 2 ≤ n+1) (D : SmoothDomain (n+1))
    {y x : EuclideanPoint (n+1)} (hy : y ∈ domainInner D) (hx : x ∈ domainInner D) :
    (paravectorEmbedN n) (paravectorSzegoKernelN D y x) =
      hypersurfaceSzegoKernel D hn y x := by
  rw [paravectorSzegoKernelN,paravectorBoundaryPairing_embedN,
    paravectorSzegoColumn_embedN hn D hy,paravectorSzegoColumn_embedN hn D hx,
    hypersurfaceSzegoKernel_eq_cliffordInnerL2]

/-! ## Rank-three specializations -/

/-- Integrability of actual paravector smooth traces. The already proved
linear decoder of the embedded smooth vector trace gives the estimate. -/
theorem memLp_paravectorTrace (D : SmoothDomain 4)
    {f : EuclideanPoint 4 → Cl3} (hf : ParavectorSmooth f) :
    MemLp (fun x => cliffordEuclideanCoord 3 (f (euclideanSpaceEquiv 4 x)))
      2 D.surfaceMeasure := by
  exact memLp_paravectorTraceN (n := 3) D hf

/-- The actual trace in the paravector coefficient space. -/
def paravectorTrace (D : SmoothDomain 4) (f : EuclideanPoint 4 → Cl3)
    (hf : ParavectorSmooth f) : ParavectorBoundaryL2 D :=
  (memLp_paravectorTrace D hf).toLp _

theorem paravectorTrace_ae (D : SmoothDomain 4) (f : EuclideanPoint 4 → Cl3)
    (hf : ParavectorSmooth f) :
    paravectorTrace D f hf =ᵐ[D.surfaceMeasure]
      fun x => cliffordEuclideanCoord 3 (f (euclideanSpaceEquiv 4 x)) :=
  (memLp_paravectorTrace D hf).coeFn_toLp

/-- Both traces are represented by the same coefficient-valued function. -/
theorem paravectorTrace_eq_N (D : SmoothDomain 4) (f : EuclideanPoint 4 → Cl3)
    (hf : ParavectorSmooth f) :
    paravectorTrace D f hf = paravectorTraceN (n := 3) D f hf := by
  apply Lp.ext
  filter_upwards [paravectorTrace_ae D f hf,paravectorTrace_aeN (n := 3) D f hf]
    with x h₁ h₂
  rw [h₁,h₂]

theorem paravectorTrace_embed (D : SmoothDomain 4) (f : EuclideanPoint 4 → Cl3)
    (hf : ParavectorSmooth f) :
    paravectorBoundaryMap D (paravectorTrace D f hf) =
      boundaryL2 D (fun x => paravectorEmbed (f (euclideanSpaceEquiv 4 x))) := by
  rw [paravectorBoundaryMap_eq_N, paravectorTrace_eq_N, paravectorEmbed_eq_N]
  exact paravectorTrace_embedN (n := 3) D f hf

theorem decodeBoundary_trace (D : SmoothDomain 4) (f : EuclideanPoint 4 → Cl4)
    (hf : CliffordSmooth f) :
    decodeBoundaryMap D (boundaryL2 D (fun x => f (euclideanSpaceEquiv 4 x))) =
      paravectorTrace D (fun y => paravectorDecode (f y)) (paravectorSmooth_decode hf) := by
  apply Lp.ext
  filter_upwards [decodeBoundaryMap_ae D (boundaryL2 D (fun x => f (euclideanSpaceEquiv 4 x))),
    boundaryL2_ae_eq (memLp_boundary_of_cliffordSmooth (D := D) hf),
    paravectorTrace_ae D (fun y => paravectorDecode (f y)) (paravectorSmooth_decode hf)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,decodeE2Map_apply]

/-- The generating set is specified using the independent paravector
differential equation, not using membership in the vector Hardy space. -/
def paravectorTraceGenerators (D : SmoothDomain 4) : Set (ParavectorBoundaryL2 D) :=
  {g | ∃ f : EuclideanPoint 4 → Cl3,
    ∃ hf : ParavectorMonogenicOn (domainInner D) f, paravectorTrace D f hf.1 = g}

/-- The paravector Hardy space of a domain in `ℝ⁴`: the closed span of the boundary traces of
`Cl3`-valued paravector monogenic functions. -/
def paravectorHardy (D : SmoothDomain 4) : Submodule ℝ (ParavectorBoundaryL2 D) :=
  (Submodule.span ℝ (paravectorTraceGenerators D)).topologicalClosure

/-- The two differential equations agree without changing either
independent definition of the Hardy space. -/
theorem paravectorMonogenicOn_iff_N (U : Set (EuclideanPoint 4))
    (f : EuclideanPoint 4 → Cl3) :
    ParavectorMonogenicOn U f ↔ ParavectorMonogenicOnN (n := 3) U f := by
  change (ParavectorSmooth f ∧ ∀ x ∈ U, paravectorDirac f x = 0) ↔
    (ParavectorSmooth f ∧ ∀ x ∈ U, paravectorDiracN f x = 0)
  simp only [paravectorDirac_eq_N]

theorem paravectorTraceGenerators_eq_N (D : SmoothDomain 4) :
    paravectorTraceGenerators D = paravectorTraceGeneratorsN (n := 3) D := by
  ext g
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,(paravectorMonogenicOn_iff_N _ _).mp hf,
      (paravectorTrace_eq_N D f hf.1).symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,(paravectorMonogenicOn_iff_N _ _).mpr hf,
      paravectorTrace_eq_N D f hf.1⟩

theorem paravectorHardy_eq_N (D : SmoothDomain 4) :
    paravectorHardy D = paravectorHardyN (n := 3) D := by
  unfold paravectorHardy paravectorHardyN
  rw [paravectorTraceGenerators_eq_N]

theorem paravectorHardy_isClosed (D : SmoothDomain 4) :
    IsClosed (paravectorHardy D : Set (ParavectorBoundaryL2 D)) :=
  (Submodule.span ℝ (paravectorTraceGenerators D)).isClosed_topologicalClosure

instance paravectorHardy_hasOrthogonalProjection (D : SmoothDomain 4) :
    (paravectorHardy D).HasOrthogonalProjection := by
  let : CompleteSpace (paravectorHardy D) :=
    (paravectorHardy_isClosed D).completeSpace_coe
  infer_instance

theorem paravectorTrace_mem_hardy (D : SmoothDomain 4) {f : EuclideanPoint 4 → Cl3}
    (hf : ParavectorMonogenicOn (domainInner D) f) :
    paravectorTrace D f hf.1 ∈ paravectorHardy D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f,hf,rfl⟩)

/-- Forward transport on the entire closed Hardy space. -/
theorem paravectorBoundaryMap_mem_hardy (D : SmoothDomain 4)
    {f : ParavectorBoundaryL2 D} (hf : f ∈ paravectorHardy D) :
    paravectorBoundaryMap D f ∈ hardyPlusBoundary D := by
  rw [paravectorBoundaryMap_eq_N]
  exact paravectorBoundaryMap_mem_hardyN (n := 3) D
    (by simpa only [paravectorHardy_eq_N] using hf)

/-- Reverse transport on the entire vector Hardy closure; the odd part
is removed by the decoder. -/
theorem decodeBoundaryMap_mem_hardy (D : SmoothDomain 4)
    {f : HypersurfaceL2 D} (hf : f ∈ hardyPlusBoundary D) :
    decodeBoundaryMap D f ∈ paravectorHardy D := by
  rw [decodeBoundaryMap_eq_N, paravectorHardy_eq_N]
  exact decodeBoundaryMap_mem_hardyN (n := 3) D hf

/-- The image of the independent paravector Hardy space is precisely
the involution-fixed part of the actual vector Hardy space. -/
theorem paravectorHardy_image_iff (D : SmoothDomain 4) (f : HypersurfaceL2 D) :
    f ∈ (paravectorHardy D).map (paravectorBoundaryMap D).toLinearMap ↔
      f ∈ hardyPlusBoundary D ∧ involuteL2 D f = f := by
  rw [paravectorHardy_eq_N, paravectorBoundaryMap_eq_N]
  exact paravectorHardy_image_iffN (n := 3) D f

/-- The Cauchy evaluation representative in the full paravector
coefficient space. The actual vector representative is even; decoding
it does not introduce any scale factor. -/
def paravectorCauchyColumn (D : SmoothDomain 4) (x : EuclideanPoint 4) :
    ParavectorBoundaryL2 D :=
  decodeBoundaryMap D (cauchyKernelL2 D x)

theorem paravectorCauchyColumn_embed (D : SmoothDomain 4) {x : EuclideanPoint 4}
    (hx : x ∈ domainInner D) :
    paravectorBoundaryMap D (paravectorCauchyColumn D x) = cauchyKernelL2 D x :=
  embedBoundary_decode_of_fixed D
    (involuteL2_cauchyKernelL2 (notMem_domainBoundary_of_mem_domainInner D hx))

/-- Evaluation of a boundary class through its paravector Cauchy
extension, using the independently defined full Clifford pairing. -/
def paravectorEvaluation (D : SmoothDomain 4) (x : EuclideanPoint 4)
    (g : ParavectorBoundaryL2 D) : Cl3 :=
  paravectorBoundaryPairing D (paravectorCauchyColumn D x) g

/-- The actual orthogonal projection in the independent paravector
Hardy space. It is not defined as a decoded Szego column. -/
def paravectorSzegoColumn (D : SmoothDomain 4) (x : EuclideanPoint 4) :
    ParavectorBoundaryL2 D :=
  (paravectorHardy D).starProjection (paravectorCauchyColumn D x)

/-- Equality of the actual independent projections, not a new
definition of either reproducing column. -/
theorem paravectorSzegoColumn_eq_N (D : SmoothDomain 4) (x : EuclideanPoint 4) :
    paravectorSzegoColumn D x = paravectorSzegoColumnN (n := 3) D x := by
  have hc : paravectorCauchyColumn D x = paravectorCauchyColumnN (n := 3) D x := by
    unfold paravectorCauchyColumn paravectorCauchyColumnN
    rw [decodeBoundaryMap_eq_N]
  unfold paravectorSzegoColumn paravectorSzegoColumnN
  rw [hc]
  have hproj (S T : Submodule ℝ (ParavectorBoundaryL2 D))
      [S.HasOrthogonalProjection] [T.HasOrthogonalProjection] (h : S = T) :
      S.starProjection = T.starProjection := by
    subst T
    rfl
  rw [hproj _ _ (paravectorHardy_eq_N D)]

theorem paravectorSzegoColumn_mem (D : SmoothDomain 4) (x : EuclideanPoint 4) :
    paravectorSzegoColumn D x ∈ paravectorHardy D :=
  Submodule.starProjection_apply_mem _ _

/-- Uniqueness of the orthogonal projection identifies the independently
constructed paravector Szego column with the decoded vector column. -/
theorem paravectorSzegoColumn_eq_decode (D : SmoothDomain 4) {x : EuclideanPoint 4}
    (hx : x ∈ domainInner D) :
    paravectorSzegoColumn D x = decodeBoundaryMap D (szegoKernelL2 D (by decide) x) := by
  rw [paravectorSzegoColumn_eq_N, decodeBoundaryMap_eq_N]
  exact paravectorSzegoColumn_eq_decodeN (n := 3) (by decide) D hx

theorem paravectorSzegoColumn_embed (D : SmoothDomain 4) {x : EuclideanPoint 4}
    (hx : x ∈ domainInner D) :
    paravectorBoundaryMap D (paravectorSzegoColumn D x) =
      szegoKernelL2 D (by decide) x := by
  rw [paravectorBoundaryMap_eq_N, paravectorSzegoColumn_eq_N]
  exact paravectorSzegoColumn_embedN (n := 3) (by decide) D hx

/-- Reproduction in the full paravector algebra, for every Hardy class. -/
theorem paravectorSzegoColumn_reproduces (D : SmoothDomain 4) {x : EuclideanPoint 4}
    (hx : x ∈ domainInner D) {g : ParavectorBoundaryL2 D} (hg : g ∈ paravectorHardy D) :
    paravectorBoundaryPairing D (paravectorSzegoColumn D x) g =
      paravectorEvaluation D x g := by
  rw [paravectorSzegoColumn_eq_N]
  unfold paravectorEvaluation
  rw [show paravectorCauchyColumn D x = paravectorCauchyColumnN (n := 3) D x from
    by unfold paravectorCauchyColumn paravectorCauchyColumnN; rw [decodeBoundaryMap_eq_N]]
  exact paravectorSzegoColumn_reproducesN (n := 3) (by decide) D hx
    (by simpa only [paravectorHardy_eq_N] using hg)

/-- This is evaluation of the independently defined smooth monogenic
functions, not merely an abstract equality of two boundary pairings. -/
theorem paravectorSzegoColumn_reproduces_trace (D : SmoothDomain 4)
    {x : EuclideanPoint 4} (hx : x ∈ domainInner D)
    {g : EuclideanPoint 4 → Cl3} (hg : ParavectorMonogenicOn (domainInner D) g) :
    paravectorBoundaryPairing D (paravectorSzegoColumn D x) (paravectorTrace D g hg.1) = g x := by
  rw [paravectorSzegoColumn_eq_N, paravectorTrace_eq_N]
  exact paravectorSzegoColumn_reproduces_traceN (n := 3) (by decide) D hx
    ((paravectorMonogenicOn_iff_N _ _).mp hg)

theorem scalarCoord_paravectorBoundaryPairing (D : SmoothDomain 4)
    (f g : ParavectorBoundaryL2 D) :
    cliffordScalarCoord 3 (paravectorBoundaryPairing D f g) = inner ℝ f g := by
  exact scalarCoord_paravectorBoundaryPairingN (n := 3) D f g

/-- The reproducing column is unique in the independent Hardy space. -/
theorem paravectorSzegoColumn_unique (D : SmoothDomain 4)
    {x : EuclideanPoint 4} (hx : x ∈ domainInner D)
    {u : ParavectorBoundaryL2 D} (hu : u ∈ paravectorHardy D)
    (hrepro : ∀ g ∈ paravectorHardy D,
      paravectorBoundaryPairing D u g = paravectorEvaluation D x g) :
    u = paravectorSzegoColumn D x := by
  rw [paravectorSzegoColumn_eq_N]
  apply paravectorSzegoColumn_uniqueN (n := 3) (by decide) D hx
  · simpa only [paravectorHardy_eq_N] using hu
  · intro g hg
    have h := hrepro g (by simpa only [paravectorHardy_eq_N] using hg)
    unfold paravectorEvaluation at h
    rw [show paravectorCauchyColumn D x = paravectorCauchyColumnN (n := 3) D x from
      by unfold paravectorCauchyColumn paravectorCauchyColumnN; rw [decodeBoundaryMap_eq_N]] at h
    exact h

/-- The full paravector kernel in the same ordered-column convention
as the manuscript. The independent Hardy projection was used above. -/
def paravectorSzegoKernel (D : SmoothDomain 4) (y x : EuclideanPoint 4) : Cl3 :=
  paravectorBoundaryPairing D (paravectorSzegoColumn D y) (paravectorSzegoColumn D x)

/-- The two independently defined rank-three kernels are identical:
their reproducing columns have already been identified. -/
theorem paravectorSzegoKernel_eq_N (D : SmoothDomain 4) (y x : EuclideanPoint 4) :
    paravectorSzegoKernel D y x = paravectorSzegoKernelN (n := 3) D y x := by
  unfold paravectorSzegoKernel paravectorSzegoKernelN
  rw [paravectorSzegoColumn_eq_N, paravectorSzegoColumn_eq_N]
  rfl

theorem paravectorSzegoKernel_embed (D : SmoothDomain 4)
    {y x : EuclideanPoint 4} (hy : y ∈ domainInner D) (hx : x ∈ domainInner D) :
    paravectorEmbed (paravectorSzegoKernel D y x) =
      hypersurfaceSzegoKernel D (by decide) y x := by
  rw [paravectorSzegoKernel_eq_N, paravectorEmbed_eq_N]
  exact paravectorSzegoKernel_embedN (n := 3) (by decide) D hy hx

/-- The manuscript's full-algebra paravector corollary for the verified
discrete normalized plateau family, with the quantitative inequality
and no change in either coefficient. -/
theorem eventual_paravector_counterexample :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      let t := equalAmplitude s
      let D := paperDomain 3 (by decide) k t
      StrictConvex ℝ (closure D.inner) ∧
      t ∈ ExistingCauchyRegularity.admissibleParameters 4 (by decide) k ∧
      (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧
        b = paperGradeFour 3 (by decide) k t ∧
        1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
        paravectorSzegoKernel D 0 0 = a • (1 : Cl3) + b • paravectorVolume ∧
        ∀ r : ℝ, paravectorSzegoKernel D 0 0 ≠ algebraMap ℝ Cl3 r := by
  filter_upwards [eventual_strictlyConvex_paper_counterexample 3 (by decide)] with k hk
  filter_upwards [hk] with s hs
  obtain ⟨hconv,hadm,h0,a,b,hpos,hlt,hb,harea,hform⟩ := hs
  let D := paperDomain 3 (by decide) k (equalAmplitude s)
  have hpara : paravectorSzegoKernel D 0 0 = a • (1 : Cl3) + b • paravectorVolume := by
    apply paravectorEmbed_injective
    rw [paravectorSzegoKernel_embed D h0 h0,paravectorEmbed_twoComponent]
    exact hform
  dsimp only
  refine ⟨hconv,hadm,h0,a,b,hpos,hlt,hb,harea,hpara,?_⟩
  change ∀ r : ℝ, paravectorSzegoKernel D 0 0 ≠ algebraMap ℝ Cl3 r
  rw [hpara]
  exact paravector_twoComponent_nonscalar a b hpos.ne'

end CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorHardy
