/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Paravector.Transport

@[expose] public section

/-!
# Inverse transport from the even Clifford coefficients

Use the actual even/odd grading, not a quaternionic quotient.
Averaging the identity and the main involution extracts the even part.
The inverse algebra isomorphism on that part defines a real linear
decoder on all four-dimensional Clifford coefficients.

The decoder intertwines the coefficient coordinate spaces and the
actual boundary L² spaces. A boundary class fixed by the main involution
is the image of its decoder, and decoding the embedded paravector
class is the identity. Smooth monogenic functions can be decoded
after taking their even part, which is still smooth and monogenic.
-/

noncomputable section

set_option maxRecDepth 4096

open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorEven

open ExistingPaperParavectorAlgebra ExistingPaperParavectorTransport

theorem half_smul_add_self {E : Type*} [AddCommGroup E] [Module ℝ E] (a : E) :
    (1/2 : ℝ) • (a+a) = a := by
  rw [← two_smul ℝ a,smul_smul]
  norm_num

/-! ## General-dimensional even decoder and reverse transport -/

/-- The grade involution of the Clifford algebra of `ℝ^{n+1}`. -/
abbrev inv4N (n : ℕ) : EuclideanCliffordAlgebra (n+1) →ₐ[ℝ] EuclideanCliffordAlgebra (n+1) :=
  CliffordAlgebra.involute (Q := (Qn (n+1)))

/-- The algebraic projection onto the even summand. -/
def evenPartN (n : ℕ) : EuclideanCliffordAlgebra (n+1) →ₗ[ℝ] EuclideanCliffordAlgebra (n+1) :=
  (1/2 : ℝ) • (LinearMap.id + (inv4N n).toLinearMap)

theorem evenPart_applyN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (evenPartN n) a = (1/2 : ℝ) • (a + (inv4N n) a) := rfl

theorem evenPart_mem_evenN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (evenPartN n) a ∈ CliffordAlgebra.even (Qn (n+1)) := by
  have htop := (CliffordAlgebra.evenOdd_isCompl (Qn (n+1))).sup_eq_top
  have ha : a ∈ CliffordAlgebra.evenOdd (Qn (n+1)) 0 ⊔ CliffordAlgebra.evenOdd (Qn (n+1)) 1 := by
    rw [htop]
    trivial
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp ha
  have he : (evenPartN n) a = u := by
    rw [← huv,evenPart_applyN,map_add,
      CliffordAlgebra.involute_eq_of_mem_even hu,
      CliffordAlgebra.involute_eq_of_mem_odd hv]
    rw [show u+v+(u + -v) = u+u by abel,half_smul_add_self]
  rw [he]
  exact hu

theorem evenPart_eq_selfN {n : ℕ} {a : EuclideanCliffordAlgebra (n+1)} (ha : (inv4N n) a = a) :
    (evenPartN n) a = a := by
  rw [evenPart_applyN,ha,half_smul_add_self]

theorem involute_fixed_iff_mem_evenN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (inv4N n) a = a ↔ a ∈ CliffordAlgebra.even (Qn (n+1)) := by
  constructor
  · intro ha
    simpa only [evenPart_eq_selfN ha] using evenPart_mem_evenN n a
  · exact CliffordAlgebra.involute_eq_of_mem_even

/-- The inverse full-algebra coefficient correspondence, extended by
zero on the odd summand through the genuine even-part projection. -/
def paravectorDecodeN (n : ℕ) : EuclideanCliffordAlgebra (n+1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (paravectorEvenEquivN n).symm.toLinearMap.comp
    ((evenPartN n).codRestrict (CliffordAlgebra.even (Qn (n+1))).toSubmodule (evenPart_mem_evenN n))

theorem paravectorEmbed_decodeN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (paravectorEmbedN n) ((paravectorDecodeN n) a) = (evenPartN n) a := by
  rw [← paravectorEvenEquivN_apply]
  change ((paravectorEvenEquivN n)
    ((paravectorEvenEquivN n).symm ⟨(evenPartN n) a,evenPart_mem_evenN n a⟩) : EuclideanCliffordAlgebra (n+1)) = _
  rw [AlgEquiv.apply_symm_apply]

theorem paravectorDecode_embedN (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    (paravectorDecodeN n) ((paravectorEmbedN n) a) = a := by
  apply (paravectorEmbedN_injective n)
  rw [paravectorEmbed_decodeN,evenPart_eq_selfN
    ((involute_fixed_iff_mem_evenN n _).2 ((paravectorEmbedN_mem_even n) a))]

theorem paravectorEmbed_decode_of_fixedN {n : ℕ} {a : EuclideanCliffordAlgebra (n+1)} (ha : (inv4N n) a = a) :
    (paravectorEmbedN n) ((paravectorDecodeN n) a) = a := by
  rw [paravectorEmbed_decodeN,evenPart_eq_selfN ha]

/-- The paravector decoder from the Clifford algebra of `ℝ^{n+1}` to that of `ℝ^n` (even part, then
the coefficient correspondence), in Euclidean coefficient coordinates. -/
def decodeE2MapN (n : ℕ) : EN (n+1) →L[ℝ] EN n :=
  LinearMap.toContinuousLinearMap
    ((cliffordEuclideanCoord n).toLinearMap ∘ₗ (paravectorDecodeN n) ∘ₗ
      (cliffordEuclideanCoord (n+1)).symm.toLinearMap)

theorem decodeE2Map_applyN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (decodeE2MapN n) (cliffordEuclideanCoord (n+1) a) =
      cliffordEuclideanCoord n ((paravectorDecodeN n) a) := by
  simp [decodeE2MapN]

/-- The paravector decoder from the Clifford algebra of `ℝ^{n+1}` to that of `ℝ^n`, in the Clifford
coordinate spaces. -/
def decodeCoordMapN (n : ℕ) : EuclideanCliffordCoordinates (n+1) →L[ℝ]
    EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ (paravectorDecodeN n) ∘ₗ
      (euclideanCliffordCoordinateEquiv (n+1)).symm.toLinearMap)

theorem decodeCoordMap_applyN (n : ℕ) (a : EuclideanCliffordAlgebra (n+1)) :
    (decodeCoordMapN n) (euclideanCliffordCoordinateEquiv (n+1) a) =
      euclideanCliffordCoordinateEquiv n ((paravectorDecodeN n) a) := by
  simp [decodeCoordMapN]

theorem paravectorSmooth_decodeN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)}
    (hf : CliffordSmooth f) :
    ParavectorSmoothN (fun x => (paravectorDecodeN n) (f x)) := by
  have he : paravectorCoordsN (fun x => (paravectorDecodeN n) (f x)) =
      fun x => (decodeCoordMapN n) (cliffordCoordinates f x) := by
    funext x
    exact (decodeCoordMap_applyN n (f x)).symm
  unfold ParavectorSmoothN
  rw [he]
  exact (decodeCoordMapN n).contDiff.comp hf

/-- The main involution changes the sign of the Dirac operator. -/
theorem smoothDirac_involute_applyN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)}
    (hf : CliffordSmooth f) (x : EuclideanPoint (n+1)) :
    smoothDirac (fun y => (inv4N n) (f y)) x = -(inv4N n) (smoothDirac f x) := by
  have hp (i : Fin (n+1)) :
      smoothPartial i (fun y => (inv4N n) (f y)) x = (inv4N n) (smoothPartial i f x) :=
    congrFun (smoothPartial_comp_linearMap i hf (inv4N n).toLinearMap) x
  simp only [smoothDirac,hp,smul_eq_mul,map_sum,map_mul,
    CliffordAlgebra.involute_ι,neg_mul,Finset.sum_neg_distrib,neg_neg]

theorem involute_mem_monogenicInnerN {n : ℕ} (D : SmoothDomain (n+1))
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)} (hf : f ∈ monogenicInner D) :
    (fun y => (inv4N n) (f y)) ∈ monogenicInner D := by
  refine ⟨hf.1.comp_linearMap (inv4N n).toLinearMap,?_⟩
  intro x hx
  change smoothDirac (fun y => (inv4N n) (f y)) x = 0
  rw [smoothDirac_involute_applyN hf.1]
  have h : smoothDirac f x = 0 := hf.2 hx
  rw [h,map_zero,neg_zero]

theorem evenPart_mem_monogenicInnerN {n : ℕ} (D : SmoothDomain (n+1))
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)} (hf : f ∈ monogenicInner D) :
    (fun y => (evenPartN n) (f y)) ∈ monogenicInner D := by
  have h := (monogenicInner D).smul_mem (1/2 : ℝ)
    ((monogenicInner D).add_mem hf (involute_mem_monogenicInnerN D hf))
  exact h

/-- Reverse smooth-trace transport after evenization. -/
theorem paravectorMonogenicOn_decodeN {n : ℕ} (D : SmoothDomain (n+1))
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)} (hf : f ∈ monogenicInner D) :
    ParavectorMonogenicOnN (domainInner D) (fun x => (paravectorDecodeN n) (f x)) := by
  have hs := paravectorSmooth_decodeN hf.1
  refine ⟨hs,?_⟩
  intro x hx
  apply (paravectorDirac_zero_iffN hs x).2
  have he : (fun y => (paravectorEmbedN n) ((paravectorDecodeN n) (f y))) =
      fun y => (evenPartN n) (f y) :=
    funext fun y => paravectorEmbed_decodeN n (f y)
  rw [he]
  exact (evenPart_mem_monogenicInnerN D hf).2 hx

/-- The paravector decoder applied pointwise to boundary `L²` functions of a smooth domain in
`ℝ^{n+1}`. -/
def decodeBoundaryMapN {n : ℕ} (D : SmoothDomain (n+1)) :
    HypersurfaceL2 D →L[ℝ] ParavectorBoundaryL2N D :=
  (decodeE2MapN n).compLpL 2 D.surfaceMeasure

theorem decodeBoundaryMap_aeN {n : ℕ} (D : SmoothDomain (n+1)) (f : HypersurfaceL2 D) :
    decodeBoundaryMapN D f =ᵐ[D.surfaceMeasure] fun x => (decodeE2MapN n) (f x) :=
  (decodeE2MapN n).coeFn_compLpL f

theorem decodeBoundary_embedN {n : ℕ} (D : SmoothDomain (n+1)) (f : ParavectorBoundaryL2N D) :
    decodeBoundaryMapN D (paravectorBoundaryMapN D f) = f := by
  apply Lp.ext
  filter_upwards [decodeBoundaryMap_aeN D (paravectorBoundaryMapN D f),
    paravectorBoundaryMap_aeN D f] with x h₁ h₂
  rw [h₁,h₂]
  obtain ⟨a,ha⟩ := (cliffordEuclideanCoord n).surjective (f x)
  rw [← ha,paravectorE2MapN_apply,decodeE2Map_applyN,paravectorDecode_embedN]

/-- The composite on the actual boundary space is precisely evenization. -/
theorem embedBoundary_decodeN {n : ℕ} (D : SmoothDomain (n+1)) (f : HypersurfaceL2 D) :
    paravectorBoundaryMapN D (decodeBoundaryMapN D f) =
      (1/2 : ℝ) • (f + involuteL2 D f) := by
  apply Lp.ext
  filter_upwards [paravectorBoundaryMap_aeN D (decodeBoundaryMapN D f),
    decodeBoundaryMap_aeN D f,Lp.coeFn_smul (1/2 : ℝ) (f + involuteL2 D f),
    Lp.coeFn_add f (involuteL2 D f),involuteL2_ae_eq D f] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.smul_apply,h₄,Pi.add_apply,h₅]
  obtain ⟨a,ha⟩ := (cliffordEuclideanCoord (n+1)).surjective (f x)
  rw [← ha,decodeE2Map_applyN,paravectorE2MapN_apply,paravectorEmbed_decodeN,
    evenPart_applyN,map_smul,map_add,involuteE2_apply]

theorem embedBoundary_fixedN {n : ℕ} (D : SmoothDomain (n+1)) (f : ParavectorBoundaryL2N D) :
    involuteL2 D (paravectorBoundaryMapN D f) = paravectorBoundaryMapN D f := by
  apply Lp.ext
  filter_upwards [involuteL2_ae_eq D (paravectorBoundaryMapN D f),
    paravectorBoundaryMap_aeN D f] with x h₁ h₂
  rw [h₁,h₂]
  obtain ⟨a,ha⟩ := (cliffordEuclideanCoord n).surjective (f x)
  rw [← ha,paravectorE2MapN_apply,involuteE2_apply]
  exact congrArg (cliffordEuclideanCoord (n+1))
    ((involute_fixed_iff_mem_evenN n _).2 ((paravectorEmbedN_mem_even n) a))

theorem embedBoundary_decode_of_fixedN {n : ℕ} (D : SmoothDomain (n+1)) {f : HypersurfaceL2 D}
    (hf : involuteL2 D f = f) :
    paravectorBoundaryMapN D (decodeBoundaryMapN D f) = f := by
  rw [embedBoundary_decodeN,hf,half_smul_add_self]

/-- Surjectivity onto precisely the even boundary classes, not merely
an inclusion in the larger Hilbert space. -/
theorem mem_range_paravectorBoundaryMap_iffN {n : ℕ} (D : SmoothDomain (n+1)) (f : HypersurfaceL2 D) :
    f ∈ LinearMap.range (paravectorBoundaryMapN D).toLinearMap ↔ involuteL2 D f = f := by
  constructor
  · rintro ⟨g,rfl⟩
    exact embedBoundary_fixedN D g
  · intro hf
    exact ⟨decodeBoundaryMapN D f,embedBoundary_decode_of_fixedN D hf⟩

/-! ## Rank-three specializations -/

/-- The grade involution of the Clifford algebra of `ℝ⁴`. -/
abbrev inv4 : Cl4 →ₐ[ℝ] Cl4 :=
  CliffordAlgebra.involute (Q := Q4)

/-- The algebraic projection onto the even summand. -/
def evenPart : Cl4 →ₗ[ℝ] Cl4 :=
  (1/2 : ℝ) • (LinearMap.id + inv4.toLinearMap)

theorem evenPart_apply (a : Cl4) :
    evenPart a = (1/2 : ℝ) • (a + inv4 a) := rfl

theorem evenPart_mem_even (a : Cl4) :
    evenPart a ∈ CliffordAlgebra.even Q4 := by
  exact evenPart_mem_evenN 3 a

theorem evenPart_eq_self {a : Cl4} (ha : inv4 a = a) :
    evenPart a = a := by
  exact evenPart_eq_selfN (n := 3) ha

theorem involute_fixed_iff_mem_even (a : Cl4) :
    inv4 a = a ↔ a ∈ CliffordAlgebra.even Q4 := by
  exact involute_fixed_iff_mem_evenN 3 a

/-- The inverse full-algebra coefficient correspondence, extended by
zero on the odd summand through the genuine even-part projection. -/
def paravectorDecode : Cl4 →ₗ[ℝ] Cl3 :=
  paravectorEvenEquiv.symm.toLinearMap.comp
    (evenPart.codRestrict (CliffordAlgebra.even Q4).toSubmodule evenPart_mem_even)

theorem paravectorEmbed_decode (a : Cl4) :
    paravectorEmbed (paravectorDecode a) = evenPart a := by
  rw [← paravectorEvenEquiv_apply]
  change (paravectorEvenEquiv
    (paravectorEvenEquiv.symm ⟨evenPart a,evenPart_mem_even a⟩) : Cl4) = _
  rw [AlgEquiv.apply_symm_apply]

/-- The two decoders agree because both invert the same injective
embedding on the same even part. -/
theorem paravectorDecode_eq_N : paravectorDecode = paravectorDecodeN 3 := by
  apply LinearMap.ext
  intro a
  apply paravectorEmbed_injective
  rw [paravectorEmbed_decode]
  rw [paravectorEmbed_eq_N, paravectorEmbed_decodeN] ; rfl

theorem paravectorDecode_embed (a : Cl3) :
    paravectorDecode (paravectorEmbed a) = a := by
  rw [paravectorDecode_eq_N, paravectorEmbed_eq_N]
  exact paravectorDecode_embedN 3 a

theorem paravectorEmbed_decode_of_fixed {a : Cl4} (ha : inv4 a = a) :
    paravectorEmbed (paravectorDecode a) = a := by
  rw [paravectorDecode_eq_N, paravectorEmbed_eq_N]
  exact paravectorEmbed_decode_of_fixedN (n := 3) ha

/-- The paravector decoder from the Clifford algebra of `ℝ⁴` to that of `ℝ³`, in Euclidean
coefficient coordinates. -/
def decodeE2Map : E4 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ((cliffordEuclideanCoord 3).toLinearMap ∘ₗ paravectorDecode ∘ₗ
      (cliffordEuclideanCoord 4).symm.toLinearMap)

theorem decodeE2Map_eq_N : decodeE2Map = decodeE2MapN 3 := by
  unfold decodeE2Map decodeE2MapN
  rw [paravectorDecode_eq_N]

theorem decodeE2Map_apply (a : Cl4) :
    decodeE2Map (cliffordEuclideanCoord 4 a) =
      cliffordEuclideanCoord 3 (paravectorDecode a) := by
  rw [decodeE2Map_eq_N, paravectorDecode_eq_N]
  exact decodeE2Map_applyN 3 a

/-- The paravector decoder from the Clifford algebra of `ℝ⁴` to that of `ℝ³`, in the Clifford
coordinate spaces. -/
def decodeCoordMap : EuclideanCliffordCoordinates 4 →L[ℝ]
    EuclideanCliffordCoordinates 3 :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv 3).toLinearMap ∘ₗ paravectorDecode ∘ₗ
      (euclideanCliffordCoordinateEquiv 4).symm.toLinearMap)

theorem decodeCoordMap_eq_N : decodeCoordMap = decodeCoordMapN 3 := by
  unfold decodeCoordMap decodeCoordMapN
  rw [paravectorDecode_eq_N]

theorem decodeCoordMap_apply (a : Cl4) :
    decodeCoordMap (euclideanCliffordCoordinateEquiv 4 a) =
      euclideanCliffordCoordinateEquiv 3 (paravectorDecode a) := by
  rw [decodeCoordMap_eq_N, paravectorDecode_eq_N]
  exact decodeCoordMap_applyN 3 a

theorem paravectorSmooth_decode {f : EuclideanPoint 4 → Cl4}
    (hf : CliffordSmooth f) :
    ParavectorSmooth (fun x => paravectorDecode (f x)) := by
  rw [paravectorDecode_eq_N]
  exact paravectorSmooth_decodeN (n := 3) hf

/-- The main involution changes the sign of the Dirac operator. -/
theorem smoothDirac_involute_apply {f : EuclideanPoint 4 → Cl4}
    (hf : CliffordSmooth f) (x : EuclideanPoint 4) :
    smoothDirac (fun y => inv4 (f y)) x = -inv4 (smoothDirac f x) := by
  exact smoothDirac_involute_applyN (n := 3) hf x

theorem involute_mem_monogenicInner (D : SmoothDomain 4)
    {f : EuclideanPoint 4 → Cl4} (hf : f ∈ monogenicInner D) :
    (fun y => inv4 (f y)) ∈ monogenicInner D := by
  exact involute_mem_monogenicInnerN (n := 3) D hf

theorem evenPart_mem_monogenicInner (D : SmoothDomain 4)
    {f : EuclideanPoint 4 → Cl4} (hf : f ∈ monogenicInner D) :
    (fun y => evenPart (f y)) ∈ monogenicInner D := by
  exact evenPart_mem_monogenicInnerN (n := 3) D hf

/-- Reverse smooth-trace transport after evenization. -/
theorem paravectorMonogenicOn_decode (D : SmoothDomain 4)
    {f : EuclideanPoint 4 → Cl4} (hf : f ∈ monogenicInner D) :
    ParavectorMonogenicOn (domainInner D) (fun x => paravectorDecode (f x)) := by
  rw [paravectorDecode_eq_N]
  have h := paravectorMonogenicOn_decodeN (n := 3) D hf
  exact ⟨h.1, fun x hx => by rw [paravectorDirac_eq_N]; exact h.2 x hx⟩

/-- The paravector decoder applied pointwise to boundary `L²` functions of a smooth domain in `ℝ⁴`.
-/
def decodeBoundaryMap (D : SmoothDomain 4) :
    HypersurfaceL2 D →L[ℝ] ParavectorBoundaryL2 D :=
  decodeE2Map.compLpL 2 D.surfaceMeasure

theorem decodeBoundaryMap_eq_N (D : SmoothDomain 4) :
    decodeBoundaryMap D = decodeBoundaryMapN D := by
  unfold decodeBoundaryMap decodeBoundaryMapN
  rw [decodeE2Map_eq_N]

theorem decodeBoundaryMap_ae (D : SmoothDomain 4) (f : HypersurfaceL2 D) :
    decodeBoundaryMap D f =ᵐ[D.surfaceMeasure] fun x => decodeE2Map (f x) :=
  decodeE2Map.coeFn_compLpL f

theorem decodeBoundary_embed (D : SmoothDomain 4) (f : ParavectorBoundaryL2 D) :
    decodeBoundaryMap D (paravectorBoundaryMap D f) = f := by
  rw [decodeBoundaryMap_eq_N, paravectorBoundaryMap_eq_N]
  exact decodeBoundary_embedN (n := 3) D f

/-- The composite on the actual boundary space is precisely evenization. -/
theorem embedBoundary_decode (D : SmoothDomain 4) (f : HypersurfaceL2 D) :
    paravectorBoundaryMap D (decodeBoundaryMap D f) =
      (1/2 : ℝ) • (f + involuteL2 D f) := by
  rw [paravectorBoundaryMap_eq_N, decodeBoundaryMap_eq_N]
  exact embedBoundary_decodeN (n := 3) D f

theorem embedBoundary_fixed (D : SmoothDomain 4) (f : ParavectorBoundaryL2 D) :
    involuteL2 D (paravectorBoundaryMap D f) = paravectorBoundaryMap D f := by
  rw [paravectorBoundaryMap_eq_N]
  exact embedBoundary_fixedN (n := 3) D f

theorem embedBoundary_decode_of_fixed (D : SmoothDomain 4) {f : HypersurfaceL2 D}
    (hf : involuteL2 D f = f) :
    paravectorBoundaryMap D (decodeBoundaryMap D f) = f := by
  rw [paravectorBoundaryMap_eq_N, decodeBoundaryMap_eq_N]
  exact embedBoundary_decode_of_fixedN (n := 3) D hf

/-- Surjectivity onto precisely the even boundary classes, not merely
an inclusion in the larger Hilbert space. -/
theorem mem_range_paravectorBoundaryMap_iff (D : SmoothDomain 4) (f : HypersurfaceL2 D) :
    f ∈ LinearMap.range (paravectorBoundaryMap D).toLinearMap ↔ involuteL2 D f = f := by
  rw [paravectorBoundaryMap_eq_N]
  exact mem_range_paravectorBoundaryMap_iffN (n := 3) D f

/-- The actual vector Szego column has a genuine unique paravector L²
preimage. Its membership in the independently defined paravector Hardy
closure is addressed in the next transport step. -/
theorem szegoColumn_paravector_preimage (D : SmoothDomain 4)
    {x : EuclideanPoint 4} (hx : x ∈ domainInner D) :
    ∃! f : ParavectorBoundaryL2 D,
      paravectorBoundaryMap D f = szegoKernelL2 D (by decide) x := by
  let S := szegoKernelL2 D (by decide) x
  have hS : involuteL2 D S = S :=
    involuteL2_szegoKernelL2 (by decide) (notMem_domainBoundary_of_mem_domainInner D hx)
  refine ⟨decodeBoundaryMap D S,embedBoundary_decode_of_fixed D hS,?_⟩
  intro f hf
  change paravectorBoundaryMap D f = S at hf
  calc
    f = decodeBoundaryMap D (paravectorBoundaryMap D f) := (decodeBoundary_embed D f).symm
    _ = _ := congrArg (decodeBoundaryMap D) hf

end CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorEven
