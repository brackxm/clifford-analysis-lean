/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.ReflectionNormals
public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.DiagonalForm

@[expose] public section

/-!
# Actual Hardy-space and Szego-diagonal reflection covariance

For a unit vector w let W be its Clifford image, so W² = -1 and
conj W = -W. The reflection operator on boundary data is
R f(x) = W f(r_w x), using the genuine surface measure.
R is a real linear isometric equivalence, squares to minus the identity,
and preserves the full Clifford-valued boundary pairing. The smooth
monogenic reflection maps the generating trace submodule into itself;
continuity and R² = -1 then give invariance of the closed Hardy space
in both directions. Hence R commutes with its orthogonal projection.

For a domain symmetric under this reflection, its actual Cauchy column
at zero transforms by R C = C W. Orthogonal projection and commutation
with right constants give R S = S W for the actual Szego column.
Invariance of the Clifford-valued pairing yields
S(0,0) = conj W * S(0,0) * W, equivalently S(0,0) commutes with W.

All domain symmetry assumptions here concern the defining function,
not any assumed covariance law for the kernel.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperHardyReflection

open ExistingRadialFamily ExistingPaperSurfaceSymmetry ExistingPaperReflectionNormals

/-- Euclidean coordinate space of the Clifford algebra `ℝ_{0,m}`. -/
abbrev CoeffSpace (m : ℕ) := EuclideanSpace ℝ (Finset (Fin m))

section UnitLeft

variable {m : ℕ}

/-- The Clifford image `W` of a vector `w`. -/
def normalBlade (w : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  CliffordAlgebra.ι (euclideanQuadraticForm m) w

theorem normalBlade_sq (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    normalBlade w * normalBlade w = -1 :=
  ι_mul_ι_self_of_unit hw

theorem normalBlade_conj (w : EuclideanPoint m) :
    cliffordConj (normalBlade w) = -normalBlade w :=
  cliffordConj_ι w

theorem normalBlade_conj_mul (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    cliffordConj (normalBlade w) * normalBlade w = 1 := by
  rw [normalBlade_conj,neg_mul,normalBlade_sq w hw,neg_neg]

theorem normalBlade_mul_conj (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    normalBlade w * cliffordConj (normalBlade w) = 1 := by
  rw [normalBlade_conj,mul_neg,normalBlade_sq w hw,neg_neg]

/-- Left multiplication by the constant unit vector on coefficient space. -/
def leftNormalE2 (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    CoeffSpace m →ₗᵢ[ℝ] CoeffSpace m :=
  (cliffordMulE2 m (cliffordEuclideanCoord m (normalBlade w))).toLinearMap.isometryOfInner
    (fun v z => by
      obtain ⟨a,rfl⟩ := (cliffordEuclideanCoord m).surjective v
      obtain ⟨b,rfl⟩ := (cliffordEuclideanCoord m).surjective z
      change inner ℝ
        (cliffordMulE2 m (cliffordEuclideanCoord m (normalBlade w))
          (cliffordEuclideanCoord m a))
        (cliffordMulE2 m (cliffordEuclideanCoord m (normalBlade w))
          (cliffordEuclideanCoord m b)) = _
      rw [cliffordMulE2_apply,cliffordMulE2_apply,
        inner_cliffordEuclideanCoord,inner_cliffordEuclideanCoord,cliffordConj_mul]
      congr 1
      calc
        (cliffordConj a * cliffordConj (normalBlade w)) * (normalBlade w * b) =
            cliffordConj a * (cliffordConj (normalBlade w) * normalBlade w) * b := by
          noncomm_ring
        _ = cliffordConj a * b := by rw [normalBlade_conj_mul w hw,mul_one])

theorem leftNormalE2_apply (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1)
    (a : EuclideanCliffordAlgebra m) :
    leftNormalE2 w hw (cliffordEuclideanCoord m a) =
      cliffordEuclideanCoord m (normalBlade w * a) :=
  cliffordMulE2_apply _ _

theorem leftNormalE2_surjective (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    Function.Surjective (leftNormalE2 w hw) := by
  intro v
  obtain ⟨a,rfl⟩ := (cliffordEuclideanCoord m).surjective v
  refine ⟨cliffordEuclideanCoord m (cliffordConj (normalBlade w) * a),?_⟩
  rw [leftNormalE2_apply,← mul_assoc,normalBlade_mul_conj w hw,one_mul]

/-- Left multiplication by the unit vector `W` on coefficient space, as a linear isometric
equivalence. -/
def leftNormalEquiv (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    CoeffSpace m ≃ₗᵢ[ℝ] CoeffSpace m :=
  LinearIsometryEquiv.ofSurjective (leftNormalE2 w hw) (leftNormalE2_surjective w hw)

theorem leftNormalEquiv_apply (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1)
    (a : EuclideanCliffordAlgebra m) :
    leftNormalEquiv w hw (cliffordEuclideanCoord m a) =
      cliffordEuclideanCoord m (normalBlade w * a) :=
  leftNormalE2_apply w hw a

theorem leftNormalEquiv_sq (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1)
    (v : CoeffSpace m) :
    leftNormalEquiv w hw (leftNormalEquiv w hw v) = -v := by
  obtain ⟨a,rfl⟩ := (cliffordEuclideanCoord m).surjective v
  rw [leftNormalEquiv_apply,leftNormalEquiv_apply,← mul_assoc,
    normalBlade_sq w hw,neg_one_mul,map_neg]

end UnitLeft

section Reflection

variable {m : ℕ}

/-- The reflection `r_w` of `ℝ^m` in the hyperplane orthogonal to the unit vector `w`. -/
def ambientReflection (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    Ambient m ≃ₗᵢ[ℝ] Ambient m :=
  orthogonalIsometry (reflectionOrthogonal hw)

theorem ambientReflection_coordinates (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1)
    (x : Ambient m) :
    euclideanSpaceEquiv m (ambientReflection w hw x) =
      linearSubstMap (reflectionMatrix w) (euclideanSpaceEquiv m x) := by
  unfold ambientReflection
  rw [euclideanSpaceEquiv_orthogonalIsometry,orthogonalMatrix_reflectionOrthogonal]

theorem ambientReflection_involutive (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1) :
    Function.Involutive (ambientReflection w hw) := by
  intro x
  apply (euclideanSpaceEquiv m).injective
  rw [ambientReflection_coordinates,ambientReflection_coordinates]
  exact linearSubstMap_reflectionMatrix_involutive hw (euclideanSpaceEquiv m x)

variable (D : SmoothDomain m) (w : EuclideanPoint m) (hw : ∑ i, w i ^ 2 = 1)
variable (he : DomainSymmetry D (ambientReflection w hw))

/-- The reflection on the actual boundary Hilbert space, with the same
left Clifford multiplier as the reference smooth reflection. -/
def reflectionL2 : HypersurfaceL2 D ≃ₗᵢ[ℝ] HypersurfaceL2 D :=
  (boundaryPullbackEquiv D (ambientReflection w hw) he).trans
    (lpCompLinearIsometryEquiv (leftNormalEquiv w hw))

theorem reflectionL2_ae (f : HypersurfaceL2 D) :
    reflectionL2 D w hw he f =ᵐ[D.surfaceMeasure]
      fun x => leftNormalEquiv w hw (f (ambientReflection w hw x)) := by
  change lpCompLinearIsometryEquiv (leftNormalEquiv w hw)
    (boundaryPullbackEquiv D (ambientReflection w hw) he f) =ᵐ[D.surfaceMeasure] _
  filter_upwards [lpCompLinearIsometryEquiv_ae_eq (μ := D.surfaceMeasure)
    (leftNormalEquiv w hw) (boundaryPullbackEquiv D (ambientReflection w hw) he f),
    boundaryPullbackEquiv_ae D (ambientReflection w hw) he f] with x h₁ h₂
  exact h₁.trans (congrArg (leftNormalEquiv w hw) h₂)

theorem reflectionL2_sq (f : HypersurfaceL2 D) :
    reflectionL2 D w hw he (reflectionL2 D w hw he f) = -f := by
  have hmp := surfaceMeasurePreserving D (ambientReflection w hw) he
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp (reflectionL2_ae D w hw he f)
  apply Lp.ext
  filter_upwards [reflectionL2_ae D w hw he (reflectionL2 D w hw he f),hcomp,
    Lp.coeFn_neg f] with x h₁ h₂ h₃
  change reflectionL2 D w hw he f (ambientReflection w hw x) =
    leftNormalEquiv w hw (f (ambientReflection w hw (ambientReflection w hw x))) at h₂
  rw [h₁,h₂,ambientReflection_involutive w hw x,leftNormalEquiv_sq,h₃]
  rfl

theorem reflectionL2_symm_apply (f : HypersurfaceL2 D) :
    (reflectionL2 D w hw he).symm f = -reflectionL2 D w hw he f := by
  apply (reflectionL2 D w hw he).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_neg,reflectionL2_sq,neg_neg]

theorem reflectionL2_boundaryL2
    {u : Ambient m → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun x => cliffordEuclideanCoord m (u x)) 2 D.surfaceMeasure) :
    reflectionL2 D w hw he (boundaryL2 D u) =
      boundaryL2 D (fun x => normalBlade w * u (ambientReflection w hw x)) := by
  have hmp := surfaceMeasurePreserving D (ambientReflection w hw) he
  have hu₁ : MemLp (fun x => cliffordEuclideanCoord m (u (ambientReflection w hw x)))
      2 D.surfaceMeasure := hu.comp_measurePreserving hmp
  have hu₂ : MemLp (fun x => cliffordEuclideanCoord m
      (normalBlade w * u (ambientReflection w hw x))) 2 D.surfaceMeasure := by
    have h := (leftNormalEquiv w hw).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hu₁
    apply h.ae_eq
    filter_upwards [] with x
    exact leftNormalEquiv_apply w hw _
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp (boundaryL2_ae_eq hu)
  apply Lp.ext
  filter_upwards [reflectionL2_ae D w hw he (boundaryL2 D u),hcomp,
    boundaryL2_ae_eq hu₂] with x h₁ h₂ h₃
  change boundaryL2 D u (ambientReflection w hw x) =
    cliffordEuclideanCoord m (u (ambientReflection w hw x)) at h₂
  rw [h₁,h₂,h₃,leftNormalEquiv_apply]

/-- The Clifford-valued pairing, not merely its real part, is invariant. -/
theorem cliffordInnerL2_reflection (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (reflectionL2 D w hw he f) (reflectionL2 D w hw he g) =
      cliffordInnerL2 D f g := by
  rw [cliffordInnerL2,cliffordInnerL2]
  congr 1
  let F : Ambient m → CoeffSpace m :=
    fun x => cliffordMulE2 m (cliffordConjE2 m (f x)) (g x)
  calc
    (∫ x, cliffordMulE2 m (cliffordConjE2 m (reflectionL2 D w hw he f x))
        (reflectionL2 D w hw he g x) ∂D.surfaceMeasure) =
        ∫ x, F (ambientReflection w hw x) ∂D.surfaceMeasure := by
      apply integral_congr_ae
      filter_upwards [reflectionL2_ae D w hw he f,reflectionL2_ae D w hw he g] with x h₁ h₂
      rw [h₁,h₂]
      obtain ⟨a,ha⟩ := (cliffordEuclideanCoord m).surjective (f (ambientReflection w hw x))
      obtain ⟨b,hb⟩ := (cliffordEuclideanCoord m).surjective (g (ambientReflection w hw x))
      simp only [F,← ha,← hb,leftNormalEquiv_apply,cliffordConjE2_apply,
        cliffordMulE2_apply,cliffordConj_mul]
      congr 1
      calc
        (cliffordConj a * cliffordConj (normalBlade w)) * (normalBlade w * b) =
            cliffordConj a * (cliffordConj (normalBlade w) * normalBlade w) * b := by
          noncomm_ring
        _ = cliffordConj a * b := by rw [normalBlade_conj_mul w hw,mul_one]
    _ = ∫ x, F x ∂D.surfaceMeasure :=
      (surfaceMeasurePreserving D (ambientReflection w hw) he).integral_comp
        (ambientReflection w hw).toHomeomorph.measurableEmbedding F

end Reflection

section Hardy

variable {n : ℕ}
variable (D : SmoothDomain (n+1)) (w : EuclideanPoint (n+1))
variable (hw : ∑ i, w i ^ 2 = 1)
variable (he : DomainSymmetry D (ambientReflection w hw))

include hw he in
/-- The actual reflection preserves the coordinate interior. -/
theorem reflection_mem_domainInner {y : EuclideanPoint (n+1)} (hy : y ∈ domainInner D) :
    linearSubstMap (reflectionMatrix w) y ∈ domainInner D := by
  change D.ρ ((euclideanSpaceEquiv (n+1)).symm y) < 0 at hy
  change D.ρ ((euclideanSpaceEquiv (n+1)).symm
    (linearSubstMap (reflectionMatrix w) y)) < 0
  have h : (euclideanSpaceEquiv (n+1)).symm (linearSubstMap (reflectionMatrix w) y) =
      ambientReflection w hw ((euclideanSpaceEquiv (n+1)).symm y) := by
    apply (euclideanSpaceEquiv (n+1)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,ambientReflection_coordinates,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h,he]
  exact hy

theorem reflectionL2_trace
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)}
    (hf : CliffordSmooth f) :
    reflectionL2 D w hw he (boundaryL2 D (fun x => f (euclideanSpaceEquiv (n+1) x))) =
      boundaryL2 D (fun x => smoothReflection w f (euclideanSpaceEquiv (n+1) x)) := by
  rw [reflectionL2_boundaryL2 D w hw he (memLp_boundary_of_cliffordSmooth hf)]
  apply congrArg (boundaryL2 D)
  funext x
  rw [ambientReflection_coordinates]
  rfl

/-- Take the closure of the actual smooth-monogenic trace submodule.
The reflection maps the generating range into the Hardy space, hence
its full closed span, by a closed submodule preimage. -/
theorem reflectionL2_mem_hardyPlus {f : HypersurfaceL2 D}
    (hf : f ∈ hardyPlusBoundary D) :
    reflectionL2 D w hw he f ∈ hardyPlusBoundary D := by
  let W := LinearMap.range (boundaryTraceL2 D (monogenicInner D) fun _ hg => hg.1)
  let K := W.topologicalClosure
  let R := reflectionL2 D w hw he
  have hclosed : IsClosed ((K.comap R.toLinearEquiv.toLinearMap : Submodule ℝ
      (HypersurfaceL2 D)) : Set (HypersurfaceL2 D)) :=
    W.isClosed_topologicalClosure.preimage R.continuous
  have hle : W ≤ K.comap R.toLinearEquiv.toLinearMap := by
    rintro _ ⟨g,rfl⟩
    change R (boundaryL2 D (fun x => g.1 (euclideanSpaceEquiv (n+1) x))) ∈ K
    rw [show R (boundaryL2 D (fun x => g.1 (euclideanSpaceEquiv (n+1) x))) =
      boundaryL2 D (fun x => smoothReflection w g.1 (euclideanSpaceEquiv (n+1) x)) from
        reflectionL2_trace D w hw he g.2.1]
    have hg := smoothReflection_mem_monogenicInner D hw
      (fun y hy => reflection_mem_domainInner D w hw he hy) g.2
    exact Submodule.le_topologicalClosure W ⟨⟨smoothReflection w g.1,hg⟩,rfl⟩
  change f ∈ K at hf
  exact (W.topologicalClosure_minimal hle hclosed hf :
    f ∈ K.comap R.toLinearEquiv.toLinearMap)

theorem reflectionL2_symm_mem_hardyPlus {f : HypersurfaceL2 D}
    (hf : f ∈ hardyPlusBoundary D) :
    (reflectionL2 D w hw he).symm f ∈ hardyPlusBoundary D := by
  rw [reflectionL2_symm_apply]
  exact neg_mem (reflectionL2_mem_hardyPlus D w hw he hf)

/-- The actual orthogonal Szego projection commutes with reflection. -/
theorem P_reflectionL2 (hn : 2 ≤ n+1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (reflectionL2 D w hw he f) =
      reflectionL2 D w hw he ((hypersurfaceHilbertData D hn).P f) := by
  have hK := hardyPlusBoundary_eq (D := D) hn
  apply starProjection_comm_of_mapsTo _ (reflectionL2 D w hw he)
  · intro g hg
    rw [← hK] at hg ⊢
    exact reflectionL2_mem_hardyPlus D w hw he hg
  · intro g hg
    rw [← hK] at hg ⊢
    exact reflectionL2_symm_mem_hardyPlus D w hw he hg

/-- The already released Clifford self-adjoint projection identity gives
commutation with arbitrary right constants, not just basis monomials. -/
theorem P_mulRight_constant (hn : 2 ≤ n+1) (a : EuclideanCliffordAlgebra (n+1))
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (mulRightL2 D a f) =
      mulRightL2 D a ((hypersurfaceHilbertData D hn).P f) := by
  refine ext_inner_right ℝ fun g => ?_
  rw [← cliffordScalarCoord_cliffordInnerL2,← cliffordScalarCoord_cliffordInnerL2,
    cliffordInnerL2_P_left,cliffordInnerL2_mulRightL2_left,
    cliffordInnerL2_mulRightL2_left,cliffordInnerL2_P_left]

include he in
/-- The normal and fundamental kernel transform as reflected vectors.
Their product is even, so the two vector-reflection signs give
W C(r_w x,0) = C(x,0) W. -/
theorem cauchyKernelFun_reflection_zero (x : Ambient (n+1)) :
    normalBlade w * cauchyKernelFun D 0 (ambientReflection w hw x) =
      cauchyKernelFun D 0 x * normalBlade w := by
  let W := normalBlade w
  let e := ambientReflection w hw
  let y := euclideanSpaceEquiv (n+1) x
  have hN : cliffordNormal D (e x) = W * cliffordNormal D x * W := by
    unfold cliffordNormal
    rw [normal_symmetry D e he,ambientReflection_coordinates,
      ι_linearSubstMap_reflectionMatrix hw]
    rfl
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm (n+1))
      (euclideanSpaceEquiv (n+1) (e x)) = W *
        CliffordAlgebra.ι (euclideanQuadraticForm (n+1)) y * W := by
    rw [ambientReflection_coordinates,ι_linearSubstMap_reflectionMatrix hw]
    rfl
  have hnorm : euclideanNorm (euclideanSpaceEquiv (n+1) (e x)) = euclideanNorm y := by
    dsimp [y]
    rw [euclideanNorm_euclideanSpaceEquiv,euclideanNorm_euclideanSpaceEquiv,e.norm_map]
  have hE : fundamentalSolution (n+1) (euclideanSpaceEquiv (n+1) (e x)) =
      W * fundamentalSolution (n+1) y * W := by
    simp only [fundamentalSolution_eq_smul_ι,hnorm,hι,mul_smul_comm,smul_mul_assoc]
  change W * cauchyKernelFun D 0 (e x) = cauchyKernelFun D 0 x * W
  simp only [cauchyKernelFun_eq_normal_mul,sub_zero,hN,hE]
  calc
    W * ((W * cliffordNormal D x * W) * (W * fundamentalSolution (n+1) y * W)) =
        (W * W) * cliffordNormal D x * (W * W) * fundamentalSolution (n+1) y * W := by
      noncomm_ring
    _ = cliffordNormal D x * fundamentalSolution (n+1) y * W := by
      rw [show W * W = -1 from normalBlade_sq w hw]
      simp

theorem reflectionL2_cauchyKernel_zero (hx : (0 : EuclideanPoint (n+1)) ∈ domainInner D) :
    reflectionL2 D w hw he (cauchyKernelL2 D 0) =
      mulRightL2 D (normalBlade w) (cauchyKernelL2 D 0) := by
  have hmem := memLp_cauchyKernelFun D (notMem_domainBoundary_of_mem_domainInner D hx)
  unfold cauchyKernelL2
  rw [reflectionL2_boundaryL2 D w hw he hmem,mulRightL2_boundaryL2 _ hmem]
  exact congrArg (boundaryL2 D) (funext (cauchyKernelFun_reflection_zero D w hw he))

theorem reflectionL2_szegoKernel_zero (hn : 2 ≤ n+1)
    (hx : (0 : EuclideanPoint (n+1)) ∈ domainInner D) :
    reflectionL2 D w hw he (szegoKernelL2 D hn 0) =
      mulRightL2 D (normalBlade w) (szegoKernelL2 D hn 0) := by
  unfold szegoKernelL2
  rw [← P_reflectionL2 D w hw he hn,reflectionL2_cauchyKernel_zero D w hw he hx,
    P_mulRight_constant D hn]

include hw he in
/-- Genuine diagonal covariance under a unit-normal reflection, with no
kernel-covariance or shape-calculus hypothesis. -/
theorem actual_diagonal_reflection (hn : 2 ≤ n+1)
    (hx : (0 : EuclideanPoint (n+1)) ∈ domainInner D) :
    hypersurfaceSzegoKernel D hn 0 0 =
      cliffordConj (normalBlade w) * hypersurfaceSzegoKernel D hn 0 0 * normalBlade w := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2]
  let S := szegoKernelL2 D hn 0
  have h := cliffordInnerL2_reflection D w hw he S S
  rw [show reflectionL2 D w hw he S = mulRightL2 D (normalBlade w) S from
    reflectionL2_szegoKernel_zero D w hw he hn hx,cliffordInnerL2_mulRightL2] at h
  exact h.symm

include hw he in
/-- Equivalent algebraic commutation law, used to eliminate the grade-four
coordinate when a cap amplitude vanishes. -/
theorem actual_diagonal_commutes_normal (hn : 2 ≤ n+1)
    (hx : (0 : EuclideanPoint (n+1)) ∈ domainInner D) :
    Commute (normalBlade w) (hypersurfaceSzegoKernel D hn 0 0) := by
  let S := hypersurfaceSzegoKernel D hn 0 0
  let W := normalBlade w
  have h : S = cliffordConj W * S * W := actual_diagonal_reflection D w hw he hn hx
  change W * S = S * W
  calc
    W * S = W * (cliffordConj W * S * W) := congrArg (W * ·) h
    _ = (W * cliffordConj W) * S * W := by noncomm_ring
    _ = S * W := by rw [show W * cliffordConj W = 1 from normalBlade_mul_conj w hw,one_mul]

end Hardy

end CliffordAnalysis.SzegoDiagonals.ExistingPaperHardyReflection
