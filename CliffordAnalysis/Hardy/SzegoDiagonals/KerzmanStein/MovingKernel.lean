/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.ShapeBridge
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# A bounded integral equation for the actual Szegő column

The reference library constructs the Szegő column by orthogonal projection.
For an interior evaluation point it also solves the Kerzman--Stein equation
`S - A S = C`, where `A` is the actual weakly singular integral operator and
`C` is the Cauchy evaluation column.  This equation has a unique solution.

On the undeformed unit ball, the full operator `A` vanishes.  These facts
reduce the moving-column problem to the dependence of a bounded integral
operator and a smooth explicit column on the deformation parameters.
They do not assert parameter regularity or the fourth-variation identity.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingMovingKernel

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The adjoint form of the Kerzman--Stein projection equation. -/
theorem projection_sub_ks_projection (G : HilbertInvolutionData X) (f : X) :
    G.P f - G.ks (G.P f) = G.dMinus f := by
  rw [G.ks_eq_cauchyPlus_sub_dMinus, G.cauchyPlus_P, ← G.dMinus_P]
  abel

/-- A skew real Hilbert-space operator has an everywhere invertible
resolvent at `1`; this uses coercivity, not a smallness assumption. -/
theorem isUnit_one_sub_of_inner_zero (A : X →L[ℝ] X)
    (hA : ∀ f, ⟪A f, f⟫_ℝ = 0) : IsUnit (1 - A) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (1 - A)
    (c := 1) (by norm_num)
  intro f
  simp [inner_sub_left, hA]

omit [CompleteSpace X] in
/-- Solving the bounded equation by the genuine Banach-algebra inverse. -/
theorem eq_inverse_apply_of_equation (A : X →L[ℝ] X)
    (hA : IsUnit (1 - A)) {s c : X} (hs : s - A s = c) :
    s = Ring.inverse (1 - A) c := by
  have he : (1 - A) s = c := by simpa using hs
  have hi := congrArg (fun z => Ring.inverse (1 - A) z) he
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hA,
    one_apply_eq_self] at hi
  exact hi

end Abstract

section ActualColumn

variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

/-- The actual column solves a bounded integral equation, with no shape
regularity hypothesis.  The interior hypothesis is essential to the
Cauchy-column identity used here. -/
theorem szegoKernelL2_sub_kerzmanSteinOp {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    szegoKernelL2 D hn x - kerzmanSteinOp D hn (szegoKernelL2 D hn x) =
      cauchyKernelL2 D x := by
  rw [kerzmanSteinOp_eq_ks hn, szegoKernelL2, projection_sub_ks_projection]
  apply (hypersurfaceHilbertData D hn).mem_hardyMinus_orthogonal_iff_dMinus.mp
  rw [← hardyMinusBoundary_eq hn]
  exact cauchyKernelL2_mem_hardyMinusBoundary_orthogonal hx

/-- The actual weakly singular operator is skew for the real Hilbert
pairing. -/
theorem inner_kerzmanSteinOp_self (f : HypersurfaceL2 D) :
    ⟪kerzmanSteinOp D hn f, f⟫_ℝ = 0 := by
  rw [kerzmanSteinOp_eq_half_smul hn]
  simp only [smul_apply, sub_apply,
    real_inner_smul_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm f]
  ring

/-- The equation `s - A s = c` has at most one solution, without a
small-operator-norm hypothesis. -/
theorem injective_sub_kerzmanSteinOp :
    Function.Injective (fun f : HypersurfaceL2 D => f - kerzmanSteinOp D hn f) := by
  intro f g hfg
  have he : (f - g) - kerzmanSteinOp D hn (f - g) = 0 := by
    rw [map_sub]
    linear_combination (norm := module) hfg
  have hi := congrArg (fun z => ⟪z, f - g⟫_ℝ) he
  rw [inner_sub_left, inner_kerzmanSteinOp_self hn, sub_zero, inner_zero_left] at hi
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hi)

/-- Identifying a solution of the explicit integral equation identifies the
reference library's actual Szegő column. -/
theorem eq_szegoKernelL2_of_sub_kerzmanSteinOp {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {s : HypersurfaceL2 D}
    (hs : s - kerzmanSteinOp D hn s = cauchyKernelL2 D x) :
    s = szegoKernelL2 D hn x :=
  injective_sub_kerzmanSteinOp hn (hs.trans (szegoKernelL2_sub_kerzmanSteinOp hn hx).symm)

/-- The resolvent of the actual weakly singular operator is invertible on
the full boundary Hilbert space. -/
theorem isUnit_one_sub_kerzmanSteinOp : IsUnit (1 - kerzmanSteinOp D hn) :=
  isUnit_one_sub_of_inner_zero _ (inner_kerzmanSteinOp_self hn)

/-- An exact inverse formula for the actual Szegő evaluation column. -/
theorem szegoKernelL2_eq_inverse_kerzmanSteinOp {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    szegoKernelL2 D hn x =
      Ring.inverse (1 - kerzmanSteinOp D hn) (cauchyKernelL2 D x) :=
  eq_inverse_apply_of_equation _ (isUnit_one_sub_kerzmanSteinOp hn)
    (szegoKernelL2_sub_kerzmanSteinOp hn hx)

end ActualColumn

section UnitBall

open ExistingShapeBridge

/-- On the round sphere the explicit Kerzman--Stein numerator cancels
identically, including the diagonal under the source's total definitions. -/
theorem kerzmanSteinKernel_unitBall_eq_zero {n : ℕ}
    {ξ ζ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ (unitBallDomain (n + 1)).boundary)
    (hζ : ζ ∈ (unitBallDomain (n + 1)).boundary) :
    kerzmanSteinKernel (unitBallDomain (n + 1)) ξ ζ = 0 := by
  rw [kerzmanSteinKernel_eq, cliffordNormal, cliffordNormal,
    unitBall_normal_eq hξ, unitBall_normal_eq hζ, map_sub, map_sub,
    sub_mul, mul_sub]
  have hξsq := ι_mul_ι_self_eq_neg_sq_euclideanNorm
    (euclideanSpaceEquiv (n + 1) ξ)
  have hζsq := ι_mul_ι_self_eq_neg_sq_euclideanNorm
    (euclideanSpaceEquiv (n + 1) ζ)
  rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_one_of_mem_unitBall_boundary hξ] at hξsq
  rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_one_of_mem_unitBall_boundary hζ] at hζsq
  rw [hξsq, hζsq]
  module

/-- The actual operator-valued Schur kernel is zero everywhere for the
unit ball; its indicator already makes it zero off the boundary. -/
theorem kerzmanSteinKernelCLM_unitBall_eq_zero (n : ℕ)
    (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    kerzmanSteinKernelCLM (unitBallDomain (n + 1)) ξ ζ = 0 := by
  by_cases h : (ξ, ζ) ∈ (unitBallDomain (n + 1)).boundary ×ˢ
      (unitBallDomain (n + 1)).boundary
  · simp [kerzmanSteinKernelCLM, h, kerzmanSteinKernel_unitBall_eq_zero h.1 h.2]
  · simp [kerzmanSteinKernelCLM, h]

/-- The undeformed bounded operator is exactly zero, so its resolvent
starts at the identity. -/
theorem kerzmanSteinOp_unitBall_eq_zero (n : ℕ) (hn : 2 ≤ n + 1) :
    kerzmanSteinOp (unitBallDomain (n + 1)) hn = 0 := by
  ext f : 1
  change kerzmanSteinOp (unitBallDomain (n + 1)) hn f =
    (0 : HypersurfaceL2 (unitBallDomain (n + 1)))
  apply Lp.ext
  filter_upwards [kerzmanSteinOp_ae_eq (unitBallDomain (n + 1)) hn f,
    Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin (n + 1)))) 2
      (unitBallDomain (n + 1)).surfaceMeasure] with ξ hξ hzero
  rw [hzero]
  simpa [kerzmanSteinKernelCLM_unitBall_eq_zero] using hξ

end UnitBall

section Transport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

/-- The actual bounded integral operator transported to a fixed Hilbert
space by an isometric identification of boundary spaces. -/
def transportedKerzmanSteinOp (e : HypersurfaceL2 D ≃ₗᵢ[ℝ] X) : X →L[ℝ] X :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kerzmanSteinOp D hn).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem transportedKerzmanSteinOp_apply (e : HypersurfaceL2 D ≃ₗᵢ[ℝ] X) (f : X) :
    transportedKerzmanSteinOp hn e f = e (kerzmanSteinOp D hn (e.symm f)) := rfl

theorem inner_transportedKerzmanSteinOp_self (e : HypersurfaceL2 D ≃ₗᵢ[ℝ] X)
    (f : X) : ⟪transportedKerzmanSteinOp hn e f, f⟫_ℝ = 0 := by
  obtain ⟨g, rfl⟩ := e.surjective f
  rw [transportedKerzmanSteinOp_apply, e.symm_apply_apply, e.inner_map_map]
  exact inner_kerzmanSteinOp_self hn g

variable [CompleteSpace X]

theorem isUnit_one_sub_transportedKerzmanSteinOp
    (e : HypersurfaceL2 D ≃ₗᵢ[ℝ] X) : IsUnit (1 - transportedKerzmanSteinOp hn e) :=
  isUnit_one_sub_of_inner_zero _ (inner_transportedKerzmanSteinOp_self hn e)

/-- The exact resolvent equation survives transport, without requiring
regularity of the family of isometries as an assumption. -/
theorem transported_szegoKernelL2_eq_inverse (e : HypersurfaceL2 D ≃ₗᵢ[ℝ] X)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    e (szegoKernelL2 D hn x) =
      Ring.inverse (1 - transportedKerzmanSteinOp hn e) (e (cauchyKernelL2 D x)) := by
  apply eq_inverse_apply_of_equation _ (isUnit_one_sub_transportedKerzmanSteinOp hn e)
  rw [transportedKerzmanSteinOp_apply, e.symm_apply_apply, ← map_sub,
    szegoKernelL2_sub_kerzmanSteinOp hn hx]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A precise reduction of moving-column regularity.  It suffices to prove
operator-norm regularity of the transported explicit Kerzman--Stein
integral operator and norm regularity of the transported Cauchy column.
This conclusion concerns the reference library's actual Szegő column.

The hypotheses here are not proved for the radial family in this file.
In particular, pointwise smoothness of a singular kernel is insufficient
for the operator-norm hypothesis. -/
theorem contDiffOn_transported_szegoKernelL2
    (domains : P → SmoothDomain (n + 1))
    (e : ∀ t, HypersurfaceL2 (domains t) ≃ₗᵢ[ℝ] X)
    (x : EuclideanPoint (n + 1)) {U : Set P} {r : ℕ∞ω}
    (hx : ∀ t ∈ U, x ∈ domainInner (domains t))
    (hA : ContDiffOn ℝ r (fun t => transportedKerzmanSteinOp hn (e t)) U)
    (hc : ContDiffOn ℝ r (fun t => e t (cauchyKernelL2 (domains t) x)) U) :
    ContDiffOn ℝ r (fun t => e t (szegoKernelL2 (domains t) hn x)) U := by
  have hi : ContDiffOn ℝ r
      (fun t => Ring.inverse (1 - transportedKerzmanSteinOp hn (e t))) U := by
    intro t ht
    obtain ⟨u, hu⟩ := isUnit_one_sub_transportedKerzmanSteinOp hn (e t)
    have hu' : ContDiffAt ℝ r Ring.inverse (1 - transportedKerzmanSteinOp hn (e t)) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hu'.comp_contDiffWithinAt t ((contDiffOn_const.sub hA) t ht)
  exact (hi.clm_apply hc).congr fun t ht =>
    transported_szegoKernelL2_eq_inverse hn (e t) (hx t ht)

/-- Regularity of each actual Clifford coordinate of the Szegő diagonal
reduces to the same bounded-operator hypothesis and explicit Cauchy
columns.  The additional column is multiplication by a fixed Clifford
basis monomial before the boundary-space transport. -/
theorem contDiffOn_diagonal_coordinate_of_transported_data
    (domains : P → SmoothDomain (n + 1))
    (e : ∀ t, HypersurfaceL2 (domains t) ≃ₗᵢ[ℝ] X)
    (x : EuclideanPoint (n + 1)) (T : Finset (Fin (n + 1)))
    {U : Set P} {r : ℕ∞ω}
    (hx : ∀ t ∈ U, x ∈ domainInner (domains t))
    (hA : ContDiffOn ℝ r (fun t => transportedKerzmanSteinOp hn (e t)) U)
    (hc : ContDiffOn ℝ r (fun t => e t (cauchyKernelL2 (domains t) x)) U)
    (hcT : ContDiffOn ℝ r (fun t => e t
      (mulRightL2 (domains t) (euclideanCliffordMonomial (n + 1) T)
        (cauchyKernelL2 (domains t) x))) U) :
    ContDiffOn ℝ r (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel (domains t) hn x x) T) U := by
  have hs := contDiffOn_transported_szegoKernelL2 hn domains e x hx hA hc
  apply (hcT.inner ℝ hs).congr
  intro t ht
  rw [(e t).inner_map_map, hypersurfaceSzegoKernel, coord_cliffordInnerL2]

end Transport

end CliffordAnalysis.SzegoDiagonals.ExistingMovingKernel
