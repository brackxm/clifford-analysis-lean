/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylor
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted

/-!
# The volume potential of a quaternion density

[BraMor, Proposition 2.4 (i)]: for a density `ξ` measurable and bounded on the compact subsets of
an open `Ω ⊇ B̄(c, R)`, the potential `P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du`, `g₁ = E₁`
(`quaternionKernel 1`), is smooth and left monogenic, `DP = 0`, off the closed ball
(`contDiffOn_and_quaternionDirac_eqOn_zero_volumePotential`).

## The argument

`P(x) = ∫ B(K(x, u), w(u)) du` with `B` the product of `ℍ`, `K(x, u) = −g₁(u − x)` smooth off the
diagonal and the weight `w = 1_B ξ` integrable and vanishing off `B̄(c, R)`
(`neg_setIntegral_quaternionKernel_mul_eq`, `integrable_indicator_euclideanBall`), so
differentiation under the integral (`ClassicalAnalysis/Calculus/ParametricSmoothWeighted.lean`) makes `P`
smooth off `B̄(c, R)` with `DP(x) = ∫ D_x K(x, u) w(u) du`, and `D_x[−g₁(u − x)] = (Dg₁)(u − x) = 0`
for `u ≠ x` (`quaternionDirac_neg_quaternionKernel_one_const_sub`).

The paper's own statements: `Literature/BrackxIntegralForms.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ClassicalAnalysis
open scoped ContDiff Quaternion

namespace CliffordAnalysis

/-- The potential `−∫_{B(c,R)} g₁(u − x) ξ(u) du` as an integral of the product with the weight
`1_B ξ`. -/
theorem neg_setIntegral_quaternionKernel_mul_eq (c : EuclideanPoint 4) (R : ℝ)
    (ξ : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u =
      ∫ u, ContinuousLinearMap.mul ℝ ℍ (-quaternionKernel 1 (u - x))
        ((euclideanBall c R).indicator ξ u) := by
  rw [← integral_neg, ← integral_indicator (measurableSet_euclideanBall c R)]
  congr 1
  funext u
  by_cases hu : u ∈ euclideanBall c R
  · simp [indicator_of_mem hu]
  · simp [indicator_of_notMem hu]

/-- A density bounded on the compact subsets of `Ω` and a.e.-strongly measurable on `Ω` is
integrable on a ball `B(c, R)` whose closure lies in `Ω`. -/
theorem integrable_indicator_euclideanBall {c : EuclideanPoint 4} {R : ℝ}
    {Ω : Set (EuclideanPoint 4)} (hsub : euclideanClosedBall c R ⊆ Ω) {ξ : EuclideanPoint 4 → ℍ}
    (hξm : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξb : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ u ∈ K, ‖ξ u‖ ≤ M) :
    Integrable ((euclideanBall c R).indicator ξ) := by
  have hB := measurableSet_euclideanBall c R
  have hBB := euclideanBall_subset_euclideanClosedBall c R
  obtain ⟨M, hM⟩ := hξb _ hsub (isCompact_euclideanClosedBall c R)
  rw [integrable_indicator_iff hB]
  refine Integrable.mono' (g := fun _ => M) (integrableOn_const
      ((measure_mono hBB).trans_lt (isCompact_euclideanClosedBall c R).measure_lt_top).ne)
    (hξm.mono_set (hBB.trans hsub)) ?_
  exact (ae_restrict_iff' hB).2 (Eventually.of_forall fun u hu => hM u (hBB hu))

/-- `D_x[−g₁(y − x)] = (Dg₁)(y − x) = 0` for `x ≠ y`. -/
theorem quaternionDirac_neg_quaternionKernel_one_const_sub {x y : EuclideanPoint 4}
    (hxy : y - x ≠ 0) :
    quaternionDirac (fun x' => -quaternionKernel 1 (y - x')) x = 0 := by
  have hg : DifferentiableAt ℝ (quaternionKernel 1) (y - x) :=
    ((contDiffOn_quaternionKernel 1).contDiffAt (isOpen_ne.mem_nhds hxy)).differentiableAt
      (by simp)
  have h : HasFDerivAt (fun x' => -quaternionKernel 1 (y - x'))
      (-((fderiv ℝ (quaternionKernel 1) (y - x)).comp (-ContinuousLinearMap.id ℝ _))) x :=
    (hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub y)).neg
  rw [quaternionDirac_eq_quaternionDiracCLM, h.fderiv]
  have : -((fderiv ℝ (quaternionKernel 1) (y - x)).comp (-ContinuousLinearMap.id ℝ _)) =
      fderiv ℝ (quaternionKernel 1) (y - x) :=
    ContinuousLinearMap.ext fun v => by simp
  rw [this, ← quaternionDirac_eq_quaternionDiracCLM, quaternionDirac_quaternionKernel_one hxy]

/-- **[BraMor, Proposition 2.4 (i)]**: for `ξ` a.e.-strongly measurable on `Ω` and bounded on its
compact subsets, `P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du` is smooth and left monogenic off the closed
ball `B̄(c, R) ⊆ Ω`. -/
theorem contDiffOn_and_quaternionDirac_eqOn_zero_volumePotential {c : EuclideanPoint 4} {R : ℝ}
    {Ω : Set (EuclideanPoint 4)} (hsub : euclideanClosedBall c R ⊆ Ω) {ξ : EuclideanPoint 4 → ℍ}
    (hξm : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξb : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ u ∈ K, ‖ξ u‖ ≤ M) :
    ContDiffOn ℝ ∞ (fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u)
        (euclideanClosedBall c R)ᶜ ∧
      EqOn (quaternionDirac fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u)
        0 (euclideanClosedBall c R)ᶜ := by
  set w := (euclideanBall c R).indicator ξ
  set K : EuclideanPoint 4 × EuclideanPoint 4 → ℍ := fun q => -quaternionKernel 1 (q.2 - q.1)
  set W : Set (EuclideanPoint 4 × EuclideanPoint 4) := {q | q.2 - q.1 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hK : ContDiffOn ℝ ∞ K W :=
    (ContDiffOn.comp (g := quaternionKernel 1) (f := fun q : EuclideanPoint 4 × EuclideanPoint 4 =>
      q.2 - q.1) (contDiffOn_quaternionKernel 1) (by fun_prop) fun _ hq => hq).neg
  have hS := isCompact_euclideanClosedBall c R
  have hw : Integrable w := integrable_indicator_euclideanBall hsub hξm hξb
  have hwS : ∀ y ∉ euclideanClosedBall c R, w y = 0 := fun y hy =>
    indicator_of_notMem (fun h => hy (euclideanBall_subset_euclideanClosedBall c R h)) _
  have hU : IsOpen (euclideanClosedBall c R)ᶜ := hS.isClosed.isOpen_compl
  have hUW : ∀ x ∈ (euclideanClosedBall c R)ᶜ, ∀ y ∈ euclideanClosedBall c R, (x, y) ∈ W :=
    fun x hx y hy => by
      show y - x ≠ 0
      rw [sub_ne_zero]
      rintro rfl
      exact hx hy
  have heq : (fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u) =
      fun x => ∫ y, ContinuousLinearMap.mul ℝ ℍ (K (x, y)) (w y) :=
    funext fun x => neg_setIntegral_quaternionKernel_mul_eq c R ξ x
  rw [heq]
  refine ⟨contDiffOn_integral_clm_apply hW hK hS hw hwS _ hU hUW, fun x hx => ?_⟩
  obtain ⟨hint, hD⟩ :=
    hasFDerivAt_integral_clm_apply hW hK hS hw hwS (ContinuousLinearMap.mul ℝ ℍ) hU hUW hx
  rw [quaternionDirac_eq_quaternionDiracCLM, hD.fderiv,
    ← quaternionDiracCLM.integral_comp_comm hint, Pi.zero_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ euclideanClosedBall c R
  · have hxy : y - x ≠ 0 := hUW x hx y hy
    have hKy : HasFDerivAt (fun x' => K (x', y))
        ((fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
      ((hK.contDiffAt (hW.mem_nhds hxy)).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x y)
    have hD0 := quaternionDirac_neg_quaternionKernel_one_const_sub hxy
    rw [quaternionDirac_eq_quaternionDiracCLM] at hD0
    change quaternionDiracCLM (fderiv ℝ (fun x' => K (x', y)) x) = 0 at hD0
    rw [hKy.fderiv] at hD0
    calc quaternionDiracCLM (((ContinuousLinearMap.mul ℝ ℍ).flip (w y)).comp
          ((fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)))
        = quaternionDiracCLM ((fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)) * w y := by
          simp [quaternionDiracCLM, add_mul, mul_assoc]
      _ = 0 := by rw [hD0, zero_mul]
  · simp [hwS y hy]

end CliffordAnalysis
