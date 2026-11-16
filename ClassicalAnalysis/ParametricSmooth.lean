/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PoissonKernel
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness of parametric integrals

Clifford-free, offered to mathlib as it stands (`plan.md` §4, M2): over a compact parameter space
with a finite measure, integrating a kernel that is `C^∞` on an open subset of `H × P` against a
continuous weight gives a `C^∞` function (`contDiffOn_integral_of_contDiffOn`), `H` finite
dimensional.  The induction runs through mathlib's `contDiffOn_succ_of_fderiv_apply`: each
directional derivative `∂ᵥ` is again an integral of a `C^∞` kernel, `q ↦ DK(q)(v, 0)`, so no
multilinear-map-valued integral is needed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis
variable {α H P : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Smoothness under the integral**: over a compact parameter space `α` with a finite measure, if
`K` is `C^∞` on an open `W ⊆ H × P` containing `(x, j a)` for `x ∈ U` open and every `a`, then
`x ↦ ∫ c(a) K(x, j a) dμ(a)` is `C^∞` on `U`, `c` and `j` continuous.  Induction on the order through
scalar directional derivatives, each again an integral of the same kind. -/
theorem contDiffOn_integral_of_contDiffOn {K : H × P → ℝ} {W : Set (H × P)} (hW : IsOpen W)
    (hK : ContDiffOn ℝ ∞ K W) {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, c a * K (x, j a) ∂μ) U := by
  rw [contDiffOn_infty]
  intro N
  induction N generalizing K with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    refine fun x hx => (continuousAt_integral_of_continuousOn hU ?_ hx).continuousWithinAt
    have hcomp : ContinuousOn (fun p : H × α => K (p.1, j p.2)) (U ×ˢ Set.univ) :=
      hK.continuousOn.comp (by fun_prop) fun p hp => hUW p.1 hp.1 p.2
    exact (hc.comp continuous_snd).continuousOn.mul hcomp
  | succ N ih =>
    have hK1 : ContinuousOn (fderiv ℝ K) W := hK.continuousOn_fderiv_of_isOpen hW (by simp)
    have hdiff : ∀ q ∈ W, DifferentiableAt ℝ K q := fun q hq =>
      (hK.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
    set F' : H → α → H →L[ℝ] ℝ := fun x a =>
      c a • (fderiv ℝ K (x, j a)).comp (ContinuousLinearMap.inl ℝ H P)
    have hF'c : ContinuousOn (fun p : H × α => F' p.1 p.2) (U ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun p : H × α => fderiv ℝ K (p.1, j p.2)) (U ×ˢ Set.univ) :=
        hK1.comp (by fun_prop) fun p hp => hUW p.1 hp.1 p.2
      exact (hc.comp continuous_snd).continuousOn.smul
        ((ContinuousLinearMap.compL ℝ H (H × P) ℝ).flip (ContinuousLinearMap.inl ℝ H P)
          |>.continuous.comp_continuousOn h1)
    have hFs : ∀ x ∈ U, Continuous fun a => c a * K (x, j a) := fun x hx =>
      hc.mul (hK.continuousOn.comp_continuous (by fun_prop) fun a => hUW x hx a)
    have hd : ∀ x ∈ U, ∀ a, HasFDerivAt (fun y => c a * K (y, j a)) (F' x a) x := fun x hx a => by
      have hl : HasFDerivAt (fun y : H => (y, j a))
          ((ContinuousLinearMap.id ℝ H).prod 0) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const (j a) x)
      have h := (hdiff _ (hUW x hx a)).hasFDerivAt.comp x hl
      refine (h.const_mul (c a)).congr_fderiv ?_
      ext v
      simp [F']
    have hD : ∀ x ∈ U, HasFDerivAt (fun x => ∫ a, c a * K (x, j a) ∂μ) (∫ a, F' x a ∂μ) x :=
      fun x hx => hasFDerivAt_integral_of_continuousOn hU hFs hF'c hd hx
    -- the directional derivatives are integrals of the same kind
    have hKy : ∀ y : H, ContDiffOn ℝ ∞ (fun q => fderiv ℝ K q (y, 0)) W := fun y =>
      (hK.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    refine contDiffOn_succ_of_fderiv_apply (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun h => absurd h (by exact_mod_cast (WithTop.natCast_ne_top N))) fun y => ?_
    refine (ih (hKy y)).congr fun x hx => ?_
    rw [fderivWithin_of_isOpen hU hx, (hD x hx).fderiv]
    have hint : Integrable (F' x) μ :=
      (hF'c.comp_continuous (continuous_const.prodMk continuous_id)
        fun a => ⟨hx, trivial⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hint]
    simp [F']

/-- **Differentiation under the integral**: in the setting of `contDiffOn_integral_of_contDiffOn`,
`D(∫ c(a) K(·, j a) dμ)(x) y = ∫ c(a) DK(x, j a)(y, 0) dμ`. -/
theorem fderiv_integral_apply_of_contDiffOn {K : H × P → ℝ} {W : Set (H × P)} (hW : IsOpen W)
    (hK : ContDiffOn ℝ ∞ K W) {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : H} (hx : x ∈ U) (y : H) :
    fderiv ℝ (fun x => ∫ a, c a * K (x, j a) ∂μ) x y = ∫ a, c a * fderiv ℝ K (x, j a) (y, 0) ∂μ := by
  have hK1 : ContinuousOn (fderiv ℝ K) W := hK.continuousOn_fderiv_of_isOpen hW (by simp)
  have hdiff : ∀ q ∈ W, DifferentiableAt ℝ K q := fun q hq =>
    (hK.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  set F' : H → α → H →L[ℝ] ℝ := fun x a =>
    c a • (fderiv ℝ K (x, j a)).comp (ContinuousLinearMap.inl ℝ H P)
  have hF'c : ContinuousOn (fun p : H × α => F' p.1 p.2) (U ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : H × α => fderiv ℝ K (p.1, j p.2)) (U ×ˢ Set.univ) :=
      hK1.comp (by fun_prop) fun p hp => hUW p.1 hp.1 p.2
    exact (hc.comp continuous_snd).continuousOn.smul
      ((ContinuousLinearMap.compL ℝ H (H × P) ℝ).flip (ContinuousLinearMap.inl ℝ H P)
        |>.continuous.comp_continuousOn h1)
  have hFs : ∀ x ∈ U, Continuous fun a => c a * K (x, j a) := fun x hx =>
    hc.mul (hK.continuousOn.comp_continuous (by fun_prop) fun a => hUW x hx a)
  have hd : ∀ x ∈ U, ∀ a, HasFDerivAt (fun y => c a * K (y, j a)) (F' x a) x := fun x hx a => by
    have hl : HasFDerivAt (fun y : H => (y, j a))
        ((ContinuousLinearMap.id ℝ H).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const (j a) x)
    have h := (hdiff _ (hUW x hx a)).hasFDerivAt.comp x hl
    refine (h.const_mul (c a)).congr_fderiv ?_
    ext v
    simp [F']
  have hD := hasFDerivAt_integral_of_continuousOn (μ := μ) hU hFs hF'c hd hx
  have hint : Integrable (F' x) μ :=
    (hF'c.comp_continuous (continuous_const.prodMk continuous_id)
      fun a => ⟨hx, trivial⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hD.fderiv, ContinuousLinearMap.integral_apply hint]
  simp [F']

end ClassicalAnalysis
