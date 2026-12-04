/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Smoothness of translates integrated against an integrable weight

For a kernel `K : H → E`, `H` finite dimensional, that is `C^∞` with every iterated derivative
bounded, a weight `w` integrable for `μ` and a continuous bilinear `B`, the integral
`Φ(b) = ∫ B(K(x − b), w(x)) dμ(x)` is `C^∞` (`contDiff_integral_comp_sub`), and it is differentiated
under the integral, `DΦ(b) = ∫ B(−DK(x − b) ·, w(x)) dμ(x)` (`hasFDerivAt_integral_comp_sub`): the
kernel and its derivative being bounded, `‖B‖ C ‖w‖` dominates, and each directional derivative is an
integral of the same kind with the kernel `y ↦ DK(y) v`.  A Schwartz function read through continuous
linear maps is such a kernel (`iteratedFDeriv_bounded_schwartz_comp`).  Used for the transforms of
[BSch, §3.3].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {H E F G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A kernel of class `C^∞` with every iterated derivative bounded. -/
def BoundedSmoothKernel (K : H → E) : Prop :=
  ContDiff ℝ ∞ K ∧ ∀ k : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ k K y‖ ≤ C

theorem BoundedSmoothKernel.bound_zero {K : H → E} (hK : BoundedSmoothKernel K) : ∃ C, ∀ y, ‖K y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.2 0
  exact ⟨C, fun y => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hC y⟩

theorem BoundedSmoothKernel.bound_one {K : H → E} (hK : BoundedSmoothKernel K) :
    ∃ C, ∀ y, ‖fderiv ℝ K y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.2 1
  exact ⟨C, fun y => by rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hC y⟩

/-- The directional derivatives `y ↦ DK(y) v` of a bounded smooth kernel are bounded smooth kernels. -/
theorem BoundedSmoothKernel.fderiv_apply {K : H → E} (hK : BoundedSmoothKernel K) (v : H) :
    BoundedSmoothKernel fun y => fderiv ℝ K y v := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ K) := hK.1.fderiv_right (m := ∞) le_rfl
  refine ⟨hd.clm_apply contDiff_const, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hK.2 (k + 1)
  refine ⟨‖v‖ * C, fun y => ?_⟩
  calc ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ K y v) y‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ K) y‖ :=
        norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by exact_mod_cast le_top)
    _ ≤ ‖v‖ * C := by rw [norm_iteratedFDeriv_fderiv]; gcongr; exact hC y

/-- A Schwartz function read through continuous linear maps, `y ↦ L(Ψ(T y))`, is a bounded smooth
kernel. -/
theorem boundedSmoothKernel_schwartz_comp {D U : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (Ψ : SchwartzMap D U) (L : U →L[ℝ] E) (T : H →L[ℝ] D) :
    BoundedSmoothKernel fun y => L (Ψ (T y)) := by
  have hΨ : ContDiff ℝ ∞ Ψ := Ψ.smooth ⊤
  refine ⟨L.contDiff.comp (hΨ.comp T.contDiff), fun k => ⟨‖L‖ * (SchwartzMap.seminorm ℝ 0 k Ψ * ‖T‖ ^ k),
    fun y => ?_⟩⟩
  have h1 : ‖iteratedFDeriv ℝ k (L ∘ (Ψ ∘ T)) y‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (Ψ ∘ T) y‖ :=
    L.norm_iteratedFDeriv_comp_left (hΨ.comp T.contDiff).contDiffAt (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ k (Ψ ∘ T) y‖ ≤ ‖iteratedFDeriv ℝ k Ψ (T y)‖ * ‖T‖ ^ k := by
    rw [T.iteratedFDeriv_comp_right hΨ y (by exact_mod_cast le_top)]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _ |>.trans (by simp)
  have h3 : ‖iteratedFDeriv ℝ k Ψ (T y)‖ ≤ SchwartzMap.seminorm ℝ 0 k Ψ :=
    Ψ.norm_iteratedFDeriv_le_seminorm ℝ k _
  calc ‖iteratedFDeriv ℝ k (fun y => L (Ψ (T y))) y‖ = ‖iteratedFDeriv ℝ k (L ∘ (Ψ ∘ T)) y‖ := rfl
    _ ≤ _ := h1.trans (by gcongr; exact h2.trans (by gcongr))

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H}

/-- **The derivative under the integral sign** of `b ↦ ∫ B(K(x − b), w(x)) dμ(x)`, for `K` of class
`C¹` with bounded values and derivative and `w` integrable. -/
theorem hasFDerivAt_integral_comp_sub {K : H → E} (hK : ContDiff ℝ 1 K) {M : ℝ} (hM0 : ∀ y, ‖K y‖ ≤ M)
    (hM : ∀ y, ‖fderiv ℝ K y‖ ≤ M) {w : H → F} (hw : Integrable w μ) (B : E →L[ℝ] F →L[ℝ] G) (b : H) :
    Integrable (fun x => (B.flip (w x)).comp (-(fderiv ℝ K (x - b)))) μ ∧
      HasFDerivAt (fun b' => ∫ x, B (K (x - b')) (w x) ∂μ)
        (∫ x, (B.flip (w x)).comp (-(fderiv ℝ K (x - b))) ∂μ) b := by
  have hcont : Continuous K := hK.continuous
  have hdiff : Differentiable ℝ K := hK.differentiable one_ne_zero
  have hdx : ∀ x b', HasFDerivAt (fun b' => K (x - b')) (-(fderiv ℝ K (x - b'))) b' := fun x b' => by
    have := (hdiff (x - b')).hasFDerivAt.comp b' ((hasFDerivAt_id b').const_sub x)
    simpa [Function.comp_def] using this
  set F' : H → H → H →L[ℝ] G := fun b' x => (B.flip (w x)).comp (-(fderiv ℝ K (x - b')))
  have hbound : ∀ b' x, ‖F' b' x‖ ≤ ‖B‖ * M * ‖w x‖ := fun b' x => by
    calc ‖F' b' x‖ ≤ ‖B.flip (w x)‖ * ‖-(fderiv ℝ K (x - b'))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B.flip‖ * ‖w x‖) * M := by
          gcongr
          · exact (B.flip).le_opNorm _
          · rw [norm_neg]; exact hM _
      _ = ‖B‖ * M * ‖w x‖ := by rw [ContinuousLinearMap.opNorm_flip]; ring
  have hwm : AEStronglyMeasurable w μ := hw.aestronglyMeasurable
  have hFm : ∀ b', AEStronglyMeasurable (fun x => B (K (x - b')) (w x)) μ := fun b' =>
    B.aestronglyMeasurable_comp₂ (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable hwm
  have hF'm : AEStronglyMeasurable (F' b) μ := by
    have hc : Continuous fun x => -(fderiv ℝ K (x - b)) :=
      ((hK.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)).neg
    exact (ContinuousLinearMap.compL ℝ H E G).aestronglyMeasurable_comp₂
      (B.flip.continuous.comp_aestronglyMeasurable hwm) hc.aestronglyMeasurable
  have hbint : Integrable (fun x => ‖B‖ * M * ‖w x‖) μ := hw.norm.const_mul _
  have hFint : Integrable (fun x => B (K (x - b)) (w x)) μ := by
    refine hbint.mono' (hFm b) (Eventually.of_forall fun x => ?_)
    calc ‖B (K (x - b)) (w x)‖ ≤ ‖B‖ * ‖K (x - b)‖ * ‖w x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M * ‖w x‖ := by gcongr; exact hM0 _
  refine ⟨hbint.mono' hF'm (Eventually.of_forall fun x => hbound b x), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F' := F') (x₀ := b)
    (F := fun b' x => B (K (x - b')) (w x)) univ_mem (Eventually.of_forall hFm) hFint hF'm
    (Eventually.of_forall fun x b' _ => hbound b' x) hbint
    (Eventually.of_forall fun x b' _ => ((B.flip (w x)).hasFDerivAt.comp b' (hdx x b')))

/-- **Smoothness under the integral sign**: for a bounded smooth kernel `K` and `w` integrable,
`b ↦ ∫ B(K(x − b), w(x)) dμ(x)` is `C^∞`. -/
theorem contDiff_integral_comp_sub {K : H → E} (hK : BoundedSmoothKernel K) {w : H → F} (hw : Integrable w μ)
    (B : E →L[ℝ] F →L[ℝ] G) : ContDiff ℝ ∞ (fun b => ∫ x, B (K (x - b)) (w x) ∂μ) := by
  rw [contDiff_infty]
  intro N
  induction N generalizing K with
  | zero =>
    obtain ⟨M0, hM0⟩ := hK.bound_zero
    obtain ⟨M1, hM1⟩ := hK.bound_one
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun b =>
      ((hasFDerivAt_integral_comp_sub (hK.1.of_le (by exact_mod_cast le_top)) (M := max M0 M1)
        (fun y => (hM0 y).trans (le_max_left _ _)) (fun y => (hM1 y).trans (le_max_right _ _)) hw B b).2).continuousAt
  | succ N ih =>
    obtain ⟨M0, hM0⟩ := hK.bound_zero
    obtain ⟨M1, hM1⟩ := hK.bound_one
    have hD := fun b => hasFDerivAt_integral_comp_sub (hK.1.of_le (by exact_mod_cast le_top)) (M := max M0 M1)
        (fun y => (hM0 y).trans (le_max_left _ _)) (fun y => (hM1 y).trans (le_max_right _ _)) hw B b
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun b => (hD b).2.differentiableAt, fun h => absurd h (by simp), fun v => ?_⟩
    have he : (fun b => fderiv ℝ (fun b' => ∫ x, B (K (x - b')) (w x) ∂μ) b v) =
        fun b => -∫ x, B ((fun y => fderiv ℝ K y v) (x - b)) (w x) ∂μ := by
      funext b
      rw [(hD b).2.fderiv, ContinuousLinearMap.integral_apply (hD b).1, ← integral_neg]
      congr 1
      funext x
      simp
    rw [he]
    exact (ih (hK.fderiv_apply v)).neg

end ClassicalAnalysis
