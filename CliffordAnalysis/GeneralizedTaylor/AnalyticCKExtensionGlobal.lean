/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlaneCauchyKowalevski
public import CliffordAnalysis.GeneralizedTaylor.MultiPowerSeriesOfAnalytic

/-!
# No global CK extension of every analytic function

The Cauchy–Kowalevski extension of a function analytic on all of `ℝᵐ` lives on a neighbourhood of
`ℝᵐ` in `ℝ^{m+1}` (`exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq`), not on `ℝ^{m+1}` in general:
for `m = 1` the function `g(x₁) = (1 + x₁²)⁻¹` is analytic on `ℝ`, and a monogenic `F` on `ℝ²` with
`F(0, x₁) = g(x₁)` would be, read in `ℂ` (`CKSmooth/ComplexPlane.lean`), an entire function equal to
`(1 + t²)⁻¹` on the imaginary axis `z = it`, so `w ↦ F(iw)` would be entire and equal to
`(1 + w²)⁻¹` on the real axis, which has a pole at `w = i`
(`not_exists_differentiableOn_ball_two_eq_inv_one_add_sq`).
This refutes the global form of the CK theorem printed in [Pen13, Theorem 2, p. 4]
(`not_forall_exists_smoothCKMonogenicOnNhd_univ_printed`).
-/

@[expose] public section

noncomputable section

open Complex Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **[Pen13, Theorem 2, p. 4], as printed, is false**: not every function analytic on all of `ℝᵐ`
(here: given near every point by a convergent multiple power series) has a monogenic extension to
all of `ℝ^{m+1}`; `m = 1` and `g(x₁) = (1 + x₁²)⁻¹` is a counterexample. -/
theorem not_forall_exists_smoothCKMonogenicOnNhd_univ_printed :
    ¬ ∀ (m : ℕ), 1 ≤ m → ∀ g : EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ y, HasMultiPowerSeriesAt g y) →
        ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
          SmoothCKMonogenicOnNhd F univ ∧ ∀ x, F (0, x) = g x := by
  intro h
  let g : EuclideanPoint 1 → EuclideanCliffordAlgebra 1 :=
    fun x => (1 + x 0 ^ 2)⁻¹ • (1 : EuclideanCliffordAlgebra 1)
  have hg : ∀ y, HasMultiPowerSeriesAt g y := fun y => hasMultiPowerSeriesAt_of_analyticAt (by
    simp only [g, map_smul]
    have h0 : AnalyticAt ℝ (fun x : EuclideanPoint 1 => x 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt y
    exact ((analyticAt_const.add (h0.pow 2)).inv
      (ne_of_gt (by positivity : (0 : ℝ) < 1 + y 0 ^ 2))).smul analyticAt_const)
  obtain ⟨F, hF, hF0⟩ := h 1 le_rfl g hg
  have hdiff : ∀ z ∈ (univ : Set ℂ), DifferentiableAt ℝ (ckCoordinates F) (complexToCK z) :=
    fun z _ => (hF _ trivial).1.differentiableAt (by simp)
  have hhol := (smoothCKDirac_eqOn_zero_iff_differentiableOn isOpen_univ hdiff).1
    fun z _ => (hF _ trivial).2
  apply not_exists_differentiableOn_ball_two_eq_inv_one_add_sq
  refine ⟨fun w => cliffordComplexHom (F (complexToCK (I * w))), ?_, fun x _ => ?_⟩
  · exact ((differentiableOn_univ.mp hhol).comp
      ((differentiable_const I).mul differentiable_id)).differentiableOn
  · have hc : complexToCK (I * (x : ℂ)) = ((0 : ℝ), fun _ => x) := by
      rw [complexToCK_apply]
      simp
    simp only [hc, hF0, g, map_smul, map_one]
    rw [Complex.real_smul, mul_one]
    push_cast
    rfl

end CliffordAnalysis
