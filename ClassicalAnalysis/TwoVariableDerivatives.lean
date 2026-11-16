/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of functions of two real variables

Clifford-free.  The derivative of `F : ℝ × ℝ → ℝ` written through its two partial derivatives,
`F′(z) = ∂₁F(z) dz₁ + ∂₂F(z) dz₂`, for the kernels `F(|x ∧ ξ|², ⟨x, ξ⟩)` of the Clifford–Fourier
transform (`CliffordAnalysis/Transform/EvenCliffordFourierClosedForms.lean`).

## Main results

* `hasFDerivAt_partials_of_contDiff` — a smooth `F` has the derivative
  `∂₁F(z) · fst + ∂₂F(z) · snd`, the partials taken as `fderiv`;
* `hasFDerivAt_of_eq_snd_mul_fst` — a product `F(q, t) = ψ(t) φ(q)` has the partials
  `ψ(t) φ′(q)` and `ψ′(t) φ(q)`.
-/

@[expose] public section

open scoped ContDiff

namespace ClassicalAnalysis

/-- A smooth `F : ℝ² → ℝ` has the derivative `∂₁F · dz₁ + ∂₂F · dz₂`, its partial derivatives
taken as `fderiv`. -/
theorem hasFDerivAt_partials_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (z : ℝ × ℝ) :
    HasFDerivAt F (fderiv ℝ F z (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fderiv ℝ F z (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  convert ((hF.differentiable (by simp)) z).hasFDerivAt using 1
  ext <;> simp

/-- A product `F(q, t) = ψ(t) φ(q)` is differentiable, with partials `ψ(t) φ′(q)` and
`ψ′(t) φ(q)`. -/
theorem hasFDerivAt_of_eq_snd_mul_fst {F : ℝ × ℝ → ℝ} {φ ψ φ' ψ' : ℝ → ℝ}
    (hF : ∀ z, F z = ψ z.2 * φ z.1) (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hψ : ∀ u, HasDerivAt ψ (ψ' u) u) (z : ℝ × ℝ) :
    HasFDerivAt F ((ψ z.2 * φ' z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ψ' z.2 * φ z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have he : F = fun z : ℝ × ℝ => ψ z.2 * φ z.1 := funext hF
  rw [he]
  have h := ((hψ z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).mul
    ((hφ z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  refine h.congr_fderiv ?_
  ext <;> simp [mul_comm]

end ClassicalAnalysis
