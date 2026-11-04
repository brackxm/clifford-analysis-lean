/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HarmonicOscillator


/-!
# The oscillator semigroup in the Bargmann picture

The Segal–Bargmann transform `U` of `ClassicalAnalysis/Gaussian/SegalBargmann.lean` carries the Hermite functions to
the Bargmann functions, `U[hₖ] = 2^{−1/2} zᵏ e^{−z²/4}` (`ClassicalAnalysis/Gaussian/HermiteFunctions.lean`), so the
oscillator semigroup `e^{−tH}` of `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean`, which multiplies `hₖ` by
`e^{−(2k + 1)t}`, becomes a dilation:

* `complexifyLp`, `inner_hermiteLp_complexifyLp`, `segalBargmannC_complexifyLp` — a real `L²` class
  as a complex one, with the same Hermite coefficients and the same transform;
* `hasSum_segalBargmann_hermite` — the Hermite expansion
  `U[F](z) = ∑ₖ ⟪hₖ, F⟫/(√π 2ᵏ k!) · 2^{−1/2} zᵏ e^{−z²/4}` for real `F ∈ L²(ℝ)`;
* `inner_hermiteLpR_oscillatorSemigroup` — `⟪hₖ, e^{−tH} F⟫ = e^{−(2k + 1)t} ⟪hₖ, F⟫`;
* `segalBargmann_oscillatorSemigroup` — **Mehler's formula in the Bargmann picture**:
  `U[e^{−tH} F](z) = e^{−t} e^{−(1 − e^{−4t}) z²/4} U[F](e^{−2t} z)` for `t ≥ 0`.

Classical. Mehler's kernel on `ℝ × ℝ` is not derived from it here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex

namespace ClassicalAnalysis

/-- The complexification of a real `L²` class. -/
def complexifyLp (F : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.memLp F).ofReal (K := ℂ)).toLp _

theorem inner_hermiteLp_complexifyLp (F : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    inner ℂ (hermiteLp k) (complexifyLp F) = ((inner ℝ (hermiteLpR k) F : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [((memLp_hermiteFunction k).ofReal (K := ℂ)).coeFn_toLp,
    ((Lp.memLp F).ofReal (K := ℂ)).coeFn_toLp, (memLp_hermiteFunction k).coeFn_toLp]
    with y h1 h2 h3
  change inner ℂ ((((memLp_hermiteFunction k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y)
    ((((Lp.memLp F).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y) =
    ((inner ℝ (((memLp_hermiteFunction k).toLp _ : ℝ → ℝ) y) ((F : ℝ → ℝ) y) : ℝ) : ℂ)
  rw [h1, h2, h3]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.conj_ofReal, Complex.ofReal_mul]
  rfl

theorem segalBargmannC_complexifyLp (F : Lp ℝ 2 (volume : Measure ℝ)) (z : ℂ) :
    segalBargmannC (complexifyLp F) z = segalBargmann F z := by
  rw [← segalBargmannC_ofReal, segalBargmannC, segalBargmannC]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp F).ofReal (K := ℂ)).coeFn_toLp] with y hy
  change segalBargmannKernel z y * (((Lp.memLp F).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y = _
  rw [hy]
  rfl

/-- **The Hermite expansion of `U[F]`** for real `F ∈ L²(ℝ)`:
`U[F](z) = ∑ₖ ⟪hₖ, F⟫/(√π 2ᵏ k!) · 2^{−1/2} zᵏ e^{−z²/4}`. -/
theorem hasSum_segalBargmann_hermite (F : Lp ℝ 2 (volume : Measure ℝ)) (z : ℂ) :
    HasSum (fun k => ((inner ℝ (hermiteLpR k) F : ℝ) : ℂ) / ((√π * 2 ^ k * k.factorial : ℝ) : ℂ) *
      (((√2)⁻¹ : ℝ) * bargmannMonomial k z)) (segalBargmann F z) := by
  have h := hasSum_segalBargmannC_hermite (complexifyLp F) z
  simp only [inner_hermiteLp_complexifyLp, segalBargmannC_complexifyLp] at h
  exact h

/-- `⟪hₖ, e^{−tH} F⟫ = e^{−(2k + 1)t} ⟪hₖ, F⟫`. -/
theorem inner_hermiteLpR_oscillatorSemigroup {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 (volume : Measure ℝ))
    (k : ℕ) :
    inner ℝ (hermiteLpR k) (oscillatorSemigroup t F) =
      Real.exp (-((2 * k + 1) * t)) * inner ℝ (hermiteLpR k) F := by
  rw [oscillatorSemigroup, ← inner_diagonalCalc_left hermiteLine_isHilbertSum _
    (abs_oscillatorHeatMultiplier_le ht), ← oscillatorSemigroup, oscillatorSemigroup_hermiteLpR ht,
    real_inner_smul_left]

/-- **Mehler's formula in the Bargmann picture**: for real `F ∈ L²(ℝ)` and `t ≥ 0`,
`U[e^{−tH} F](z) = e^{−t} e^{−(1 − e^{−4t}) z²/4} U[F](e^{−2t} z)`. -/
theorem segalBargmann_oscillatorSemigroup {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 (volume : Measure ℝ))
    (z : ℂ) :
    segalBargmann (oscillatorSemigroup t F) z =
      (Real.exp (-t) : ℂ) * cexp (-((1 - Real.exp (-(4 * t))) * z ^ 2) / 4) *
        segalBargmann F (Real.exp (-(2 * t)) * z) := by
  have h1 := hasSum_segalBargmann_hermite (oscillatorSemigroup t F) z
  have h2 := (hasSum_segalBargmann_hermite F (Real.exp (-(2 * t)) * z)).mul_left
    ((Real.exp (-t) : ℂ) * cexp (-((1 - Real.exp (-(4 * t))) * z ^ 2) / 4))
  refine h1.unique (h2.congr_fun fun k => ?_)
  rw [inner_hermiteLpR_oscillatorSemigroup ht, bargmannMonomial, bargmannMonomial]
  have e1 : ((Real.exp (-((2 * k + 1) * t)) : ℝ) : ℂ) =
      (Real.exp (-t) : ℂ) * ((Real.exp (-(2 * t)) : ℝ) : ℂ) ^ k := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; ring
  have e2 : cexp (-((1 - Real.exp (-(4 * t))) * z ^ 2) / 4) *
      cexp (-((Real.exp (-(2 * t)) * z) ^ 2) / 4) = cexp (-(z ^ 2) / 4) := by
    rw [← Complex.exp_add]
    congr 1
    have : ((Real.exp (-(2 * t)) : ℝ) : ℂ) ^ 2 = (Real.exp (-(4 * t)) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [mul_pow, this]
    ring
  rw [Complex.ofReal_mul, e1, ← e2, mul_pow]
  ring

end ClassicalAnalysis
