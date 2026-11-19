/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.LieBall.Maximum

/-!
# Homogeneous expansions along complex lines

For `f : ℂ^m → ℂ` with a power series `p` at `0`, the homogeneous polynomial
`z ↦ pₙ(z, …, z)` in coordinates is `taylorPoly p n` (`eval_taylorPoly`,
`isHomogeneous_taylorPoly`).  On a complex line through `0` the restriction `ζ ↦ f(ζz)` has
the power series `∑ₙ ζⁿ pₙ(z, …, z)` (`hasFPowerSeriesAt_slice`), and when the restriction is
holomorphic on a closed disc of radius `R` this series converges on the open disc to `f(ζz)`
(`hasSum_taylorPoly_slice`: the Cauchy power series of the slice is its power series at `0`),
and its coefficients are the Fourier coefficients on the unit circle,
`pₙ(z, …, z) = (2π)⁻¹ ∫₀^{2π} e^{−inθ} f(e^{iθ}z) dθ` (`eval_taylorPoly_eq_integral`,
`cauchyPowerSeries_one_apply`).  These are the homogeneous expansions used for the reproducing
property of the Cauchy–Hua kernel of the Lie ball [BDSVA, §3, p. 3]
(`CliffordAnalysis.Spherical.CauchyHua`).

Mathlib has no theorem that a complex-differentiable function of several variables is analytic
(Osgood, Hartogs), so the power series at `0` is a hypothesis wherever it is used.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology

namespace ClassicalAnalysis

variable {m : ℕ}

/-- The homogeneous polynomial `z ↦ pₙ(z, …, z)` of the `n`-th term of a formal multilinear
series on `ℂ^m`, in coordinates: `∑_{s : Fin n → Fin m} pₙ(e_{s₁}, …, e_{sₙ}) z_{s₁} ⋯ z_{sₙ}`
(`multilinearPoly` of `pₙ`). -/
def taylorPoly (p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ) (n : ℕ) : MvPolynomial (Fin m) ℂ :=
  multilinearPoly (p n)

theorem eval_taylorPoly (p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ) (n : ℕ) (z : Fin m → ℂ) :
    MvPolynomial.eval z (taylorPoly p n) = p n fun _ => z :=
  eval_multilinearPoly (p n) z

theorem isHomogeneous_taylorPoly (p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ) (n : ℕ) :
    (taylorPoly p n).IsHomogeneous n :=
  isHomogeneous_multilinearPoly (p n)

/-- The line `ζ ↦ ζz` through `z`, as a continuous linear map `ℂ → ℂ^m`. -/
def complexLineMap (z : Fin m → ℂ) : ℂ →L[ℂ] Fin m → ℂ :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z

@[simp]
theorem complexLineMap_apply (z : Fin m → ℂ) (ζ : ℂ) : complexLineMap z ζ = ζ • z := by
  simp [complexLineMap]

/-- The restriction of a power series at `0` to the line through `z` has the coefficients
`pₙ(z, …, z)`. -/
theorem hasFPowerSeriesAt_slice {f : (Fin m → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (z : Fin m → ℂ) :
    HasFPowerSeriesAt (fun ζ : ℂ => f (ζ • z))
      (p.compContinuousLinearMap (complexLineMap z)) 0 := by
  have h := (show HasFPowerSeriesAt f p (complexLineMap z 0) by
    rwa [map_zero]).compContinuousLinearMap
  simpa [Function.comp_def] using h

theorem compContinuousLinearMap_complexLineMap_apply (p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ)
    (z : Fin m → ℂ) (n : ℕ) (ζ : ℂ) :
    (p.compContinuousLinearMap (complexLineMap z) n fun _ => ζ) =
      ζ ^ n * MvPolynomial.eval z (taylorPoly p n) := by
  have h : (p.compContinuousLinearMap (complexLineMap z) n fun _ => ζ) = p n fun _ => ζ • z := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
  rw [h, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, eval_taylorPoly]

/-- **The homogeneous expansion along a line**: if `f` has the power series `p` at `0` and
`ζ ↦ f(ζz)` is holomorphic on the closed disc of radius `R`, then
`f(ζz) = ∑ₙ ζⁿ pₙ(z, …, z)` for `|ζ| < R`: the Cauchy power series of the slice is its power
series at `0`. -/
theorem hasSum_taylorPoly_slice {f : (Fin m → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) {z : Fin m → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ (fun ζ : ℂ => f (ζ • z)) (closedBall 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    HasSum (fun n => ζ ^ n * MvPolynomial.eval z (taylorPoly p n)) (f (ζ • z)) := by
  set Rn : NNReal := ⟨R, hR.le⟩
  have hc := hd.hasFPowerSeriesOnBall (R := Rn) (by rw [← NNReal.coe_pos]; exact hR)
  rw [hc.hasFPowerSeriesAt.eq_formalMultilinearSeries (hasFPowerSeriesAt_slice hp z)] at hc
  have hs := hc.hasSum (y := ζ) (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast (show ‖ζ‖₊ < Rn by rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact hζ))
  simp only [zero_add, compContinuousLinearMap_complexLineMap_apply] at hs
  exact hs

/-- The `n`-th coefficient of the Cauchy power series on the unit circle as a Fourier coefficient:
`(2πi)⁻¹ ∮_{|w|=1} w^{−n−1} g(w) dw = (2π)⁻¹ ∫₀^{2π} e^{−inθ} g(e^{iθ}) dθ`. -/
theorem cauchyPowerSeries_one_apply (g : ℂ → ℂ) (n : ℕ) :
    (cauchyPowerSeries g 0 1 n fun _ => 1) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-((n : ℝ) * θ) * I) * g (Complex.exp (θ * I)) := by
  rw [cauchyPowerSeries_apply, circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, sub_zero, smul_eq_mul]
  have he : Complex.exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hpow : (1 / Complex.exp (θ * I)) ^ n = Complex.exp (-((n : ℝ) * θ) * I) := by
    rw [one_div, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast; ring_nf
  rw [hpow]
  field_simp

/-- **The homogeneous terms as Fourier coefficients on circles**: if `f` has the power series
`p` at `0` and `ζ ↦ f(ζz)` is holomorphic on the closed unit disc, then
`pₙ(z, …, z) = (2π)⁻¹ ∫₀^{2π} e^{−inθ} f(e^{iθ}z) dθ`. -/
theorem eval_taylorPoly_eq_integral {f : (Fin m → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0) {z : Fin m → ℂ}
    (hd : DifferentiableOn ℂ (fun ζ : ℂ => f (ζ • z)) (closedBall 0 1)) (n : ℕ) :
    MvPolynomial.eval z (taylorPoly p n) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-((n : ℝ) * θ) * I) * f (Complex.exp (θ * I) • z) := by
  have hc := hd.hasFPowerSeriesOnBall (R := 1) one_pos
  have hq := hc.hasFPowerSeriesAt.eq_formalMultilinearSeries (hasFPowerSeriesAt_slice hp z)
  have h := cauchyPowerSeries_one_apply (fun ζ : ℂ => f (ζ • z)) n
  simp only [NNReal.coe_one] at hq
  rw [hq, compContinuousLinearMap_complexLineMap_apply, one_pow, one_mul] at h
  exact h

end ClassicalAnalysis
