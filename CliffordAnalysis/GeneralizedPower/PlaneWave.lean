/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.CKSmooth.PlaneWaveFunkHecke

/-!
# The generalized power plane-wave integrals on `x₀ = 0`

[DSS92, III.4.3, (4.8)–(4.9), p. 341]. The plane-wave integrals `C_α(P_k)(x) = ∫ ψ_ω((⟨x, ω⟩ + i
x₀)^α) P_k(ω) dσ(ω)` are monogenic off `x₀ = 0` (`smoothCKMonogenicOnNhd_planeWaveIntegral_cpow`,
`GeneralizedPower/PlaneWaveGlobal.lean`). On `x₀ = 0`, for `α > 0`, the Funk–Hecke formula evaluates
them (`sphereIntegral_planeWave_cpow_mul_sphereRestrict`):

`C_α(P_k)(r ξ) = r^α (λ_k(Re t^α) P_k(ξ) − λ_{k+1}(Im t^α) ξ P_k(ξ))`,

the source's `A_{m−1} |x|^α (C_k(α) − S_k(α) ξ) P_k(ξ)`, `Re t^α = |t|^α cos(πα Y(−t))` and
`Im t^α = |t|^α sin(πα Y(−t))` for the principal power, through the homogeneity
`(a z)^c = a^c z^c`, `a > 0` (`ofReal_mul_cpow`), and the Funk–Hecke formula for plane waves
continuous along the real line (`sphereIntegral_planeWave_mul_sphereRestrict_of_continuous`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `(a z)^c = a^c z^c` for `a > 0` real and any complex `z`, `c`. -/
theorem ofReal_mul_cpow {a : ℝ} (ha : 0 < a) (z c : ℂ) :
    ((a : ℂ) * z) ^ c = (a : ℂ) ^ c * z ^ c := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp [zero_cpow hc]
  · have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero ha' hz), cpow_def_of_ne_zero ha', cpow_def_of_ne_zero hz,
      log_ofReal_mul ha hz, ← ofReal_log ha.le, add_mul, Complex.exp_add]

/-- **The generalized power plane-wave integrals on `x₀ = 0`** [DSS92, III.4.3, (4.9), p. 341]: for
`α > 0`, `P_k ∈ M_k` and `x = r ξ`, `r > 0`, `∫ ψ_ω(⟨x, ω⟩^α) P_k(ω) dσ(ω) =
r^α (λ_k(Re t^α) P_k(ξ) − λ_{k+1}(Im t^α) ξ P_k(ξ))`, `t^α` the principal power, the source's
`A_{m−1} |x|^α (C_k(α) − S_k(α) ξ) P_k(ξ)` with `Re t^α = |t|^α cos(πα Y(−t))` and
`Im t^α = |t|^α sin(πα Y(−t))`. -/
theorem sphereIntegral_planeWave_cpow_mul_sphereRestrict {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {r : ℝ} (hr : 0 < r)
    (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (planeWaveCoord ω (0, r • euclideanSpaceEquiv n η) ^ (α : ℂ)) *
          sphereRestrict n M ω) =
      r ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M η -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η)) := by
  have hc : Continuous fun t : ℝ => ((r * t : ℝ) + (0 : ℝ) * I : ℂ) ^ (α : ℂ) := by
    have h := (continuous_ofReal_cpow_const (y := (α : ℂ)) (by simpa using hα)).comp
      (continuous_const.mul continuous_id : Continuous fun t : ℝ => r * t)
    refine h.congr fun t => ?_
    simp
  rw [sphereIntegral_planeWave_mul_sphereRestrict_of_continuous (f := fun z => z ^ (α : ℂ)) hc hM η]
  have hpow : ∀ t : ℝ, ((r * t : ℝ) + (0 : ℝ) * I : ℂ) ^ (α : ℂ) =
      ((r ^ α : ℝ) : ℂ) * (t : ℂ) ^ (α : ℂ) := fun t => by
    rw [ofReal_zero, zero_mul, add_zero, ofReal_mul, ofReal_mul_cpow hr, ofReal_cpow hr.le]
  simp only [hpow, re_ofReal_mul, im_ofReal_mul]
  rw [funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul, smul_sub, smul_smul,
    smul_smul]

end CliffordAnalysis
