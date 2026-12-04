/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Exponential

/-!
# Normal convergence of series in powers of `p(x, t)`

[BDS82, 15.7.4, Proposition (i), pp. 128–129]. For `f = ∑ cₖ ζᵏ` holomorphic in `|ζ| < ρ` the
series `∑ ψ_u(cₖ) p(x, t)ᵏ` of `CKSmooth/Exponential.lean` converges to `ψ_u(f(ζ))` pointwise in the
region (A), `⟨x, t⟩² + x₀² |t|² < ρ²` (`hasSum_planeWavePoly_pow`). It converges normally there: on
every compact `K` in (A) its terms are bounded by a summable sequence
(`exists_summable_norm_planeWavePoly_pow_le`), so the partial sums converge uniformly on `K`
(`tendstoUniformlyOn_planeWavePoly_pow`). The bound is `‖ψ_u(cₖ ζᵏ)‖ ≤ ‖ψ_u‖ |cₖ| r^k`, `r < ρ` the
maximum of `|ζ|` on `K`, with `∑ |cₖ| rᵏ < ∞` from Cauchy's estimates
(`summable_norm_taylorCoeff_mul_pow`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Taylor coefficients of a function holomorphic on the disc of radius `ρ` about `0` satisfy
`∑ₖ |cₖ| rᵏ < ∞` for `0 ≤ r < ρ`. -/
theorem summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ) :
    Summable fun k : ℕ => ‖(k ! : ℂ)⁻¹ * iteratedDeriv k f 0‖ * r ^ k := by
  obtain ⟨r', hrr', hr'ρ⟩ := exists_between hr
  have hr'0 : 0 < r' := hr0.trans_lt hrr'
  lift r' to NNReal using hr'0.le
  have hP := (hf.mono (Metric.closedBall_subset_ball hr'ρ)).hasFPowerSeriesOnBall
    (by exact_mod_cast hr'0)
  lift r to NNReal using hr0
  have hs := (cauchyPowerSeries f (0 : ℂ) r').summable_norm_mul_pow (r := r)
    (lt_of_lt_of_le (by exact_mod_cast hrr') hP.r_le)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  have hfs := hP.factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfs
  have hle : ‖(k ! : ℂ)⁻¹ * iteratedDeriv k f 0‖ ≤ ‖cauchyPowerSeries f 0 r' k‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, ← hfs, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine ((cauchyPowerSeries f 0 r' k).le_opNorm _).trans ?_
    simp
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Normal convergence on compacts of the region (A)** [BDS82, 15.7.4, Proposition (i),
pp. 128–129]: for `f = ∑ cₖ ζᵏ` holomorphic in `|ζ| < ρ` and `K` compact in
`⟨x, t⟩² + x₀² |t|² < ρ²`, the terms of `∑ ψ_u(cₖ) p(x, t)ᵏ` are bounded on `K` by a summable
sequence, in coordinates. -/
theorem exists_summable_norm_planeWavePoly_pow_le {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {K : Set (ℝ × EuclideanPoint n)}
    (hK : IsCompact K)
    (hKA : ∀ p ∈ K, (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ k, ∀ p ∈ K, ‖euclideanCliffordCoordinateEquiv n
      (planeWaveHom (unitSphereNormalize ht) ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0) *
        planeWavePoly t p ^ k)‖ ≤ M k := by
  set ψ := planeWaveHom (unitSphereNormalize ht)
  set L : ℂ →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ ψ.toLinearMap)
  set ζ : ℝ × EuclideanPoint n → ℂ := fun p =>
    ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
  have hζc : Continuous ζ := continuous_const.mul (planeWaveCoord _).continuous
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, summable_zero, fun _ p hp => absurd hp (Set.notMem_empty p)⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne hζc.norm.continuousOn
  set r := ‖ζ p₀‖
  have hr : r < ρ := norm_norm_mul_planeWaveCoord_lt ht hρ (hKA p₀ hp₀)
  refine ⟨fun k => ‖L‖ * (‖(k ! : ℂ)⁻¹ * iteratedDeriv k f 0‖ * r ^ k),
    (summable_norm_taylorCoeff_mul_pow hf (norm_nonneg _) hr).mul_left _, fun k p hp => ?_⟩
  have he : planeWaveHom (unitSphereNormalize ht) ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0) *
      planeWavePoly t p ^ k = ψ ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0 * ζ p ^ k) := by
    have hp' : planeWavePoly t p = ψ (ζ p) := (planeWaveHom_norm_mul_planeWaveCoord ht p).symm
    show ψ _ * planeWavePoly t p ^ k = _
    rw [hp', ← map_pow, ← map_mul]
  rw [he]
  have hL : euclideanCliffordCoordinateEquiv n (ψ ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0 * ζ p ^ k)) =
      L ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0 * ζ p ^ k) := rfl
  rw [hL]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax hp) k) (norm_nonneg _)

/-- **Uniform convergence on compacts of the region (A)** [BDS82, 15.7.4, Proposition (i),
pp. 128–129]: the partial sums of `∑ ψ_u(cₖ) p(x, t)ᵏ` converge to `ψ_u(f(ζ))` uniformly on every
compact subset of `⟨x, t⟩² + x₀² |t|² < ρ²`, in coordinates. -/
theorem tendstoUniformlyOn_planeWavePoly_pow {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {K : Set (ℝ × EuclideanPoint n)}
    (hK : IsCompact K)
    (hKA : ∀ p ∈ K, (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2) :
    TendstoUniformlyOn (fun N p => ∑ k ∈ Finset.range N, euclideanCliffordCoordinateEquiv n
        (planeWaveHom (unitSphereNormalize ht) ((k ! : ℂ)⁻¹ * iteratedDeriv k f 0) *
          planeWavePoly t p ^ k))
      (fun p => euclideanCliffordCoordinateEquiv n (planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)))) atTop K := by
  obtain ⟨M, hM, hb⟩ := exists_summable_norm_planeWavePoly_pow_le ht hρ hf hK hKA
  refine (tendstoUniformlyOn_tsum_nat hM hb).congr_right fun p hp => ?_
  exact (hasSum_planeWavePoly_pow ht hρ hf (hKA p hp)).tsum_eq

end CliffordAnalysis
