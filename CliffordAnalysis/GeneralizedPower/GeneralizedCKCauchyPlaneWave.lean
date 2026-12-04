/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKCauchyKernel
public import CliffordAnalysis.CKSmooth.GeneralizedCKPlaneWave
public import CliffordAnalysis.CKSmooth.PlaneWaveCK

/-!
# The plane wave decomposition of the Cauchy kernel

[DDG23, Remark 5.5, p. 16, `k = 1`], after Sommen. For `f` holomorphic on the disc of radius `R`
about a real `t₀`, with real derivatives at `t₀`, the slice extension of the power series of
`f|_ℝ` at `t₀` to the plane wave `x₀ + ⟨x, ω⟩ ω` is `ψ_ω(f(x₀ − i⟨x, ω⟩))`, `ψ_ω(i) = −ω`
(`sliceSeries_holTaylorCoeff_planeWavePoint`), so Theorem 5.2 reads

`∫_{S^{n−1}} ψ_ω(f(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) GCK[f|_ℝ](x₀, x)`
(`integral_planeWave_holomorphic_eq_generalizedCKAnalytic`)

for `|x₀ − t₀| + |x| < R`. For `f(z) = z^{−n}` and the Cauchy kernel, the generalized CK extension
of `sgn(x₀)|x₀|^{−n}` (`GeneralizedPower/GeneralizedCKCauchyKernel.lean`), this is the source's

`x̄/|x|^{n+1} = sgn(x₀)^{n+1}/σ(S^{n−1}) ∫_{S^{n−1}} (x₀ + ⟨x, ω⟩ ω)^{−n} dσ(ω)`
(`integral_planeWave_ckCauchyKernel`),

near every axis point `t₀ ≠ 0`, `ψ_ω(z^{−n})` being the inverse of `(x₀ + ⟨x, ω⟩ ω)ⁿ`
(`planeWaveHom_zpow_neg_mul_pow`). The source's normalizations `1/σ_{m+1}`, `λ_m` are left out.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The real Taylor coefficients `Re f⁽ᵏ⁾(t₀)/k!` of `f : ℂ → ℂ` at a real `t₀`, as scalars of the
Clifford algebra. -/
def holTaylorCoeff (f : ℂ → ℂ) (t₀ : ℝ) (k : ℕ) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ ((k ! : ℝ)⁻¹ * (iteratedDeriv k f t₀).re)

theorem euclideanCliffordCoordinateEquiv_algebraMap (b : ℝ) :
    𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra n) b) = b • 𝔈 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]

/-- The Taylor coefficients of a function holomorphic on the disc of radius `R` satisfy
`∑ₖ |cₖ| rᵏ < ∞` for `r < R`. -/
theorem summable_holTaylorCoeff {f : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) R)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) :
    Summable fun k => ‖𝔈 (holTaylorCoeff (n := n) f t₀ k)‖ * r ^ k := by
  obtain ⟨r', hrr', hr'R⟩ := exists_between hr
  have hr'0 : 0 < r' := hr0.trans_lt hrr'
  lift r' to NNReal using hr'0.le
  have hP := (hf.mono (Metric.closedBall_subset_ball hr'R)).hasFPowerSeriesOnBall
    (by exact_mod_cast hr'0)
  lift r to NNReal using hr0
  have hs := (cauchyPowerSeries f (t₀ : ℂ) r').summable_norm_mul_pow (r := r)
    (lt_of_lt_of_le (by exact_mod_cast hrr') hP.r_le)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.mul_left ‖𝔈 1‖)
  have hfs := hP.factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfs
  have hle : (k ! : ℝ)⁻¹ * ‖iteratedDeriv k f t₀‖ ≤ ‖cauchyPowerSeries f t₀ r' k‖ := by
    rw [← hfs, nsmul_eq_mul, norm_mul, Complex.norm_natCast, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    refine ((cauchyPowerSeries f t₀ r' k).le_opNorm _).trans ?_
    simp
  rw [holTaylorCoeff, euclideanCliffordCoordinateEquiv_algebraMap, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ)⁻¹)]
  have h1 : |(iteratedDeriv k f t₀).re| ≤ ‖iteratedDeriv k f t₀‖ := Complex.abs_re_le_norm _
  have h2 : (k ! : ℝ)⁻¹ * |(iteratedDeriv k f t₀).re| ≤ ‖cauchyPowerSeries f t₀ r' k‖ :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hle
  calc (k ! : ℝ)⁻¹ * |(iteratedDeriv k f t₀).re| * ‖𝔈 1‖ * (r : ℝ) ^ k
      = ‖𝔈 1‖ * ((k ! : ℝ)⁻¹ * |(iteratedDeriv k f t₀).re| * (r : ℝ) ^ k) := by ring
    _ ≤ ‖𝔈 1‖ * (‖cauchyPowerSeries f t₀ r' k‖ * (r : ℝ) ^ k) := by gcongr

/-- A Taylor term with a real derivative: `(k!)⁻¹ (z − t₀)ᵏ f⁽ᵏ⁾(t₀) = (z − t₀)ᵏ cₖ`. -/
theorem taylorTerm_eq_of_im_eq_zero {D : ℂ} (hD : D.im = 0) (k : ℕ) (w : ℂ) :
    (k ! : ℂ)⁻¹ • w ^ k • D = w ^ k * (((k ! : ℝ)⁻¹ * D.re : ℝ) : ℂ) := by
  have hD' : D = (D.re : ℂ) := Complex.ext rfl (by simp [hD])
  rw [smul_eq_mul, smul_eq_mul, hD']
  push_cast
  simp only [Complex.ofReal_re]
  ring

/-- **On the real axis the Taylor series is that of `Re f`**: `Re f(s) • 1 = ∑ₖ (s − t₀)ᵏ cₖ`. -/
theorem re_smul_eq_tsum_holTaylorCoeff {f : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) R)) (hre : ∀ k, (iteratedDeriv k f t₀).im = 0)
    {s : ℝ} (hs : |s - t₀| < R) :
    (f s).re • 𝔈 1 = ∑' k, (s - t₀) ^ k • 𝔈 (holTaylorCoeff (n := n) f t₀ k) := by
  have hz : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hs
  have h := (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hf hz)).smul_const (𝔈 1)
  refine (h.tsum_eq.symm.trans (tsum_congr fun k => ?_))
  rw [Complex.reCLM_apply, taylorTerm_eq_of_im_eq_zero (hre k), ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, holTaylorCoeff,
    euclideanCliffordCoordinateEquiv_algebraMap, smul_smul]

/-- The plane wave `x₀ + ⟨x, ω⟩ ω` is `ψ_ω(x₀ − i⟨x, ω⟩)`. -/
theorem planeWaveHom_planeWave (p : ℝ × EuclideanPoint n) (η : unitSphere n) :
    planeWaveHom η ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) = planeWavePoint p η := by
  rw [planeWaveHom_apply, planeWavePoint]
  simp [spherePoint, sub_eq_add_neg]

/-- **The slice extension of the Taylor series of `f|_ℝ` on the plane waves**: for
`|x₀ − t₀| + |x| < R`, it is `ψ_ω(f(x₀ − i⟨x, ω⟩))`. -/
theorem sliceSeries_holTaylorCoeff_planeWavePoint {f : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) R)) (hre : ∀ k, (iteratedDeriv k f t₀).im = 0)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) (η : unitSphere n) :
    𝔈 (sliceSeries t₀ (holTaylorCoeff f t₀) (planeWavePoint p η)) =
      𝔈 (planeWaveHom η (f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) := by
  set z : ℂ := (p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I
  have hz : z ∈ Metric.ball (t₀ : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ hp)
    have hre : (z - t₀).re = p.1 - t₀ := by simp [z]
    have him : (z - t₀).im = -(p.2 ⬝ᵥ spherePoint η) := by simp [z]
    rw [hre, him, abs_neg]
    linarith [abs_dotProduct_spherePoint_le p.2 η]
  have h := (Complex.hasSum_taylorSeries_on_ball hf hz).mapL (planeWaveHomCLM η)
  rw [planeWaveHomCLM_apply] at h
  rw [sliceSeries, LinearEquiv.apply_symm_apply, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  have hzw : planeWaveHom η z = planeWavePoint p η := planeWaveHom_planeWave p η
  have hc : ∀ b : ℝ, planeWaveHom η (b : ℂ) = algebraMap ℝ _ b := fun b =>
    (planeWaveHom η).commutes b
  rw [planeWaveHomCLM_apply, taylorTerm_eq_of_im_eq_zero (hre k)]
  congr 1
  rw [map_mul, map_pow, map_sub, hzw, hc, hc, holTaylorCoeff]

/-- **The plane wave decomposition of the generalized CK extension of the restriction of a
holomorphic function** [DDG23, Theorem 5.2, pp. 15–16], `n ≥ 1`: for `f` holomorphic on the disc
of radius `R` about `t₀` with real derivatives at `t₀` and `|x₀ − t₀| + |x| < R`,
`∫_{S^{n−1}} ψ_ω(f(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) GCK[Re f|_ℝ](x₀, x)`, in coordinates. -/
theorem integral_planeWave_holomorphic_eq_generalizedCKAnalytic (hn : n ≠ 0) {f : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) R)) (hre : ∀ k, (iteratedDeriv k f t₀).im = 0)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    ∫ η, 𝔈 (planeWaveHom η (f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ • 𝔈 (generalizedCKAnalytic (fun s : ℝ => (f s).re • 𝔈 1)
          p) := by
  have hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (holTaylorCoeff (n := n) f t₀ k)‖ * r ^ k :=
    fun r hr0 hr => summable_holTaylorCoeff hf hr0 hr
  rw [← generalizedCKSeries_eq_generalizedCKAnalytic hn hc
      (fun s hs => re_smul_eq_tsum_holTaylorCoeff hf hre hs) hp,
    ← integral_sliceSeries_planeWave hn t₀ hc hp]
  exact integral_congr_ae (Eventually.of_forall fun η =>
    (sliceSeries_holTaylorCoeff_planeWavePoint hf hre hp η).symm)

/-! ## The Cauchy kernel -/

/-- `ψ_ω(z^{−n})` is the inverse of `ψ_ω(z)ⁿ`; for `z = x₀ − i⟨x, ω⟩` that is `(x₀ + ⟨x, ω⟩ ω)ⁿ`. -/
theorem planeWaveHom_zpow_neg_mul_pow (η : unitSphere n) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    planeWaveHom η (z ^ (-(k : ℤ))) * planeWaveHom η z ^ k = 1 := by
  rw [← map_pow, ← map_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz), map_one]

/-- On the axis near `t₀ ≠ 0`, `t (t²)^{−(n+1)/2} = sgn(t₀)^{n+1} t^{−n}`. -/
theorem mul_sq_rpow_eq_sign_pow_mul_zpow {t₀ s : ℝ} (hs : |s - t₀| < |t₀|) :
    s * (s ^ 2) ^ (-((n : ℝ) + 1) / 2) = (SignType.sign t₀ : ℝ) ^ (n + 1) * s ^ (-(n : ℤ)) := by
  have hrpow : ∀ u : ℝ, 0 < u → (u ^ 2) ^ (-((n : ℝ) + 1) / 2) = (u ^ (n + 1))⁻¹ := by
    intro u hu
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, ← Real.rpow_natCast u (n + 1),
      ← Real.rpow_neg hu.le]
    congr 1
    push_cast
    ring
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · have hs0 : s < 0 := by
      rw [abs_of_neg ht] at hs
      linarith [le_abs_self (s - t₀)]
    have hm : ((-1 : ℝ) ^ (n + 1))⁻¹ = (-1) ^ (n + 1) := by rw [← inv_pow, inv_neg, inv_one]
    rw [sign_neg ht, SignType.coe_neg_one, ← neg_sq s, hrpow (-s) (by linarith), zpow_neg,
      zpow_natCast, neg_pow s (n + 1), mul_inv, hm, pow_succ s n, mul_inv]
    have : s ^ n ≠ 0 := pow_ne_zero _ hs0.ne
    have : s ≠ 0 := hs0.ne
    field_simp
  · simp [ht] at hs
    exact absurd (abs_nonneg _) (not_le.2 hs)
  · have hs0 : 0 < s := by
      rw [abs_of_pos ht] at hs
      linarith [neg_abs_le (s - t₀)]
    rw [sign_pos ht, SignType.coe_one, one_pow, one_mul, hrpow s hs0, zpow_neg, zpow_natCast,
      pow_succ]
    have : s ^ n ≠ 0 := pow_ne_zero _ hs0.ne'
    field_simp

/-- **The plane wave decomposition of the Cauchy kernel** [DDG23, Remark 5.5, p. 16, `k = 1`],
`n ≥ 1`: near every axis point `t₀ ≠ 0`,
`∫_{S^{n−1}} ψ_ω((x₀ − i⟨x, ω⟩)^{−n}) dσ(ω) = sgn(t₀)^{n+1} σ(S^{n−1}) x̄/|x|^{n+1}`, in
coordinates, `ψ_ω((x₀ − i⟨x, ω⟩)^{−n}) = (x₀ + ⟨x, ω⟩ ω)^{−n}`. -/
theorem integral_planeWave_ckCauchyKernel (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, ∀ p ∈ axialDomain n (Metric.ball (t₀, 0) ε),
      ∫ η, 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^ (-(n : ℤ))))
          ∂sphereMeasure n = (SignType.sign t₀ : ℝ) ^ (n + 1) •
        (sphereMeasure n).real univ • 𝔈 (ckCauchyKernel n p) := by
  set e : ℝ := (SignType.sign t₀ : ℝ) ^ (n + 1)
  have he : e * e = 1 := by
    rw [← mul_pow]
    rcases lt_or_gt_of_ne ht₀ with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  set f : ℂ → ℂ := fun z => (e : ℂ) * z ^ (-(n : ℤ))
  have hR : 0 < |t₀| := abs_pos.2 ht₀
  have hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) |t₀|) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs] at hz
      exact lt_irrefl _ hz
    exact ((differentiableAt_zpow.2 (Or.inl hz0)).const_mul _).differentiableWithinAt
  have hiter : ∀ k, deriv^[k] f = fun z => (e : ℂ) * deriv^[k] (fun y : ℂ => y ^ (-(n : ℤ))) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deriv_const_mul_field']
  have hre : ∀ k, (iteratedDeriv k f t₀).im = 0 := by
    intro k
    rw [iteratedDeriv_eq_iterate, hiter]
    dsimp only
    rw [iter_deriv_zpow]
    convert Complex.ofReal_im (e * ((∏ i ∈ Finset.range k, (-(n : ℝ) - i)) * t₀ ^ (-(n : ℤ) - k)))
      using 2
    push_cast
    ring
  obtain ⟨-, ε₁, hε₁, h₁⟩ := eqOn_generalizedCKAnalytic_ckCauchyKernel (n := n) hn ht₀
  refine ⟨min ε₁ (generalizedCKRadius |t₀|), lt_min hε₁ (generalizedCKRadius_pos hR),
      fun p hp => ?_⟩
  have hp₁ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpR := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  have hint := integral_planeWave_holomorphic_eq_generalizedCKAnalytic hn hf hre hpR
  -- the axis values of the kernel are those of `Re f`
  have haxis : (fun s : ℝ => (f s).re • 𝔈 1) =ᶠ[𝓝 p.1]
      fun s => 𝔈 (ckCauchyKernel n (s, 0)) := by
    have hp1 : |p.1 - t₀| < |t₀| :=
      lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpR
    have hopen : IsOpen {s : ℝ | |s - t₀| < |t₀|} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hp1] with s hs
    rw [ckCauchyKernel_axis, mul_sq_rpow_eq_sign_pow_mul_zpow hs]
    simp only [f, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [generalizedCKAnalytic_congr haxis, ← h₁ hp₁] at hint
  have hsmul : ∀ η : unitSphere n,
      𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^ (-(n : ℤ)))) =
        e • 𝔈 (planeWaveHom η (f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) := by
    intro η
    have hc : planeWaveHom η (e : ℂ) = algebraMap ℝ _ e := (planeWaveHom η).commutes e
    simp only [f]
    rw [map_mul, hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      smul_smul, he, one_smul]
  simp_rw [hsmul]
  rw [integral_smul, hint]
