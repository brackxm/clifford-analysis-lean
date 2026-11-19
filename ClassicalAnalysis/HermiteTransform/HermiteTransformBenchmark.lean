/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Benchmarking the three-dimensional Hermite filter function

[BDeSS03, §9] tests the filter function of the Clifford–Hermite transform of order one in `ℝ³`,
`D_1^σ(x) = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`, on four scalar benchmark signals and computes their
Clifford–Hermite coefficients `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dx`.  This file does it Clifford-free:
the vector variable `x` of `ℝ³ ⊂ ℝ_{0,3}` is a vector of `EuclideanSpace ℝ (Fin 3)`, with
`e_1, e_2, e_3 = EuclideanSpace.single i 1` (`i = 0, 1, 2`: the paper's `p_1, p_2, p_3` are Lean's
`p 0, p 1, p 2`), and the constant `γ_1` is a parameter `γ`.  The Clifford statements are in
`CliffordAnalysis/Spherical/HermiteTransformBenchmarkClifford.lean`.

## Main results

* `erf`, the error function `2/√π ∫_0^x e^{−t²} dt`, odd, with limits `±1` at `±∞`;
* `benchmarkFilter`, `benchmarkCoefficient` and `benchmarkCoefficient_eq`:
  `L_1^σ(p) = 4/(σ³γ_1) ∫ L(x) (x − p)/σ e^{−|x−p|²/σ²} dx`;
* the infinite rod `δ(y)δ(z)`: `infiniteRodCoefficient_eq`, zero on the `x`-axis
  (`infiniteRodCoefficient_eq_zero`), rapidly decreasing as `(p_2, p_3) → ∞` uniformly in `p_1`
  (`tendsto_pow_smul_infiniteRodCoefficient`, `tendsto_infiniteRodCoefficient`);
* the thin plate `δ(z)`: `thinPlateCoefficient_eq`, `thinPlateCoefficient_eq_zero`,
  `tendsto_thinPlateCoefficient`;
* the semi-infinite rod `δ(y)δ(z)Y(x)`: `semiInfiniteRodCoefficient_eq`, the axis values
  `semiInfiniteRodCoefficient_axis` with their maximum at the origin
  (`isMaxOn_semiInfiniteRodCoefficient_axis`, strictly `semiInfiniteRodCoefficient_axis_lt`),
  vanishing as `p_1 → −∞` (`tendsto_semiInfiniteRodCoefficient_atBot`) and perpendicular to the
  `x`-axis as `p_1 → +∞` (`tendsto_semiInfiniteRodCoefficient_sub_atTop`,
  `tendsto_semiInfiniteRodCoefficient_apply_zero_atTop`), uniformly in `(p_2, p_3)`;
* the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)`: `finiteRodCoefficient_eq` as printed, vanishing as
  `p_1 → ±∞` uniformly in `(p_2, p_3)` (`tendsto_finiteRodCoefficient_atTop`, `_atBot`), the axis
  values `finiteRodCoefficient_axis`;
* the printed extrema of the axis values refuted (`not_isMaxOn_isMinOn_finiteRodCoefficient_axis_printed`) and
  corrected: the profile `finiteRodProfile` is odd, strictly decreasing on `[−1, 1]` with no
  extremum there, its critical points are exactly `±(1 + s*)` with `s*` the unique positive root of
  `s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}` (`existsUnique_finiteRodRoot`,
  `deriv_finiteRodProfile_eq_zero_iff`), with global maximum at `−(1 + s*)` and minimum at `1 + s*`
  (`isMaxOn_isMinOn_finiteRodProfile`, `isMaxOn_isMinOn_finiteRodCoefficient_axis`), tending to
  `∓1` as `σ → 0⁺` (`eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile`,
  `eventually_abs_sub_one_lt_of_isMinOn_finiteRodProfile`).

## Reading of the source

The signals are distributions; their coefficient at `p` is their pairing with the Schwartz function
`x ↦ D_1^σ(p − x)`: for `δ(y)δ(z)` the line integral `∫_ℝ D_1^σ(p − t e_1) dt`, for `δ(z)` the plane
integral over `(s, t) ∈ ℝ²` of `D_1^σ(p − s e_1 − t e_2)`, for `δ(y)δ(z)Y(x)` the integral over
`t ∈ (0, ∞)`, for `δ(y)δ(z)χ_{[−1,1]}(x)` over `t ∈ [−1, 1]`.  "Decay to zero for `(p_2, p_3) → ∞`"
is read along `comap (p_2² + p_3²) atTop`, "for `p_3 → ∞`" along `comap |p_3| atTop`, "for
`p_1 → ±∞`, independently of `p_2` and `p_3`" along `comap p_1 atTop/atBot`; these filters make the
limits uniform in the remaining coordinates.  "Perpendicular to the `x`-axis" for `p_1 → +∞` is
read as: `R_1^σ(p)` minus the infinite rod's coefficient `L_1^σ(p)`, which has no `e_1`-component,
tends to `0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set Topology

namespace ClassicalAnalysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞₁" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₂" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The error function `erf x = 2/√π ∫_0^x e^{−t²} dt` of [BDeSS03, §9]. -/
def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2)

/-- `erf' x = 2/√π e^{−x²}`. -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * rexp (-x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => rexp (-t ^ 2) := by fun_prop
  exact ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul _

/-- `erf` is continuous. -/
theorem continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_erf x).continuousAt

/-- `erf` is odd. -/
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h : ∫ t in (0:ℝ)..x, rexp (-(-t) ^ 2) = ∫ t in (-x)..(-0), rexp (-t ^ 2) :=
    intervalIntegral.integral_comp_neg (fun t => rexp (-t ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [erf, erf, intervalIntegral.integral_symm (-x) 0, ← h]; ring

/-- `erf x → 1` as `x → +∞`. -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hi : IntegrableOn (fun t : ℝ => rexp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul (2 / √π)
  have hv : ∫ t in Ioi (0:ℝ), rexp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  rw [hv, show 2 / √π * (√π / 2) = 1 by field_simp] at h
  exact h

/-- `erf x → −1` as `x → −∞`. -/
theorem tendsto_erf_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have h := (tendsto_erf_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [Function.comp, erf_neg]

variable {σ : ℝ}

/-- `t ↦ e^{−(t−c)²/σ²}` is integrable. -/
theorem integrable_exp_neg_sub_sq_div (hσ : 0 < σ) (c : ℝ) :
    Integrable fun t : ℝ => rexp (-(t - c) ^ 2 / σ ^ 2) := by
  have h := (integrable_exp_neg_mul_sq (b := (σ ^ 2)⁻¹) (by positivity)).comp_sub_right c
  have he : (fun t : ℝ => rexp (-(t - c) ^ 2 / σ ^ 2)) =
      fun t => rexp (-(σ ^ 2)⁻¹ * (t - c) ^ 2) := by
    funext t; congr 1; ring
  rw [he]; exact h

/-- `t ↦ (t − c) e^{−(t−c)²/σ²}` is integrable. -/
theorem integrable_sub_mul_exp_neg_sub_sq_div (hσ : 0 < σ) (c : ℝ) :
    Integrable fun t : ℝ => (t - c) * rexp (-(t - c) ^ 2 / σ ^ 2) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := (σ ^ 2)⁻¹) (by positivity)).comp_sub_right c
  have he : (fun t : ℝ => (t - c) * rexp (-(t - c) ^ 2 / σ ^ 2)) =
      fun t => (t - c) * rexp (-(σ ^ 2)⁻¹ * (t - c) ^ 2) := by
    funext t; congr 2; ring
  rw [he]; exact h

/-- `∫ e^{−(t−c)²/σ²} dt = σ√π`. -/
theorem integral_exp_neg_sub_sq_div (hσ : 0 < σ) (c : ℝ) :
    ∫ t, rexp (-(t - c) ^ 2 / σ ^ 2) = σ * √π := by
  have he : (fun t : ℝ => rexp (-(t - c) ^ 2 / σ ^ 2)) =
      fun t => rexp (-(σ ^ 2)⁻¹ * (t - c) ^ 2) := by
    funext t; congr 1; ring
  have h := integral_sub_right_eq_self (μ := volume) (fun t => rexp (-(σ ^ 2)⁻¹ * t ^ 2)) c
  rw [he, h, integral_gaussian, div_inv_eq_mul, Real.sqrt_mul pi_pos.le, Real.sqrt_sq hσ.le]
  ring

/-- `∫ (t − c) e^{−(t−c)²/σ²} dt = 0`. -/
theorem integral_sub_mul_exp_neg_sub_sq_div (c : ℝ) :
    ∫ t, (t - c) * rexp (-(t - c) ^ 2 / σ ^ 2) = 0 := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun t => t * rexp (-t ^ 2 / σ ^ 2)) c
  have h2 := integral_neg_eq_self (fun t => t * rexp (-t ^ 2 / σ ^ 2)) volume
  simp only [neg_sq, neg_mul, integral_neg] at h1 h2
  rw [h1]; linarith

/-- `e^{−(t−c)²/σ²} → 0` as `|t| → ∞`. -/
theorem tendsto_exp_neg_sub_sq_div_cocompact (hσ : 0 < σ) (c : ℝ) :
    Tendsto (fun t : ℝ => rexp (-(t - c) ^ 2 / σ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => ‖t‖ + -‖c‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun t : ℝ => |t - c|) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun t => by
      have := abs_sub_abs_le_abs_sub t c
      simp only [Real.norm_eq_abs]; linarith) h1
  have h3 : Tendsto (fun t : ℝ => (t - c) ^ 2 / σ ^ 2) (cocompact ℝ) atTop := by
    have := ((tendsto_pow_atTop two_ne_zero).comp h2).atTop_div_const (pow_pos hσ 2)
    simpa [Function.comp_def, sq_abs] using this
  have h4 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h3)
  refine h4.congr fun t => ?_
  simp [Function.comp, neg_div]

/-- `∫_a^∞ (t − c) e^{−(t−c)²/σ²} dt = σ²/2 e^{−(a−c)²/σ²}`. -/
theorem integral_Ioi_sub_mul_exp_neg_sub_sq_div (hσ : 0 < σ) (a c : ℝ) :
    ∫ t in Ioi a, (t - c) * rexp (-(t - c) ^ 2 / σ ^ 2) =
      σ ^ 2 / 2 * rexp (-(a - c) ^ 2 / σ ^ 2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -(σ ^ 2 / 2) * rexp (-(t - c) ^ 2 / σ ^ 2))
      ((t - c) * rexp (-(t - c) ^ 2 / σ ^ 2)) t := by
    intro t
    have := ((((hasDerivAt_id' t).sub_const c).fun_pow 2).fun_neg.div_const (σ ^ 2)).exp.const_mul
      (-(σ ^ 2 / 2))
    convert this using 1
    field_simp
    ring
  have hlim : Tendsto (fun t => -(σ ^ 2 / 2) * rexp (-(t - c) ^ 2 / σ ^ 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_sub_sq_div_cocompact hσ c).mono_left
      atTop_le_cocompact).const_mul (-(σ ^ 2 / 2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) (integrable_sub_mul_exp_neg_sub_sq_div hσ c).integrableOn hlim]
  ring

/-- `∫_a^∞ e^{−(t−c)²/σ²} dt = σ√π/2 (1 + erf((c − a)/σ))`. -/
theorem integral_Ioi_exp_neg_sub_sq_div (hσ : 0 < σ) (a c : ℝ) :
    ∫ t in Ioi a, rexp (-(t - c) ^ 2 / σ ^ 2) = σ * √π / 2 * (1 + erf ((c - a) / σ)) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hd : ∀ t, HasDerivAt (fun t => σ * √π / 2 * erf ((t - c) / σ))
      (rexp (-(t - c) ^ 2 / σ ^ 2)) t := by
    intro t
    have := ((hasDerivAt_erf ((t - c) / σ)).comp t
      (((hasDerivAt_id' t).sub_const c).div_const σ)).const_mul (σ * √π / 2)
    convert this using 1
    simp only [Function.comp_def]
    field_simp
  have hlin : Tendsto (fun t : ℝ => (t - c) / σ) atTop atTop := by
    have := (tendsto_atTop_add_const_right _ (-c) tendsto_id).atTop_div_const hσ
    simpa [sub_eq_add_neg] using this
  have hlim : Tendsto (fun t => σ * √π / 2 * erf ((t - c) / σ)) atTop (𝓝 (σ * √π / 2 * 1)) :=
    (tendsto_erf_atTop.comp hlin).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) (integrable_exp_neg_sub_sq_div hσ c).integrableOn hlim,
    show (a - c) / σ = -((c - a) / σ) by ring, erf_neg]
  ring

/-- `|x|² = x₁² + x₂² + x₃²` on `ℝ³`. -/
theorem norm_sq_euclideanSpace_fin_three (x : ℝ³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]

/-- The three-dimensional filter function `D_1^σ(x) = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}` of
[BDeSS03, §9], valued in `ℝ³` (the Clifford vector `x` read as a vector of `ℝ³`), with the
constant `γ_1` a parameter `γ`. -/
def benchmarkFilter (σ γ : ℝ) (x : ℝ³) : ℝ³ :=
  (4 / (σ ^ 3 * γ) * rexp (-‖x‖ ^ 2 / σ ^ 2)) • -(σ⁻¹ • x)

/-- The Clifford–Hermite coefficients `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dx` of a real signal `L` on
`ℝ³` [BDeSS03, §9]. -/
def benchmarkCoefficient (σ γ : ℝ) (L : ℝ³ → ℝ) (p : ℝ³) : ℝ³ :=
  ∫ x, L x • benchmarkFilter σ γ (p - x)

/-- **[BDeSS03, §9]**: `L_1^σ(p) = 4/(σ³γ_1) ∫ L(x) (x − p)/σ e^{−|x−p|²/σ²} dx`. -/
theorem benchmarkCoefficient_eq (σ γ : ℝ) (L : ℝ³ → ℝ) (p : ℝ³) :
    benchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • ∫ x, (L x * rexp (-‖x - p‖ ^ 2 / σ ^ 2)) • (σ⁻¹ • (x - p)) := by
  rw [benchmarkCoefficient, ← integral_smul]
  congr 1; funext x
  rw [benchmarkFilter, norm_sub_rev p x]
  module

/-- `D_1^σ(p − t e_1)` split along `e_1` and `p₂e₂ + p₃e₃`. -/
theorem benchmarkFilter_line (σ γ : ℝ) (p : ℝ³) (t : ℝ) :
    benchmarkFilter σ γ (p - t • 𝐞₁) =
      (4 / (σ ^ 3 * γ) / σ * (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) *
          ((t - p 0) * rexp (-(t - p 0) ^ 2 / σ ^ 2))) • 𝐞₁ +
        (-(4 / (σ ^ 3 * γ) / σ * (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2))) *
          rexp (-(t - p 0) ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  have hn : ‖p - t • 𝐞₁‖ ^ 2 = (t - p 0) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [norm_sq_euclideanSpace_fin_three]; simp; ring
  have he : rexp (-‖p - t • 𝐞₁‖ ^ 2 / σ ^ 2) = rexp (-(t - p 0) ^ 2 / σ ^ 2) *
      (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) := by
    rw [hn, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [benchmarkFilter, he]
  ext i; fin_cases i <;> simp <;> ring

/-- The integral of `t ↦ D_1^σ(p − t e_1)` against a measure on `ℝ`, by components. -/
theorem integral_benchmarkFilter_line (σ γ : ℝ) (p : ℝ³) {μ : Measure ℝ}
    (h₁ : Integrable (fun t => (t - p 0) * rexp (-(t - p 0) ^ 2 / σ ^ 2)) μ)
    (h₂ : Integrable (fun t => rexp (-(t - p 0) ^ 2 / σ ^ 2)) μ) :
    ∫ t, benchmarkFilter σ γ (p - t • 𝐞₁) ∂μ =
      (4 / (σ ^ 3 * γ) / σ * (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) *
          ∫ t, (t - p 0) * rexp (-(t - p 0) ^ 2 / σ ^ 2) ∂μ) • 𝐞₁ +
        (-(4 / (σ ^ 3 * γ) / σ * (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2))) *
          ∫ t, rexp (-(t - p 0) ^ 2 / σ ^ 2) ∂μ) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  simp_rw [benchmarkFilter_line]
  rw [integral_add ((h₁.const_mul _).smul_const _) ((h₂.const_mul _).smul_const _),
    integral_smul_const, integral_smul_const, integral_const_mul, integral_const_mul]

/-- `t ↦ D_1^σ(p − t e_1)` is integrable on `ℝ`. -/
theorem integrable_benchmarkFilter_line (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    Integrable fun t : ℝ => benchmarkFilter σ γ (p - t • 𝐞₁) := by
  simp_rw [benchmarkFilter_line]
  exact (((integrable_sub_mul_exp_neg_sub_sq_div hσ (p 0)).const_mul _).smul_const _).add
    (((integrable_exp_neg_sub_sq_div hσ (p 0)).const_mul _).smul_const _)

/-- The coefficients `L_1^σ(p)` of the infinite rod `L = δ(y)δ(z)` [BDeSS03, §9]: the pairing of
`x ↦ D_1^σ(p − x)` with `δ(y)δ(z)`, the line integral `∫_ℝ D_1^σ(p − t e_1) dt`. -/
def infiniteRodCoefficient (σ γ : ℝ) (p : ℝ³) : ℝ³ :=
  ∫ t : ℝ, benchmarkFilter σ γ (p - t • 𝐞₁)

/-- **[BDeSS03, §9]**: the infinite rod,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)` (Lean indices `p 1, p 2`). -/
theorem infiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    infiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  rw [infiniteRodCoefficient, integral_benchmarkFilter_line σ γ p
    (integrable_sub_mul_exp_neg_sub_sq_div hσ _) (integrable_exp_neg_sub_sq_div hσ _),
    integral_sub_mul_exp_neg_sub_sq_div, integral_exp_neg_sub_sq_div hσ, mul_zero, zero_smul,
    zero_add]
  congr 1
  field_simp

/-- The coefficients of the half-line rod `δ(y)δ(z)Y(x − a)`: `∫_a^∞ D_1^σ(p − t e_1) dt`. -/
def halfRodCoefficient (σ γ a : ℝ) (p : ℝ³) : ℝ³ :=
  ∫ t in Ioi a, benchmarkFilter σ γ (p - t • 𝐞₁)

/-- The coefficients of the half-line rod from `a`. -/
theorem halfRodCoefficient_eq (hσ : 0 < σ) (γ a : ℝ) (p : ℝ³) :
    halfRodCoefficient σ γ a p =
      (2 / (σ ^ 2 * γ) * (rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) *
          rexp (-(a - p 0) ^ 2 / σ ^ 2)) • 𝐞₁ -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf ((p 0 - a) / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  rw [halfRodCoefficient, integral_benchmarkFilter_line σ γ p
    (integrable_sub_mul_exp_neg_sub_sq_div hσ _).integrableOn
    (integrable_exp_neg_sub_sq_div hσ _).integrableOn,
    integral_Ioi_sub_mul_exp_neg_sub_sq_div hσ, integral_Ioi_exp_neg_sub_sq_div hσ,
    sub_eq_add_neg (_ • 𝐞₁), ← neg_smul]
  congr 2
  · field_simp; ring
  · field_simp; ring

/-- `D_1^σ(p − s e_1 − t e_2)` split into products of functions of `s` and of `t`. -/
theorem benchmarkFilter_plane (σ γ : ℝ) (p : ℝ³) (s t : ℝ) :
    benchmarkFilter σ γ (p - (s • 𝐞₁ + t • 𝐞₂)) =
      (4 / (σ ^ 3 * γ) / σ * rexp (-p 2 ^ 2 / σ ^ 2) *
        (((s - p 0) * rexp (-(s - p 0) ^ 2 / σ ^ 2)) * rexp (-(t - p 1) ^ 2 / σ ^ 2))) • 𝐞₁ +
      (4 / (σ ^ 3 * γ) / σ * rexp (-p 2 ^ 2 / σ ^ 2) * (rexp (-(s - p 0) ^ 2 / σ ^ 2) *
        ((t - p 1) * rexp (-(t - p 1) ^ 2 / σ ^ 2)))) • 𝐞₂ +
      (-(4 / (σ ^ 3 * γ) / σ * rexp (-p 2 ^ 2 / σ ^ 2)) * p 2 *
        (rexp (-(s - p 0) ^ 2 / σ ^ 2) * rexp (-(t - p 1) ^ 2 / σ ^ 2))) • 𝐞₃ := by
  have hn : ‖p - (s • 𝐞₁ + t • 𝐞₂)‖ ^ 2 = (s - p 0) ^ 2 + (t - p 1) ^ 2 + p 2 ^ 2 := by
    rw [norm_sq_euclideanSpace_fin_three]; simp; ring
  have he : rexp (-‖p - (s • 𝐞₁ + t • 𝐞₂)‖ ^ 2 / σ ^ 2) =
      rexp (-(s - p 0) ^ 2 / σ ^ 2) * rexp (-(t - p 1) ^ 2 / σ ^ 2) *
        rexp (-p 2 ^ 2 / σ ^ 2) := by
    rw [hn, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [benchmarkFilter, he]
  ext i; fin_cases i <;> simp <;> ring

/-- `(s, t) ↦ D_1^σ(p − s e_1 − t e_2)` is integrable on `ℝ²`. -/
theorem integrable_benchmarkFilter_plane (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    Integrable fun st : ℝ × ℝ => benchmarkFilter σ γ (p - (st.1 • 𝐞₁ + st.2 • 𝐞₂)) := by
  have i0 := integrable_exp_neg_sub_sq_div hσ (p 0)
  have i1 := integrable_exp_neg_sub_sq_div hσ (p 1)
  have j0 := integrable_sub_mul_exp_neg_sub_sq_div hσ (p 0)
  have j1 := integrable_sub_mul_exp_neg_sub_sq_div hσ (p 1)
  rw [Measure.volume_eq_prod]
  simp_rw [benchmarkFilter_plane]
  exact ((((j0.mul_prod i1).const_mul _).smul_const _).add
    (((i0.mul_prod j1).const_mul _).smul_const _)).add
    (((i0.mul_prod i1).const_mul _).smul_const _)

/-- The coefficients `F_1^σ(p)` of the thin plate `F = δ(z)` [BDeSS03, §9]: the plane integral
`∫_{ℝ²} D_1^σ(p − s e_1 − t e_2) ds dt`. -/
def thinPlateCoefficient (σ γ : ℝ) (p : ℝ³) : ℝ³ :=
  ∫ st : ℝ × ℝ, benchmarkFilter σ γ (p - (st.1 • 𝐞₁ + st.2 • 𝐞₂))

/-- **[BDeSS03, §9]**: the thin plate, `F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e_3`. -/
theorem thinPlateCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    thinPlateCoefficient σ γ p = (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • 𝐞₃ := by
  have i0 := integrable_exp_neg_sub_sq_div hσ (p 0)
  have i1 := integrable_exp_neg_sub_sq_div hσ (p 1)
  have j0 := integrable_sub_mul_exp_neg_sub_sq_div hσ (p 0)
  have j1 := integrable_sub_mul_exp_neg_sub_sq_div hσ (p 1)
  rw [thinPlateCoefficient, Measure.volume_eq_prod]
  simp_rw [benchmarkFilter_plane]
  rw [integral_add ?_ (((i0.mul_prod i1).const_mul _).smul_const _),
    integral_add (((j0.mul_prod i1).const_mul _).smul_const _)
      (((i0.mul_prod j1).const_mul _).smul_const _),
    integral_smul_const, integral_smul_const, integral_smul_const, integral_const_mul,
    integral_const_mul, integral_const_mul]
  · have q1 := integral_prod_mul (μ := volume) (ν := volume)
      (fun s : ℝ => (s - p 0) * rexp (-(s - p 0) ^ 2 / σ ^ 2))
      (fun t : ℝ => rexp (-(t - p 1) ^ 2 / σ ^ 2))
    have q2 := integral_prod_mul (μ := volume) (ν := volume)
      (fun s : ℝ => rexp (-(s - p 0) ^ 2 / σ ^ 2))
      (fun t : ℝ => (t - p 1) * rexp (-(t - p 1) ^ 2 / σ ^ 2))
    have q3 := integral_prod_mul (μ := volume) (ν := volume)
      (fun s : ℝ => rexp (-(s - p 0) ^ 2 / σ ^ 2))
      (fun t : ℝ => rexp (-(t - p 1) ^ 2 / σ ^ 2))
    simp only at q1 q2 q3
    rw [q1, q2, q3, integral_sub_mul_exp_neg_sub_sq_div, integral_sub_mul_exp_neg_sub_sq_div,
      integral_exp_neg_sub_sq_div hσ, integral_exp_neg_sub_sq_div hσ]
    simp only [zero_mul, mul_zero, zero_smul, zero_add]
    congr 1
    have : 0 < √π := Real.sqrt_pos.2 pi_pos
    field_simp
    rw [Real.sq_sqrt pi_pos.le]
  · exact (((j0.mul_prod i1).const_mul _).smul_const _).add
      (((i0.mul_prod j1).const_mul _).smul_const _)

/-- The coefficients `R_1^σ(p)` of the semi-infinite rod `R = δ(y)δ(z)Y(x)` [BDeSS03, §9]:
`∫_0^∞ D_1^σ(p − t e_1) dt`. -/
def semiInfiniteRodCoefficient (σ γ : ℝ) (p : ℝ³) : ℝ³ :=
  ∫ t in Ioi (0 : ℝ), benchmarkFilter σ γ (p - t • 𝐞₁)

/-- **[BDeSS03, §9]**: the semi-infinite rod, `R_1^σ(p) = e_1 (2/(σ²γ_1) e^{−|p|²/σ²})
− 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)`. -/
theorem semiInfiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    semiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-‖p‖ ^ 2 / σ ^ 2)) • 𝐞₁ -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  have h := halfRodCoefficient_eq hσ γ 0 p
  rw [halfRodCoefficient] at h
  have he : rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2) * rexp (-(0 - p 0) ^ 2 / σ ^ 2) =
      rexp (-‖p‖ ^ 2 / σ ^ 2) := by
    rw [norm_sq_euclideanSpace_fin_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [semiInfiniteRodCoefficient, h, sub_zero, mul_assoc (2 / (σ ^ 2 * γ)), he]

/-- The coefficients `T_1^σ(p)` of the finite rod `T = δ(y)δ(z)χ_{[−1,1]}(x)` [BDeSS03, §9]:
`∫_{−1}^1 D_1^σ(p − t e_1) dt`. -/
def finiteRodCoefficient (σ γ : ℝ) (p : ℝ³) : ℝ³ :=
  ∫ t in Icc (-1 : ℝ) 1, benchmarkFilter σ γ (p - t • 𝐞₁)

/-- The finite rod as the difference of the half-line rods from `−1` and from `1`. -/
theorem finiteRodCoefficient_eq_sub (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    finiteRodCoefficient σ γ p = halfRodCoefficient σ γ (-1) p - halfRodCoefficient σ γ 1 p := by
  have hi := integrable_benchmarkFilter_line hσ γ p
  rw [finiteRodCoefficient, integral_Icc_eq_integral_Ioc, halfRodCoefficient, halfRodCoefficient,
    ← Ioc_union_Ioi_eq_Ioi (show (-1 : ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn]
  abel

/-- **[BDeSS03, §9]**: the finite rod, `T_1^σ(p) = e_1 2/(σ²γ_1) e^{−(p_2²+p_3²)/σ²}
(e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²}) − (p_2e_2 + p_3e_3) 2√π/(σ³γ_1)
(erf((1+p_1)/σ) − erf((−1+p_1)/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}`, as printed. -/
theorem finiteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    finiteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) • 𝐞₁ -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((-1 + p 0) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  rw [finiteRodCoefficient_eq_sub hσ, halfRodCoefficient_eq hσ, halfRodCoefficient_eq hσ,
    show p 0 - -1 = 1 + p 0 by ring, show p 0 - 1 = -1 + p 0 by ring,
    show (-1 - p 0) ^ 2 = (1 + p 0) ^ 2 by ring,
    show rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) = rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2) by
      rw [← Real.exp_add]; congr 1; ring]
  module

/-- **[BDeSS03, §9]**: on the `x`-axis, `R_1^σ(p_1e_1) = e_1 (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem semiInfiniteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    semiInfiniteRodCoefficient σ γ (t • 𝐞₁) = (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • 𝐞₁ := by
  rw [semiInfiniteRodCoefficient_eq hσ]
  simp [norm_smul, sq_abs]

/-- **[BDeSS03, §9]**: on the `x`-axis,
`T_1^σ(p_1e_1) = e_1 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem finiteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    finiteRodCoefficient σ γ (t • 𝐞₁) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) • 𝐞₁ := by
  rw [finiteRodCoefficient_eq hσ]
  simp

/-- The coefficients of the infinite rod are perpendicular to the `x`-axis. -/
theorem infiniteRodCoefficient_apply_zero (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    infiniteRodCoefficient σ γ p 0 = 0 := by
  rw [infiniteRodCoefficient_eq hσ]; simp

/-- **[BDeSS03, §9]**: the coefficients of the infinite rod vanish at the sampling points on
the `x`-axis. -/
theorem infiniteRodCoefficient_eq_zero (hσ : 0 < σ) (γ : ℝ) {p : ℝ³} (h₁ : p 1 = 0)
    (h₂ : p 2 = 0) : infiniteRodCoefficient σ γ p = 0 := by
  rw [infiniteRodCoefficient_eq hσ, h₁, h₂]; simp

/-- **[BDeSS03, §9]**: the coefficients of the thin plate vanish at the sampling points of the
`(x, y)`-plane. -/
theorem thinPlateCoefficient_eq_zero (hσ : 0 < σ) (γ : ℝ) {p : ℝ³} (h : p 2 = 0) :
    thinPlateCoefficient σ γ p = 0 := by
  rw [thinPlateCoefficient_eq hσ, h]; simp

/-- **[BDeSS03, §9]**, the extreme value at the origin, strictly: on the axis the
`e_1`-coefficient of `R_1^σ` is smaller at every `p_1 ≠ 0` than at the origin (`γ_1 > 0`). -/
theorem semiInfiniteRodCoefficient_axis_lt (hσ : 0 < σ) (hγ : 0 < γ) {t : ℝ} (ht : t ≠ 0) :
    semiInfiniteRodCoefficient σ γ (t • 𝐞₁) 0 <
      semiInfiniteRodCoefficient σ γ ((0 : ℝ) • 𝐞₁) 0 := by
  rw [semiInfiniteRodCoefficient_axis hσ, semiInfiniteRodCoefficient_axis hσ]
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
  have : 0 < t ^ 2 := by positivity
  have : 0 < σ ^ 2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  exact div_neg_of_neg_of_pos (by linarith) this

/-- **[BDeSS03, §9]**: on the axis the `e_1`-coefficient of `R_1^σ` has its maximum at the
origin. -/
theorem isMaxOn_semiInfiniteRodCoefficient_axis (hσ : 0 < σ) (hγ : 0 < γ) :
    IsMaxOn (fun t : ℝ => semiInfiniteRodCoefficient σ γ (t • 𝐞₁) 0) univ 0 := by
  refine isMaxOn_iff.2 fun t _ => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact le_rfl
  · exact (semiInfiniteRodCoefficient_axis_lt hσ hγ ht).le

/-! ### Decay -/

/-- A function dominated in norm by `g ∘ φ` with `g → 0` along `l` tends to `0` along
`comap φ l`. -/
theorem tendsto_comap_nhds_zero_of_norm_le {ι F : Type*} [NormedAddCommGroup F] {f : ι → F}
    {φ : ι → ℝ} {l : Filter ℝ} {g : ℝ → ℝ} (hg : Tendsto g l (𝓝 0))
    (h : ∀ x, ‖f x‖ ≤ g (φ x)) : Tendsto f (comap φ l) (𝓝 0) :=
  squeeze_zero_norm h (hg.comp tendsto_comap)

/-- `√s e^{−s/σ²} ≤ σ` for `s ≥ 0`. -/
theorem sqrt_mul_exp_neg_div_sq_le (hσ : 0 < σ) {s : ℝ} (hs : 0 ≤ s) :
    √s * rexp (-s / σ ^ 2) ≤ σ := by
  set x := √s / σ with hx
  have hs' : √s = σ * x := by rw [hx]; field_simp
  have he : -s / σ ^ 2 = -x ^ 2 := by rw [hx, div_pow, Real.sq_sqrt hs]; ring
  have key : x ≤ rexp (x ^ 2) :=
    (by nlinarith [sq_nonneg (x - 1)] : x ≤ x ^ 2 + 1).trans (add_one_le_exp _)
  rw [hs', he]
  calc σ * x * rexp (-x ^ 2) ≤ σ * rexp (x ^ 2) * rexp (-x ^ 2) := by gcongr
    _ = σ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `|b e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)| = |b| r e^{−r²/σ²}`, `r² = p_2² + p_3²`. -/
theorem norm_smul_perp (σ b : ℝ) (p : ℝ³) :
    ‖(b * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃)‖ =
      |b| * (√(p 1 ^ 2 + p 2 ^ 2) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2)) := by
  have hw : ‖p 1 • 𝐞₂ + p 2 • 𝐞₃‖ = √(p 1 ^ 2 + p 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanSpace_fin_three]; simp
  have he : rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2) =
      rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_smul, hw, mul_assoc, he, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

/-- `|b e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)| ≤ |b| σ`. -/
theorem norm_smul_perp_le (hσ : 0 < σ) (b : ℝ) (p : ℝ³) :
    ‖(b * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃)‖ ≤
      |b| * σ := by
  rw [norm_smul_perp]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_div_sq_le hσ (by positivity)) (abs_nonneg b)

/-- `sⁿ e^{−s/σ²} → 0` as `s → ∞`. -/
theorem tendsto_pow_mul_exp_neg_div_sq (hσ : 0 < σ) (n : ℕ) :
    Tendsto (fun s : ℝ => s ^ n * rexp (-s / σ ^ 2)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_div_const (pow_pos hσ 2))).const_mul ((σ ^ 2) ^ n)
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  have : σ ^ 2 ≠ 0 := by positivity
  simp only [Function.comp, id, div_pow, neg_div]
  field_simp

/-- `√s e^{−s/σ²} → 0` as `s → ∞`. -/
theorem tendsto_sqrt_mul_exp_neg_div_sq (hσ : 0 < σ) :
    Tendsto (fun s : ℝ => √s * rexp (-s / σ ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_
    (by simpa using tendsto_pow_mul_exp_neg_div_sq hσ 1)
  filter_upwards [eventually_ge_atTop 1] with s hs
  have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s)
  have h2 := Real.sqrt_nonneg s
  have : √s ≤ s := by nlinarith
  simpa using mul_le_mul_of_nonneg_right this (Real.exp_pos (-s / σ ^ 2)).le

/-- **[BDeSS03, §9]**, rapid decay of the infinite rod's coefficients:
`(p_2² + p_3²)^k L_1^σ(p) → 0` as `p_2² + p_3² → ∞`, uniformly in `p_1`, for every `k`. -/
theorem tendsto_pow_smul_infiniteRodCoefficient (hσ : 0 < σ) (γ : ℝ) (k : ℕ) :
    Tendsto (fun p : ℝ³ => (p 1 ^ 2 + p 2 ^ 2) ^ k • infiniteRodCoefficient σ γ p)
      (comap (fun p : ℝ³ => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) := by
  have hg := (tendsto_pow_mul_exp_neg_div_sq hσ (k + 1)).const_mul |4 * √π / (σ ^ 3 * γ)|
  rw [mul_zero] at hg
  refine squeeze_zero_norm' ?_ (hg.comp tendsto_comap)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).comap (fun p : ℝ³ => p 1 ^ 2 + p 2 ^ 2)] with p hp
  rw [infiniteRodCoefficient_eq hσ, norm_smul, norm_smul_perp, abs_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  set s := p 1 ^ 2 + p 2 ^ 2
  have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s)
  have h2 := Real.sqrt_nonneg s
  have : √s ≤ s := by nlinarith
  have hE := (Real.exp_pos (-s / σ ^ 2)).le
  have hs0 : 0 ≤ s ^ k := by positivity
  have hA := abs_nonneg (4 * √π / (σ ^ 3 * γ))
  calc s ^ k * (|4 * √π / (σ ^ 3 * γ)| * (√s * rexp (-s / σ ^ 2)))
      ≤ s ^ k * (|4 * √π / (σ ^ 3 * γ)| * (s * rexp (-s / σ ^ 2))) := by gcongr
    _ = |4 * √π / (σ ^ 3 * γ)| * (s ^ (k + 1) * rexp (-s / σ ^ 2)) := by ring

/-- **[BDeSS03, §9]**: `L_1^σ(p) → 0` as `(p_2, p_3) → ∞`, uniformly in `p_1`. -/
theorem tendsto_infiniteRodCoefficient (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (infiniteRodCoefficient σ γ)
      (comap (fun p : ℝ³ => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) := by
  simpa using tendsto_pow_smul_infiniteRodCoefficient hσ γ 0

/-- **[BDeSS03, §9]**: `F_1^σ(p) → 0` as `p_3 → ±∞`, uniformly in `(p_1, p_2)`. -/
theorem tendsto_thinPlateCoefficient (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (thinPlateCoefficient σ γ) (comap (fun p : ℝ³ => |p 2|) atTop) (𝓝 0) := by
  have hg := ((tendsto_sqrt_mul_exp_neg_div_sq hσ).comp
    (tendsto_pow_atTop two_ne_zero)).const_mul |4 * π / (σ ^ 2 * γ)|
  rw [mul_zero] at hg
  refine tendsto_comap_nhds_zero_of_norm_le hg fun p => le_of_eq ?_
  rw [thinPlateCoefficient_eq hσ, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Function.comp_apply, sq_abs, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  ring

/-- `|a e_1| ≤ b` from `|a| ≤ b`. -/
theorem norm_smul_single_zero_le (a b : ℝ) (h : |a| ≤ b) :
    ‖a • 𝐞₁‖ ≤ b := by
  simpa [norm_smul] using h

/-- **[BDeSS03, §9]**: `R_1^σ(p) → 0` as `p_1 → −∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_semiInfiniteRodCoefficient_atBot (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (semiInfiniteRodCoefficient σ γ) (comap (fun p : ℝ³ => p 0) atBot) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => rexp (-(u - 0) ^ 2 / σ ^ 2)) atBot (𝓝 0) :=
    (tendsto_exp_neg_sub_sq_div_cocompact hσ 0).mono_left atBot_le_cocompact
  have h2 : Tendsto (fun u : ℝ => |1 + erf (u / σ)|) atBot (𝓝 0) := by
    have := ((tendsto_erf_atBot.comp (tendsto_id.atBot_div_const hσ)).const_add 1).abs
    simpa using this
  have hg := (h1.const_mul |2 / (σ ^ 2 * γ)|).add
    ((h2.const_mul |2 * √π / (σ ^ 3 * γ)|).mul_const σ)
  simp only [mul_zero, zero_mul, add_zero] at hg
  refine tendsto_comap_nhds_zero_of_norm_le hg fun p => ?_
  rw [semiInfiniteRodCoefficient_eq hσ]
  refine (norm_sub_le _ _).trans (add_le_add (norm_smul_single_zero_le _ _ ?_) ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_
      (sq_nonneg σ))) (abs_nonneg _)
    nlinarith [norm_sq_euclideanSpace_fin_three p, sq_nonneg (p 1), sq_nonneg (p 2)]
  · have := norm_smul_perp_le hσ (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ))) p
    rwa [abs_mul] at this

/-- `R_1^σ(p) − L_1^σ(p)`, the semi-infinite rod minus the infinite rod. -/
theorem semiInfiniteRodCoefficient_sub_infiniteRodCoefficient (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    semiInfiniteRodCoefficient σ γ p - infiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-‖p‖ ^ 2 / σ ^ 2)) • 𝐞₁ +
        (2 * √π / (σ ^ 3 * γ) * (1 - erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • 𝐞₂ + p 2 • 𝐞₃) := by
  rw [semiInfiniteRodCoefficient_eq hσ, infiniteRodCoefficient_eq hσ]
  module

/-- **[BDeSS03, §9]**, perpendicular for `p_1 → +∞`: `R_1^σ(p)` approaches the coefficient
`L_1^σ(p)` of the infinite rod, perpendicular to the `x`-axis, uniformly in `(p_2, p_3)`. -/
theorem tendsto_semiInfiniteRodCoefficient_sub_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => semiInfiniteRodCoefficient σ γ p - infiniteRodCoefficient σ γ p)
      (comap (fun p : ℝ³ => p 0) atTop) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => rexp (-(u - 0) ^ 2 / σ ^ 2)) atTop (𝓝 0) :=
    (tendsto_exp_neg_sub_sq_div_cocompact hσ 0).mono_left atTop_le_cocompact
  have h2 : Tendsto (fun u : ℝ => |1 - erf (u / σ)|) atTop (𝓝 0) := by
    have := ((tendsto_erf_atTop.comp (tendsto_id.atTop_div_const hσ)).const_sub 1).abs
    simpa using this
  have hg := (h1.const_mul |2 / (σ ^ 2 * γ)|).add
    ((h2.const_mul |2 * √π / (σ ^ 3 * γ)|).mul_const σ)
  simp only [mul_zero, zero_mul, add_zero] at hg
  refine tendsto_comap_nhds_zero_of_norm_le hg fun p => ?_
  rw [semiInfiniteRodCoefficient_sub_infiniteRodCoefficient hσ]
  refine (norm_add_le _ _).trans (add_le_add (norm_smul_single_zero_le _ _ ?_) ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_
      (sq_nonneg σ))) (abs_nonneg _)
    nlinarith [norm_sq_euclideanSpace_fin_three p, sq_nonneg (p 1), sq_nonneg (p 2)]
  · have := norm_smul_perp_le hσ (2 * √π / (σ ^ 3 * γ) * (1 - erf (p 0 / σ))) p
    rwa [abs_mul] at this

/-- **[BDeSS03, §9]**: the `e_1`-component of `R_1^σ(p)` tends to `0` as `p_1 → +∞`, uniformly
in `(p_2, p_3)`. -/
theorem tendsto_semiInfiniteRodCoefficient_apply_zero_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => semiInfiniteRodCoefficient σ γ p 0)
      (comap (fun p : ℝ³ => p 0) atTop) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => rexp (-(u - 0) ^ 2 / σ ^ 2)) atTop (𝓝 0) :=
    (tendsto_exp_neg_sub_sq_div_cocompact hσ 0).mono_left atTop_le_cocompact
  have hg := h1.const_mul |2 / (σ ^ 2 * γ)|
  rw [mul_zero] at hg
  refine tendsto_comap_nhds_zero_of_norm_le hg fun p => ?_
  rw [semiInfiniteRodCoefficient_eq hσ]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul]
  simp only [Fin.isValue, ite_true, mul_one, Fin.reduceEq, ite_false, mul_zero, add_zero, sub_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_
    (sq_nonneg σ))) (abs_nonneg _)
  nlinarith [norm_sq_euclideanSpace_fin_three p, sq_nonneg (p 1), sq_nonneg (p 2)]

/-- A bound for `|T_1^σ(p)|` by a function of `p_1`. -/
theorem finiteRodCoefficient_norm_le (hσ : 0 < σ) (γ : ℝ) (p : ℝ³) :
    ‖finiteRodCoefficient σ γ p‖ ≤
      |2 / (σ ^ 2 * γ)| * |rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2)| +
        |2 * √π / (σ ^ 3 * γ)| * |erf ((1 + p 0) / σ) - erf ((-1 + p 0) / σ)| * σ := by
  rw [finiteRodCoefficient_eq hσ]
  refine (norm_sub_le _ _).trans (add_le_add (norm_smul_single_zero_le _ _ ?_) ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hq : -(p 1 ^ 2 + p 2 ^ 2) ≤ 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have : rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hq (sq_nonneg σ))
    have h0 := abs_nonneg (2 / (σ ^ 2 * γ))
    have h1 := abs_nonneg (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))
    calc |2 / (σ ^ 2 * γ)| * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          |rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2)|
        ≤ |2 / (σ ^ 2 * γ)| * 1 *
          |rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2)| := by gcongr
      _ = _ := by ring
  · have := norm_smul_perp_le hσ (2 * √π / (σ ^ 3 * γ) *
      (erf ((1 + p 0) / σ) - erf ((-1 + p 0) / σ))) p
    rwa [abs_mul] at this

/-- **[BDeSS03, §9]**: `T_1^σ(p) → 0` as `p_1 → +∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_finiteRodCoefficient_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (finiteRodCoefficient σ γ) (comap (fun p : ℝ³ => p 0) atTop) (𝓝 0) := by
  have e1 : Tendsto (fun u : ℝ => rexp (-(1 + u) ^ 2 / σ ^ 2)) atTop (𝓝 0) :=
    ((tendsto_exp_neg_sub_sq_div_cocompact hσ (-1)).mono_left atTop_le_cocompact).congr
      fun u => by rw [show u - -1 = 1 + u by ring]
  have e2 : Tendsto (fun u : ℝ => rexp (-(1 - u) ^ 2 / σ ^ 2)) atTop (𝓝 0) :=
    ((tendsto_exp_neg_sub_sq_div_cocompact hσ 1).mono_left atTop_le_cocompact).congr
      fun u => by rw [show (u - 1) ^ 2 = (1 - u) ^ 2 by ring]
  have r1 : Tendsto (fun u : ℝ => erf ((1 + u) / σ)) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp ((tendsto_atTop_add_const_left _ 1 tendsto_id).atTop_div_const hσ)
  have r2 : Tendsto (fun u : ℝ => erf ((-1 + u) / σ)) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp ((tendsto_atTop_add_const_left _ (-1) tendsto_id).atTop_div_const hσ)
  have hg := (((e1.sub e2).abs).const_mul |2 / (σ ^ 2 * γ)|).add
    ((((r1.sub r2).abs).const_mul |2 * √π / (σ ^ 3 * γ)|).mul_const σ)
  simp only [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at hg
  exact tendsto_comap_nhds_zero_of_norm_le hg (finiteRodCoefficient_norm_le hσ γ)

/-- **[BDeSS03, §9]**: `T_1^σ(p) → 0` as `p_1 → −∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_finiteRodCoefficient_atBot (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (finiteRodCoefficient σ γ) (comap (fun p : ℝ³ => p 0) atBot) (𝓝 0) := by
  have e1 : Tendsto (fun u : ℝ => rexp (-(1 + u) ^ 2 / σ ^ 2)) atBot (𝓝 0) :=
    ((tendsto_exp_neg_sub_sq_div_cocompact hσ (-1)).mono_left atBot_le_cocompact).congr
      fun u => by rw [show u - -1 = 1 + u by ring]
  have e2 : Tendsto (fun u : ℝ => rexp (-(1 - u) ^ 2 / σ ^ 2)) atBot (𝓝 0) :=
    ((tendsto_exp_neg_sub_sq_div_cocompact hσ 1).mono_left atBot_le_cocompact).congr
      fun u => by rw [show (u - 1) ^ 2 = (1 - u) ^ 2 by ring]
  have r1 : Tendsto (fun u : ℝ => erf ((1 + u) / σ)) atBot (𝓝 (-1)) :=
    tendsto_erf_atBot.comp ((tendsto_atBot_add_const_left _ 1 tendsto_id).atBot_div_const hσ)
  have r2 : Tendsto (fun u : ℝ => erf ((-1 + u) / σ)) atBot (𝓝 (-1)) :=
    tendsto_erf_atBot.comp ((tendsto_atBot_add_const_left _ (-1) tendsto_id).atBot_div_const hσ)
  have hg := (((e1.sub e2).abs).const_mul |2 / (σ ^ 2 * γ)|).add
    ((((r1.sub r2).abs).const_mul |2 * √π / (σ ^ 3 * γ)|).mul_const σ)
  simp only [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at hg
  exact tendsto_comap_nhds_zero_of_norm_le hg (finiteRodCoefficient_norm_le hσ γ)

/-- The profile `f(p) = e^{−(1+p)²/σ²} − e^{−(1−p)²/σ²}` of the finite rod's coefficients on
the `x`-axis: `T_1^σ(p e_1) = e_1 2/(σ²γ_1) f(p)`. -/
def finiteRodProfile (σ p : ℝ) : ℝ :=
  rexp (-(1 + p) ^ 2 / σ ^ 2) - rexp (-(1 - p) ^ 2 / σ ^ 2)

/-- The `e_1`-coefficient of `T_1^σ(t e_1)` is `2/(σ²γ_1) f(t)`. -/
theorem finiteRodCoefficient_axis_apply_zero (hσ : 0 < σ) (γ t : ℝ) :
    finiteRodCoefficient σ γ (t • 𝐞₁) 0 = 2 / (σ ^ 2 * γ) * finiteRodProfile σ t := by
  rw [finiteRodCoefficient_axis hσ]; simp [finiteRodProfile]

/-- `f` is odd. -/
theorem finiteRodProfile_neg (σ p : ℝ) : finiteRodProfile σ (-p) = -finiteRodProfile σ p := by
  simp only [finiteRodProfile]
  rw [show 1 + -p = 1 - p by ring, show 1 - -p = 1 + p by ring]; ring

/-- `f(−1) = 1 − e^{−4/σ²} > 0`. -/
theorem finiteRodProfile_neg_one_pos (hσ : 0 < σ) : 0 < finiteRodProfile σ (-1) := by
  simp only [finiteRodProfile]
  rw [show (1 + -1 : ℝ) = 0 by norm_num, show (1 - -1 : ℝ) = 2 by norm_num]
  have : rexp (-(2 : ℝ) ^ 2 / σ ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (pow_pos hσ 2))
  simpa using this

/-- `f(p) < 0` for `p > 0`. -/
theorem finiteRodProfile_neg_of_pos (hσ : 0 < σ) {p : ℝ} (hp : 0 < p) :
    finiteRodProfile σ p < 0 :=
  sub_neg.2 (Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by nlinarith) (pow_pos hσ 2)))

/-- `f(p) > 0` for `p < 0`. -/
theorem finiteRodProfile_pos_of_neg (hσ : 0 < σ) {p : ℝ} (hp : p < 0) :
    0 < finiteRodProfile σ p := by
  have := finiteRodProfile_neg_of_pos hσ (neg_pos.2 hp)
  rw [finiteRodProfile_neg] at this; linarith

/-- `f` is continuous. -/
theorem continuous_finiteRodProfile (σ : ℝ) : Continuous (finiteRodProfile σ) := by
  unfold finiteRodProfile; fun_prop

/-- `f'(p) = −2/σ² ((1+p) e^{−(1+p)²/σ²} + (1−p) e^{−(1−p)²/σ²})`. -/
theorem hasDerivAt_finiteRodProfile (σ p : ℝ) :
    HasDerivAt (finiteRodProfile σ) (-(2 / σ ^ 2) * ((1 + p) * rexp (-(1 + p) ^ 2 / σ ^ 2) +
      (1 - p) * rexp (-(1 - p) ^ 2 / σ ^ 2))) p := by
  have h1 := ((((hasDerivAt_id' p).const_add 1).fun_pow 2).fun_neg.div_const (σ ^ 2)).exp
  have h2 := ((((hasDerivAt_id' p).const_sub 1).fun_pow 2).fun_neg.div_const (σ ^ 2)).exp
  convert h1.sub h2 using 1
  · rfl
  · ring

/-- `f' < 0` on `[−1, 1]`. -/
theorem finiteRodProfile_deriv_neg (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    -(2 / σ ^ 2) * ((1 + p) * rexp (-(1 + p) ^ 2 / σ ^ 2) +
      (1 - p) * rexp (-(1 - p) ^ 2 / σ ^ 2)) < 0 := by
  have e1 := Real.exp_pos (-(1 + p) ^ 2 / σ ^ 2)
  have e2 := Real.exp_pos (-(1 - p) ^ 2 / σ ^ 2)
  have hb : 0 < (1 + p) * rexp (-(1 + p) ^ 2 / σ ^ 2) + (1 - p) * rexp (-(1 - p) ^ 2 / σ ^ 2) := by
    rcases le_total p 0 with h | h
    · nlinarith [hp.1, mul_nonneg (by linarith [hp.1] : (0:ℝ) ≤ 1 + p) e1.le]
    · nlinarith [hp.2, mul_nonneg (by linarith [hp.2] : (0:ℝ) ≤ 1 - p) e2.le]
  have : 0 < 2 / σ ^ 2 := by positivity
  nlinarith

/-- `f` is strictly decreasing on `[−1, 1]`. -/
theorem strictAntiOn_finiteRodProfile (hσ : 0 < σ) :
    StrictAntiOn (finiteRodProfile σ) (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_finiteRodProfile σ).continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_finiteRodProfile σ x).deriv]
  exact finiteRodProfile_deriv_neg hσ (Ioo_subset_Icc_self hx)

/-- `f` has no local extremum in `[−1, 1]`; in particular none at the end points `±1`. -/
theorem not_isLocalExtr_finiteRodProfile (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    ¬ IsLocalExtr (finiteRodProfile σ) p := fun h =>
  (finiteRodProfile_deriv_neg hσ hp).ne (h.hasDerivAt_eq_zero (hasDerivAt_finiteRodProfile σ p))

/-- The equation of the critical points. -/
theorem finiteRodProfile_deriv_eq_zero_iff (hσ : 0 < σ) (p : ℝ) :
    -(2 / σ ^ 2) * ((1 + p) * rexp (-(1 + p) ^ 2 / σ ^ 2) +
      (1 - p) * rexp (-(1 - p) ^ 2 / σ ^ 2)) = 0 ↔
      ∃ s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) ∧
        (p = 1 + s ∨ p = -(1 + s)) := by
  have hc : -(2 / σ ^ 2) ≠ 0 := by
    have : 0 < 2 / σ ^ 2 := by positivity
    linarith
  rw [mul_eq_zero, or_iff_right hc]
  constructor
  · intro h
    rcases lt_or_ge 1 p with h1 | h1
    · refine ⟨p - 1, by linarith, ?_, Or.inl (by ring)⟩
      rw [show 2 + (p - 1) = 1 + p by ring, show (p - 1) ^ 2 = (1 - p) ^ 2 by ring]
      linarith
    rcases lt_or_ge p (-1) with h2 | h2
    · refine ⟨-1 - p, by linarith, ?_, Or.inr (by ring)⟩
      rw [show 2 + (-1 - p) = 1 - p by ring, show (-1 - p) ^ 2 = (1 + p) ^ 2 by ring]
      linarith
    · exact absurd h (finiteRodProfile_deriv_neg hσ ⟨h2, h1⟩ |>.ne |> fun h' h'' =>
        h' (by rw [h'', mul_zero]))
  · rintro ⟨s, -, hs, rfl | rfl⟩
    · rw [show 1 + (1 + s) = 2 + s by ring, show (1 - (1 + s)) ^ 2 = s ^ 2 by ring]
      linarith
    · rw [show 1 - -(1 + s) = 2 + s by ring, show (1 + -(1 + s)) ^ 2 = s ^ 2 by ring]
      linarith

/-- `s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}` iff `s = (2+s) e^{−4(1+s)/σ²}`. -/
theorem finiteRodRoot_iff (σ : ℝ) {s : ℝ} :
    s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) ↔
      s = (2 + s) * rexp (-4 * (1 + s) / σ ^ 2) := by
  have he : rexp (-(2 + s) ^ 2 / σ ^ 2) = rexp (-4 * (1 + s) / σ ^ 2) * rexp (-s ^ 2 / σ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, ← mul_assoc]
  exact mul_left_inj' (Real.exp_pos _).ne'

/-- `s ↦ s − (2+s) e^{−4(1+s)/σ²}` is strictly increasing on `[0, ∞)`. -/
theorem finiteRodRoot_strictMonoOn (hσ : 0 < σ) :
    StrictMonoOn (fun s : ℝ => s - (2 + s) * rexp (-4 * (1 + s) / σ ^ 2)) (Ici 0) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  have hE : rexp (-4 * (1 + t) / σ ^ 2) < rexp (-4 * (1 + s) / σ ^ 2) :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith) (pow_pos hσ 2))
  have hE1 : rexp (-4 * (1 + s) / σ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg σ))
  have hEt := Real.exp_pos (-4 * (1 + t) / σ ^ 2)
  simp only
  nlinarith [mul_lt_mul_of_pos_left hE (by linarith : (0 : ℝ) < 2 + t)]

/-- The equation `s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}` has exactly one positive root `s*`. -/
theorem existsUnique_finiteRodRoot (hσ : 0 < σ) :
    ∃! s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) := by
  set ψ := fun s : ℝ => s - (2 + s) * rexp (-4 * (1 + s) / σ ^ 2) with hψ
  have hψc : Continuous ψ := by rw [hψ]; fun_prop
  have h0 : ψ 0 < 0 := by
    simp only [hψ]; have := Real.exp_pos (-4 * (1 + 0) / σ ^ 2); linarith
  have hS : 0 < ψ (σ ^ 2) := by
    simp only [hψ]
    have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
    set x := 4 * (1 + σ ^ 2) / σ ^ 2 with hx
    have hxσ : σ ^ 2 * x = 4 + 4 * σ ^ 2 := by rw [hx]; field_simp
    have hneg : -4 * (1 + σ ^ 2) / σ ^ 2 = -x := by rw [hx]; ring
    rw [hneg]
    have h1 := Real.add_one_le_exp x
    have h2 : rexp (-x) * rexp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := Real.exp_pos (-x)
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ2.le h3.le)]
  obtain ⟨s, ⟨hs0, -⟩, hs⟩ := intermediate_value_Ioo (pow_pos hσ 2).le hψc.continuousOn ⟨h0, hS⟩
  refine ⟨s, ⟨hs0, (finiteRodRoot_iff σ).2 ?_⟩, ?_⟩
  · simp only [hψ] at hs; linarith
  · rintro t ⟨ht0, ht⟩
    have ht' : ψ t = 0 := by simp only [hψ]; linarith [(finiteRodRoot_iff σ).1 ht]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (finiteRodRoot_strictMonoOn hσ (mem_Ici.2 ht0.le) (mem_Ici.2 hs0.le) h).ne
        (ht'.trans hs.symm)
    · exact (finiteRodRoot_strictMonoOn hσ (mem_Ici.2 hs0.le) (mem_Ici.2 ht0.le) h).ne
        (hs.trans ht'.symm)

/-- `f(p) → 0` as `|p| → ∞`. -/
theorem tendsto_finiteRodProfile_cocompact (hσ : 0 < σ) :
    Tendsto (finiteRodProfile σ) (cocompact ℝ) (𝓝 0) := by
  have e1 : Tendsto (fun u : ℝ => rexp (-(1 + u) ^ 2 / σ ^ 2)) (cocompact ℝ) (𝓝 0) :=
    (tendsto_exp_neg_sub_sq_div_cocompact hσ (-1)).congr
      fun u => by rw [show u - -1 = 1 + u by ring]
  have e2 : Tendsto (fun u : ℝ => rexp (-(1 - u) ^ 2 / σ ^ 2)) (cocompact ℝ) (𝓝 0) :=
    (tendsto_exp_neg_sub_sq_div_cocompact hσ 1).congr
      fun u => by rw [show (u - 1) ^ 2 = (1 - u) ^ 2 by ring]
  have := e1.sub e2
  rw [sub_zero] at this
  exact this

/-- `f` attains a global maximum. -/
theorem exists_isMaxOn_finiteRodProfile (hσ : 0 < σ) :
    ∃ q, IsMaxOn (finiteRodProfile σ) univ q := by
  have hev : ∀ᶠ x in cocompact ℝ, finiteRodProfile σ x ≤ finiteRodProfile σ (-1) :=
    ((tendsto_order.1 (tendsto_finiteRodProfile_cocompact hσ)).2 _
      (finiteRodProfile_neg_one_pos hσ)).mono fun _ h => h.le
  obtain ⟨q, hq⟩ := (continuous_finiteRodProfile σ).exists_forall_ge' (-1) hev
  exact ⟨q, isMaxOn_univ_iff.2 hq⟩

/-- Every global maximum point of `f` is `−(1 + s)` with `s > 0` a root: it lies left of `−1`. -/
theorem isMaxOn_finiteRodProfile_imp (hσ : 0 < σ) {q : ℝ}
    (hq : IsMaxOn (finiteRodProfile σ) univ q) :
    ∃ s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) ∧
      q = -(1 + s) := by
  have hle : finiteRodProfile σ (-1) ≤ finiteRodProfile σ q := isMaxOn_univ_iff.1 hq (-1)
  have hpos := finiteRodProfile_neg_one_pos hσ
  have hq0 : q < 0 := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · linarith [finiteRodProfile_neg_of_pos hσ h]
    · subst h; simp [finiteRodProfile] at hle hpos; linarith
  have hq1 : q < -1 := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · linarith [strictAntiOn_finiteRodProfile hσ ⟨le_rfl, by norm_num⟩ ⟨h.le, by linarith⟩ h]
    · subst h
      exact not_isLocalExtr_finiteRodProfile hσ ⟨le_rfl, by norm_num⟩
        (Or.inr (hq.isLocalMax univ_mem))
  have hd := (hq.isLocalMax univ_mem).hasDerivAt_eq_zero (hasDerivAt_finiteRodProfile σ q)
  obtain ⟨s, hs0, hs, h | h⟩ := (finiteRodProfile_deriv_eq_zero_iff hσ q).1 hd
  · linarith
  · exact ⟨s, hs0, hs, h⟩

/-- **Corrected [BDeSS03, §9]**: `f` has its global maximum at `−(1 + s*)` and its global
minimum at `1 + s*`, `s*` the positive root of `s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}`. -/
theorem isMaxOn_isMinOn_finiteRodProfile (hσ : 0 < σ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (finiteRodProfile σ) univ (-(1 + s)) ∧ IsMinOn (finiteRodProfile σ) univ (1 + s) := by
  obtain ⟨q, hq⟩ := exists_isMaxOn_finiteRodProfile hσ
  obtain ⟨t, ht0, ht, rfl⟩ := isMaxOn_finiteRodProfile_imp hσ hq
  obtain rfl : t = s := (existsUnique_finiteRodRoot hσ).unique ⟨ht0, ht⟩ ⟨hs0, hs⟩
  refine ⟨hq, isMinOn_univ_iff.2 fun y => ?_⟩
  have := isMaxOn_univ_iff.1 hq (-y)
  rw [finiteRodProfile_neg, finiteRodProfile_neg] at this
  linarith

/-- The critical points of `f` are exactly `±(1 + s*)`. -/
theorem deriv_finiteRodProfile_eq_zero_iff (hσ : 0 < σ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) (p : ℝ) :
    deriv (finiteRodProfile σ) p = 0 ↔ p = 1 + s ∨ p = -(1 + s) := by
  rw [(hasDerivAt_finiteRodProfile σ p).deriv, finiteRodProfile_deriv_eq_zero_iff hσ]
  constructor
  · rintro ⟨t, ht0, ht, h⟩
    obtain rfl := (existsUnique_finiteRodRoot hσ).unique ⟨ht0, ht⟩ ⟨hs0, hs⟩
    exact h
  · exact fun h => ⟨s, hs0, hs, h⟩

/-- `s* ≤ 2e^{−4/σ²}/(1 − e^{−4/σ²})`. -/
theorem finiteRodRoot_le (hσ : 0 < σ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    s ≤ 2 * rexp (-4 / σ ^ 2) / (1 - rexp (-4 / σ ^ 2)) := by
  have h := (finiteRodRoot_iff σ).1 hs
  have hY : rexp (-4 * (1 + s) / σ ^ 2) ≤ rexp (-4 / σ ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ))
  have hε : rexp (-4 / σ ^ 2) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) (pow_pos hσ 2))
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ 2 + s)]

/-- The minimum points of `f` are the negatives of its maximum points. -/
theorem isMinOn_finiteRodProfile_iff {σ q : ℝ} :
    IsMinOn (finiteRodProfile σ) univ q ↔ IsMaxOn (finiteRodProfile σ) univ (-q) := by
  rw [isMinOn_univ_iff, isMaxOn_univ_iff]
  constructor
  · intro h y
    have := h (-y)
    rw [finiteRodProfile_neg] at this ⊢; linarith
  · intro h y
    have := h (-y)
    rw [finiteRodProfile_neg, finiteRodProfile_neg] at this; linarith

/-- The maximum point of `f` tends to `−1` as `σ → 0⁺`. -/
theorem eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMaxOn (finiteRodProfile σ) univ q → |q + 1| < ε := by
  have h4 : Tendsto (fun σ : ℝ => -4 / σ ^ 2) (𝓝[>] 0) atBot := by
    have := ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun σ => ?_
    simp only [Function.comp, inv_pow]
    ring
  have he := Real.tendsto_exp_atBot.comp h4
  have hg : Tendsto (fun σ : ℝ => 2 * rexp (-4 / σ ^ 2) / (1 - rexp (-4 / σ ^ 2))) (𝓝[>] 0)
      (𝓝 0) := by
    have := (he.const_mul 2).div (tendsto_const_nhds (x := (1 : ℝ)) |>.sub he) (by norm_num)
    rw [mul_zero, sub_zero, zero_div] at this
    exact this
  filter_upwards [(tendsto_order.1 hg).2 ε hε, self_mem_nhdsWithin] with σ hσε hσ q hq
  obtain ⟨s, hs0, hs, rfl⟩ := isMaxOn_finiteRodProfile_imp hσ hq
  rw [show -(1 + s) + 1 = -s by ring, abs_neg, abs_of_pos hs0]
  exact (finiteRodRoot_le hσ hs0 hs).trans_lt hσε

/-- The minimum point of `f` tends to `1` as `σ → 0⁺`. -/
theorem eventually_abs_sub_one_lt_of_isMinOn_finiteRodProfile {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMinOn (finiteRodProfile σ) univ q → |q - 1| < ε := by
  filter_upwards [eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile hε] with σ h q hq
  have := h (-q) (isMinOn_finiteRodProfile_iff.1 hq)
  rwa [show -q + 1 = -(q - 1) by ring, abs_neg] at this

/-- The `e_1`-coefficient of `T_1^σ(p_1e_1)` has no maximum at `p_1 = 1` (`γ_1 > 0`): its
value there is negative, at `−1` positive. -/
theorem finiteRodCoefficient_axis_not_isMaxOn_one (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ IsMaxOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ 1 := by
  intro h
  have := isMaxOn_univ_iff.1 h (-1)
  simp only [finiteRodCoefficient_axis_apply_zero hσ] at this
  have hc : 0 < 2 / (σ ^ 2 * γ) := by positivity
  nlinarith [mul_pos hc (finiteRodProfile_neg_one_pos hσ),
    mul_neg_of_pos_of_neg hc (finiteRodProfile_neg_of_pos hσ one_pos)]

/-- The `e_1`-coefficient of `T_1^σ(p_1e_1)` has no minimum at `p_1 = −1` (`γ_1 > 0`). -/
theorem finiteRodCoefficient_axis_not_isMinOn_neg_one (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ IsMinOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ (-1) := by
  intro h
  have := isMinOn_univ_iff.1 h 1
  simp only [finiteRodCoefficient_axis_apply_zero hσ] at this
  have hc : 0 < 2 / (σ ^ 2 * γ) := by positivity
  nlinarith [mul_pos hc (finiteRodProfile_neg_one_pos hσ),
    mul_neg_of_pos_of_neg hc (finiteRodProfile_neg_of_pos hσ one_pos)]

/-- **[BDeSS03, §9], p. 22, refuted**: "They achieve a maximum value for `p_1 = 1` and a
minimum value for `p_1 = −1`" fails for every `σ > 0`, `γ_1 > 0`. -/
theorem not_isMaxOn_isMinOn_finiteRodCoefficient_axis_printed (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ (IsMaxOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ 1 ∧
      IsMinOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ (-1)) :=
  fun h => finiteRodCoefficient_axis_not_isMaxOn_one hσ hγ h.1

/-- **Corrected [BDeSS03, §9]**: the `e_1`-coefficient of `T_1^σ(p_1e_1)` has its maximum at
`p_1 = −(1 + s*)`, just left of `−1`, and its minimum at `p_1 = 1 + s*`, just right of `1`. -/
theorem isMaxOn_isMinOn_finiteRodCoefficient_axis (hσ : 0 < σ) (hγ : 0 < γ) {s : ℝ}
    (hs0 : 0 < s) (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ (-(1 + s)) ∧
      IsMinOn (fun t : ℝ => finiteRodCoefficient σ γ (t • 𝐞₁) 0) univ (1 + s) := by
  obtain ⟨h1, h2⟩ := isMaxOn_isMinOn_finiteRodProfile hσ hs0 hs
  have hc : 0 ≤ 2 / (σ ^ 2 * γ) := by positivity
  refine ⟨isMaxOn_univ_iff.2 fun y => ?_, isMinOn_univ_iff.2 fun y => ?_⟩ <;>
    simp only [finiteRodCoefficient_axis_apply_zero hσ]
  · exact mul_le_mul_of_nonneg_left (isMaxOn_univ_iff.1 h1 y) hc
  · exact mul_le_mul_of_nonneg_left (isMinOn_univ_iff.1 h2 y) hc

end ClassicalAnalysis
