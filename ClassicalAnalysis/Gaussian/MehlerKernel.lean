/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.OrnsteinUhlenbeck
public import ClassicalAnalysis.Gaussian.OscillatorCompact


/-!
# Mehler's kernel

The ground-state transform `hₖ(y) = √2ᵏ Heₖ(√2 y) e^{−y²/2}` carries Mehler's formula for the
Ornstein–Uhlenbeck semigroup (`ClassicalAnalysis/Gaussian/OrnsteinUhlenbeck.lean`) to the harmonic oscillator
`H = −d²/dy² + y²` of `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean`:

* `mehlerKernel`, `mehlerKernel_comm` — **Mehler's kernel**, `a = e^{−2t}`,
  `Mₜ(x, y) = e^{−t} (π (1 − a²))^{−1/2} exp(−((1 + a²)(x² + y²) − 4axy)/(2(1 − a²)))`, symmetric;
* `mehlerKernel_mul_hermiteFunction` — `Mₜ(x, y) hₖ(y)` through the Gaussian density at
  `(√2 y − a √2 x)/√(1 − a²)`;
* `integral_mehlerKernel_mul_hermiteFunction` — **Mehler's formula**
  `∫ Mₜ(x, y) hₖ(y) dy = e^{−(2k+1)t} hₖ(x)` for `t > 0`: `Mₜ` is the kernel of `e^{−tH}` on the
  Hermite functions;
* `integral_mehlerKernel_diag` — `∫ Mₜ(x, x) dx = 1/(2 sinh t)`, the trace of `e^{−tH}` computed
  independently of `∑ₖ e^{−(2k+1)t}` (`ClassicalAnalysis/Gaussian/OscillatorCompact.lean`).

* `memLp_mehlerKernel`, `hasSum_integral_mehlerKernel_mul` — `Mₜ(x, ·) ∈ L²(ℝ)`, and for every `x`
  `∫ Mₜ(x, y) F(y) dy = ∑ₖ e^{−(2k+1)t} ⟪hₖ, F⟫/‖hₖ‖² hₖ(x)`, by Parseval in `⨁̂ₖ ℝ hₖ`;
* `oscillatorSemigroup_ae_eq_integral_mehlerKernel` — **`e^{−tH}` is the integral operator with
  Mehler's kernel**: `(e^{−tH} F)(x) = ∫ Mₜ(x, y) F(y) dy` for almost every `x`, every `F ∈ L²(ℝ)`,
  the `L²` partial sums of the Hermite expansion converging almost everywhere along a subsequence.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology

namespace ClassicalAnalysis

/-- **Mehler's kernel** of `e^{−tH}`, `a = e^{−2t}`:
`Mₜ(x, y) = e^{−t} (π (1 − a²))^{−1/2} exp(−((1 + a²)(x² + y²) − 4axy)/(2(1 − a²)))`. -/
def mehlerKernel (t x y : ℝ) : ℝ :=
  rexp (-t) * (√(π * (1 - rexp (-(2 * t)) ^ 2)))⁻¹ *
    rexp (-((1 + rexp (-(2 * t)) ^ 2) * (x ^ 2 + y ^ 2) - 4 * rexp (-(2 * t)) * x * y) /
      (2 * (1 - rexp (-(2 * t)) ^ 2)))

theorem mehlerKernel_comm (t x y : ℝ) : mehlerKernel t x y = mehlerKernel t y x := by
  simp only [mehlerKernel]; ring_nf

/-- The Mehler kernel through the Gaussian density: with `a = e^{−2t}`, `b = √(1 − a²)`,
`Mₜ(x, y) hₖ(y) = e^{−t} e^{−x²/2} √2ᵏ (√2/b) φ((√2 y − a √2 x)/b) Heₖ(√2 y)`, `φ` the standard normal
density. -/
theorem mehlerKernel_mul_hermiteFunction {t : ℝ} (ht : 0 < t) (x y : ℝ) (k : ℕ) :
    mehlerKernel t x y * hermiteFunction k y =
      rexp (-t) * rexp (-(x ^ 2) / 2) * √2 ^ k * (√2 / √(1 - rexp (-(2 * t)) ^ 2)) *
        (gaussianPDFReal 0 1 ((√2 * y - rexp (-(2 * t)) * (√2 * x)) / √(1 - rexp (-(2 * t)) ^ 2)) *
          aeval (√2 * y) (hermite k)) := by
  set a := rexp (-(2 * t))
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have hb2 : 0 < 1 - a ^ 2 := by nlinarith
  have hb : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 hb2
  have hbsq : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hb2.le
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [mehlerKernel, hermiteFunction, gaussianPDFReal_zero_one]
  have hpi : √(π * (1 - a ^ 2)) = √π * √(1 - a ^ 2) := Real.sqrt_mul Real.pi_pos.le _
  have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two _
  rw [hpi, h2pi]
  have hexp : rexp (-((1 + a ^ 2) * (x ^ 2 + y ^ 2) - 4 * a * x * y) / (2 * (1 - a ^ 2))) *
      rexp (-(y ^ 2) / 2) =
      rexp (-(x ^ 2) / 2) * rexp (-((√2 * y - a * (√2 * x)) / √(1 - a ^ 2)) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq : (√2 * y - a * (√2 * x)) ^ 2 = 2 * (y - a * x) ^ 2 := by
      rw [show √2 * y - a * (√2 * x) = √2 * (y - a * x) by ring, mul_pow, h2]
    rw [div_pow, hsq, hbsq]
    field_simp
    ring
  have hpos : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  calc rexp (-t) * (√π * √(1 - a ^ 2))⁻¹ *
        rexp (-((1 + a ^ 2) * (x ^ 2 + y ^ 2) - 4 * a * x * y) / (2 * (1 - a ^ 2))) *
        (√2 ^ k * aeval (√2 * y) (hermite k) * rexp (-(y ^ 2) / 2))
      = rexp (-t) * (√π * √(1 - a ^ 2))⁻¹ * √2 ^ k * aeval (√2 * y) (hermite k) *
          (rexp (-((1 + a ^ 2) * (x ^ 2 + y ^ 2) - 4 * a * x * y) / (2 * (1 - a ^ 2))) *
            rexp (-(y ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hexp]
      field_simp

/-- **Mehler's formula for the harmonic oscillator**: `∫ Mₜ(x, y) hₖ(y) dy = e^{−(2k+1)t} hₖ(x)`
for `t > 0`, from Mehler's formula for the Ornstein–Uhlenbeck semigroup by `√2 y = a √2 x + b u`. -/
theorem integral_mehlerKernel_mul_hermiteFunction {t : ℝ} (ht : 0 < t) (x : ℝ) (k : ℕ) :
    ∫ y, mehlerKernel t x y * hermiteFunction k y = rexp (-((2 * k + 1) * t)) * hermiteFunction k x := by
  set a := rexp (-(2 * t))
  set b := √(1 - a ^ 2)
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have hb2 : 0 < 1 - a ^ 2 := by nlinarith
  have hb : 0 < b := Real.sqrt_pos.2 hb2
  have hbsq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hb2.le
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  simp_rw [mehlerKernel_mul_hermiteFunction ht x _ k]
  have haval : rexp (-(2 * t)) = a := rfl
  simp only [haval]
  rw [integral_const_mul]
  -- the Ornstein–Uhlenbeck side
  have hOU := integral_aeval_hermite_mul_add (a := a) (b := b) (by rw [hbsq]; ring) (√2 * x) k
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hOU
  -- substitute `u = (√2 y − a √2 x)/b`
  set g : ℝ → ℝ := fun u => gaussianPDFReal 0 1 u * aeval (a * (√2 * x) + b * u) (hermite k)
  have hsub : ∫ y, gaussianPDFReal 0 1 ((√2 * y - a * (√2 * x)) / b) * aeval (√2 * y) (hermite k) =
      ∫ y, g ((√2 / b) * y + (-(a * (√2 * x)) / b)) := by
    congr 1; funext y
    simp only [g]
    congr 2
    · ring
    · congr 1; field_simp; ring
  have hc := Measure.integral_comp_mul_left (fun u => g (u + (-(a * (√2 * x)) / b))) (√2 / b)
  rw [hsub, hc, integral_add_right_eq_self, abs_of_pos (by positivity), smul_eq_mul]
  have hg : ∫ u, g u = a ^ k * aeval (√2 * x) (hermite k) := by
    rw [← hOU]; rfl
  rw [hg, hermiteFunction]
  have hak : a ^ k = rexp (-(2 * k * t)) := by
    simp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hak]
  have e1 : rexp (-((2 * k + 1) * t)) = rexp (-t) * rexp (-(2 * k * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  field_simp
  ring

/-- **The trace of `e^{−tH}` from Mehler's kernel**: `∫ Mₜ(x, x) dx = 1/(2 sinh t)`, `t > 0`, agreeing
with `∑ₖ e^{−(2k+1)t}` (`hasSum_inner_oscillatorSemigroup`). -/
theorem integral_mehlerKernel_diag {t : ℝ} (ht : 0 < t) :
    ∫ x, mehlerKernel t x x = (2 * Real.sinh t)⁻¹ := by
  set a := rexp (-(2 * t))
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have hb2 : 0 < 1 - a ^ 2 := by nlinarith
  set c := (1 - a) / (1 + a)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hdiag : ∀ x, mehlerKernel t x x =
      rexp (-t) * (√(π * (1 - a ^ 2)))⁻¹ * rexp (-c * x ^ 2) := fun x => by
    have haval : rexp (-(2 * t)) = a := rfl
    simp only [mehlerKernel, haval]
    congr 2
    simp only [c]
    have h1 : (1 : ℝ) + a ≠ 0 := by linarith
    have h2 : (1 : ℝ) - a ^ 2 ≠ 0 := hb2.ne'
    field_simp
    ring
  simp_rw [hdiag]
  rw [integral_const_mul, integral_gaussian]
  have hpi := Real.pi_pos
  have e1 : √(π * (1 - a ^ 2)) = √π * √((1 - a) * (1 + a)) := by
    rw [← Real.sqrt_mul hpi.le]; congr 1; ring
  have e2 : √(π / c) = √π / √c := Real.sqrt_div' _ hc.le
  rw [e1, e2, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 - a)]
  have hsc : √c = √(1 - a) / √(1 + a) := Real.sqrt_div' _ (by linarith)
  rw [hsc]
  have hs1 : 0 < √(1 - a) := Real.sqrt_pos.2 (by linarith)
  have hs2 : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  have hsq1 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsp : 0 < √π := Real.sqrt_pos.2 hpi
  have hsinh : 2 * Real.sinh t = rexp t - rexp (-t) := by rw [Real.sinh_eq]; ring
  have hea : a = rexp (-t) ^ 2 := by
    simp only [a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hem : rexp (-t) * rexp t = 1 := by rw [← Real.exp_add]; simp
  have key : rexp (-t) * (√π * (√(1 - a) * √(1 + a)))⁻¹ * (√π / (√(1 - a) / √(1 + a))) =
      rexp (-t) / (1 - a) := by
    field_simp
    exact hsq1.symm
  rw [key, hsinh]
  have hne : rexp t - rexp (-t) ≠ 0 := by
    have : rexp (-t) < rexp t := Real.exp_lt_exp.2 (by linarith)
    linarith
  rw [div_eq_iff (by linarith), hea]
  field_simp
  linear_combination hem

/-! ## The kernel on all of `L²(ℝ)` -/

/-- `y ↦ Mₜ(x, y)` is square integrable: it is a Gaussian in `y`. -/
theorem memLp_mehlerKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (fun y => mehlerKernel t x y) 2 volume := by
  set a := rexp (-(2 * t))
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have hb2 : 0 < 1 - a ^ 2 := by nlinarith
  set A := (1 + a ^ 2) / (2 * (1 - a ^ 2))
  have hA : 0 < A := by positivity
  set B := 4 * a * x / (2 * (1 - a ^ 2))
  set C := rexp (-t) * (√(π * (1 - a ^ 2)))⁻¹ * rexp (-((1 + a ^ 2) * x ^ 2) / (2 * (1 - a ^ 2)))
  have hform : ∀ y, mehlerKernel t x y = C * rexp (-A * y ^ 2 + B * y) := fun y => by
    have haval : rexp (-(2 * t)) = a := rfl
    rw [show C * rexp (-A * y ^ 2 + B * y) = rexp (-t) * ((√(π * (1 - a ^ 2)))⁻¹ *
        rexp (-((1 + a ^ 2) * x ^ 2) / (2 * (1 - a ^ 2)) + (-A * y ^ 2 + B * y))) by
      simp only [C, Real.exp_add]; ring]
    simp only [mehlerKernel, haval]
    rw [mul_assoc]
    congr 3
    simp only [A, B]
    field_simp
    ring
  have hint : Integrable (fun y => rexp (-(2 * A) * y ^ 2 + 2 * B * y)) volume := by
    have h := (integrable_cexp_quadratic (b := ((2 * A : ℝ) : ℂ)) (by simpa using hA)
      ((2 * B : ℝ) : ℂ) 0).norm
    refine h.congr (ae_of_all _ fun y => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
  rw [memLp_two_iff_integrable_sq (by simp only [hform]; fun_prop)]
  refine (hint.const_mul (C ^ 2)).congr (ae_of_all _ fun y => ?_)
  simp only [hform, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The class of `y ↦ Mₜ(x, y)` in `L²(ℝ)`. -/
def mehlerKernelLp {t : ℝ} (ht : 0 < t) (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mehlerKernel ht x).toLp _

theorem inner_hermiteLpR_mehlerKernelLp {t : ℝ} (ht : 0 < t) (x : ℝ) (k : ℕ) :
    inner ℝ (hermiteLpR k) (mehlerKernelLp ht x) = rexp (-((2 * k + 1) * t)) * hermiteFunction k x := by
  rw [mehlerKernelLp, inner_hermiteLpR_toLp, ← integral_mehlerKernel_mul_hermiteFunction ht x k]
  congr 1; funext y; ring

theorem inner_mehlerKernelLp {t : ℝ} (ht : 0 < t) (x : ℝ) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (mehlerKernelLp ht x) F = ∫ y, mehlerKernel t x y * F y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_mehlerKernel ht x).coeFn_toLp] with y hy
  change inner ℝ (((memLp_mehlerKernel ht x).toLp _ : ℝ → ℝ) y) ((F : ℝ → ℝ) y) = _
  rw [hy, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- **The Hermite expansion of `∫ Mₜ(x, y) F(y) dy`**, for every `x`:
`∑ₖ e^{−(2k+1)t} ⟪hₖ, F⟫/‖hₖ‖² hₖ(x)`. -/
theorem hasSum_integral_mehlerKernel_mul {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ))
    (x : ℝ) :
    HasSum (fun k : ℕ => rexp (-((2 * k + 1) * t)) * (inner ℝ (hermiteLpR k) F / ‖hermiteLpR k‖ ^ 2) *
      hermiteFunction k x) (∫ y, mehlerKernel t x y * F y) := by
  have h := hasSum_inner_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (mehlerKernelLp ht x) F
  rw [inner_mehlerKernelLp] at h
  refine h.congr_fun fun k => ?_
  have hne : ‖hermiteLpR k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hermiteLpR_ne_zero k))
  rw [starProjection_hermiteLine, starProjection_hermiteLine, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_hermiteLpR_mehlerKernelLp]
  field_simp

/-- **`e^{−tH}` is the integral operator with Mehler's kernel**: for every `F ∈ L²(ℝ)` and `t > 0`,
`(e^{−tH} F)(x) = ∫ Mₜ(x, y) F(y) dy` for almost every `x`. -/
theorem oscillatorSemigroup_ae_eq_integral_mehlerKernel {t : ℝ} (ht : 0 < t)
    (F : Lp ℝ 2 (volume : Measure ℝ)) :
    (oscillatorSemigroup t F : ℝ → ℝ) =ᵐ[volume] fun x => ∫ y, mehlerKernel t x y * F y := by
  set c : ℕ → ℝ := fun k => rexp (-((2 * k + 1) * t)) * (inner ℝ (hermiteLpR k) F / ‖hermiteLpR k‖ ^ 2)
  have hL2 : HasSum (fun k => c k • hermiteLpR k) (oscillatorSemigroup t F) := by
    refine (hasSum_diagonalCalc hermiteLine_isHilbertSum _ (abs_oscillatorHeatMultiplier_le ht.le)
      F).congr_fun fun k => ?_
    have hk : (1 : ℝ) ≤ 2 * k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    rw [calcTerm, starProjection_hermiteLine, smul_smul, oscillatorHeatMultiplier, max_eq_left hk]
    congr 1
    simp only [c]
    rw [mul_comm t]
  set S : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N => ∑ k ∈ Finset.range N, c k • hermiteLpR k
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) hL2.tendsto_sum_nat).exists_seq_tendsto_ae
  have hk : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k, (hermiteLpR k : ℝ → ℝ) x = hermiteFunction k x :=
    ae_all_iff.2 fun k => (memLp_hermiteFunction k).coeFn_toLp
  have hsm : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k,
      ((c k • hermiteLpR k : Lp ℝ 2 volume) : ℝ → ℝ) x = c k * (hermiteLpR k : ℝ → ℝ) x :=
    ae_all_iff.2 fun k => (Lp.coeFn_smul (c k) (hermiteLpR k)).mono fun x hx => by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have hsum : ∀ᵐ x ∂(volume : Measure ℝ), ∀ N, (S N : ℝ → ℝ) x =
      ∑ k ∈ Finset.range N, ((c k • hermiteLpR k : Lp ℝ 2 volume) : ℝ → ℝ) x :=
    ae_all_iff.2 fun N => (Lp.coeFn_fun_finsetSum _ _)
  filter_upwards [hae, hk, hsm, hsum] with x h1 h2 h3 h4
  have h5 : Tendsto (fun i => ∑ k ∈ Finset.range (ns i), c k * hermiteFunction k x) atTop
      (𝓝 (∫ y, mehlerKernel t x y * F y)) :=
    ((hasSum_integral_mehlerKernel_mul ht F x).tendsto_sum_nat).comp hns.tendsto_atTop
  have h6 : (fun i => (S (ns i) : ℝ → ℝ) x) =
      fun i => ∑ k ∈ Finset.range (ns i), c k * hermiteFunction k x := by
    funext i
    rw [h4]
    exact Finset.sum_congr rfl fun k _ => by rw [h3, h2]
  change Tendsto (fun i => (S (ns i) : ℝ → ℝ) x) atTop _ at h1
  rw [h6] at h1
  exact tendsto_nhds_unique h1 h5

end ClassicalAnalysis
