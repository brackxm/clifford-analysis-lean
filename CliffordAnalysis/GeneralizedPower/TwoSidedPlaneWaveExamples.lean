/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedPlaneWaveFunkHecke
public import ClassicalAnalysis.SpecialFunctions.GegenbauerPowerMoment
public import CliffordAnalysis.CKSmooth.GeneralizedPowerPolynomial

/-!
# Examples 1 and 2 of [PSS17b]

[PSS17b, pp. 12–14]: Theorem 5 for `h(x, y) = e^{x+iy}` and `h(x, y) = (x + iy)^N`.

**Example 1** (`h = exp`), `m ≥ 3`, `κₘ = √π 2^{(m−2)/2} Γ((m − 1)/2)` (`planeWaveBesselConstant`),
`b = r^{−k−m/2} J_{k+m/2}`, `d = r^{−k−m/2−1} J_{k+m/2+1}`, `a = (2k + m − μₗ) b − r² d`
(`cylinderA₂`, `cylinderA₃`, `cylinderA₁` with `Z = J`, the solution of [PS12, Proposition 2]):

* `twoSidedPlaneWaveB_exp`, `twoSidedPlaneWaveD_exp`, `twoSidedPlaneWaveA_exp` —
  `B_h = κₘ iᵏ eˣ⁰ b(r)`, `D_h = κₘ iᵏ eˣ⁰ d(r)`, `A_h = κₘ iᵏ eˣ⁰ a(r)`;
* `twoSidedPlaneWaveRe_exp`, `twoSidedPlaneWaveIm_exp` — **`I_h = κₘ iᵏ eˣ⁰ (a Pₖ,ₗ + b x Pₖ,ₗ +
  b Pₖ,ₗ x + d x Pₖ,ₗ x)`**, by real and imaginary part, off `x = 0`;
* `twoSidedPlaneWaveRe_exp_odd` — the printed form, `κₘ = √(2π)(m − 3)!!`, for odd `m`.

**Example 2** (`h = (x + iy)^N`, `x₀ = 0`): with `G_j(N) = C_j(1)⁻¹ ∫ tᴺ C_j(t)(1 − t²)^{(m−3)/2} dt`
(`gegenbauerMoment`),

* `gegenbauerPlaneWaveTransformC_pow` — `C_j(1)⁻¹ ∫ (irt)ᴺ C_j w = iᴺ rᴺ G_j(N)`;
  `gegenbauerMoment_add_two_mul`, `gegenbauerMoment_eq_zero` — `G_j(j + 2ρ)` in closed form and
  `G_j(N) = 0` unless `N = j + 2ρ`;
* `twoSidedPlaneWaveB_pow_even` — **`B_h(0, r) = C_h(0, r) = 0`** for `h = (x + iy)^{k+2n}`;
* `twoSidedPlaneWaveRe_pow_even`, `twoSidedPlaneWaveIm_pow_even` — **`I_h = c iᵏ
  CK[αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x]`** for `h = (x + iy)^{k+2n}`, `n ≥ 1`, with the corrected
  constant `c = (−1)^{n+1} √π Γ((m − 1)/2)(k + 2n)!/(2^{k+2n}(n − 1)! Γ(k + n + m/2 + 1))`
  (`twoSidedPlaneWaveEvenConstant`); `twoSidedPlaneWaveRe_pow_odd`, `twoSidedPlaneWaveIm_pow_odd`
  — **`I_h = c iᵏ CK[|x|²ⁿ(x Pₖ,ₗ + Pₖ,ₗ x)]`** for `h = (x + iy)^{k+2n+1}`, with
  `c = (−1)ⁿ √π Γ((m − 1)/2)(k + 2n + 1)!/(2^{k+2n+1} n! Γ(k + n + m/2 + 1))`
  (`twoSidedPlaneWaveOddConstant`); `twoSidedPlaneWaveRe_pow_zero`, `twoSidedPlaneWaveIm_pow_zero`
  — the case `n = 0` of the first family, `I_h = c₀ iᵏ CK[Pₖ,ₗ]`,
  `c₀ = (2k + m − μₗ) k! √π Γ((m − 1)/2)/(2^{k+1} Γ(k + m/2 + 1))`, the limit `n → 0` of `c αₙ,ₗ`;
* `exists_twoSidedPlaneWave_pow_even`, `exists_twoSidedPlaneWave_pow_odd`,
  `exists_twoSidedPlaneWave_pow_zero` — the form used for [PSS17b, Remark 3]: a nonzero `c ∈ ℂ`
  with `Re I_h = Re c · CK[g]` and `Im I_h = Im c · CK[g]`, `g = twoSidedAxialEven m k l n P`,
  `twoSidedAxialOdd m n P`, `P`.

The proofs: `I_h(0, ·)` from Theorem 5, and the identity theorem for left monogenic functions
(`eqOn_of_smoothCKMonogenicOnNhd`) from `x₀ = 0`.

## Errata

* **[PSS17b, p. 13]: `Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}` holds only for odd `n`**
  (`Gamma_half_ne_printed`, `n = 2`); hence the display
  `r^{−k} C_k(1)⁻¹ ∫ e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = √(2π)(m − 3)!! iᵏ r^{−(k+m/2−1)}
  J_{k+m/2−1}(r)` and the constant `√(2π)(m − 3)!!` of `B_h`, `D_h`, `A_h`, `I_h` hold for odd `m`
  only; for every `m ≥ 3` the constant is `κₘ`, `= π (m − 3)!!` for even `m`
  (`planeWaveBesselConstant_even`). Refutation of the display at `m = 4`, `k = 0`, `r = 1`:
  `integral_cexp_mul_gegenbauer_four_ne_printed`.
* **[PSS17b, pp. 13–14]: both constants of Example 2 are wrong for every `m`**: the printed
  `√(2π)` must be replaced by `2` for odd `m` and by `π` for even `m`. Refutations at `m = 3`,
  `k = 0`: `twoSidedPlaneWaveD_sq_ne_printed` (`h = (x + iy)²`, `n = 1`: `D_h(0, 1) = 4/15`, printed
  `2√(2π)/15`) and `twoSidedPlaneWaveB_id_ne_printed` (`h = x + iy`, `n = 0`: `B_h(0, 1) = 2/3`,
  printed `√(2π)/3`).

## Departures from the source

* `m ≥ 3` and `x ≠ 0` as in Theorem 5 (`TwoSidedPlaneWaveFunkHecke.lean`); `I_h` by its real and
  imaginary parts.
* For `n = 0` the printed `αₙ,ₗ` is undefined; the case is stated with `CK[Pₖ,ₗ]` and the limit
  constant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

private theorem radialPlanePoint_zero' (a b : ℝ) : radialPlanePoint a b 0 = a := by
  simp [radialPlanePoint]

private theorem radialPlanePoint_one' (a b : ℝ) : radialPlanePoint a b 1 = b := by
  simp [radialPlanePoint]

/-! ## Example 1: `h = e^{x+iy}` -/

/-- `C_j(1)⁻¹ ∫ e^{x₀+irt} C_j(t) w(t) dt = κₘ eˣ⁰ r^{−(m−2)/2} J_{j+(m−2)/2}(r) iʲ`, `r > 0`. -/
private theorem gegenbauerPlaneWaveTransformC_exp (hm : 3 ≤ m) (j : ℕ) (x₀ : ℝ) {r : ℝ}
    (hr : 0 < r) :
    gegenbauerPlaneWaveTransformC m j Complex.exp (radialPlanePoint x₀ r) =
      ((Real.exp x₀ * planeWaveBesselConstant m * r ^ (-(((m : ℝ) - 2) / 2)) *
        besselJ (j + ((m : ℝ) - 2) / 2) r : ℝ) : ℂ) * I ^ j := by
  have hν : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := integral_cexp_mul_gegenbauer_div_eval_one hν j hr
  rw [show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring] at h
  have e : ∀ t : ℝ, Complex.exp (planeToC (radialPlanePoint (radialPlanePoint x₀ r 0)
      (radialPlanePoint x₀ r 1 * t))) *
        (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ) =
      Complex.exp x₀ * (Complex.exp (I * r * t) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t : ℝ) : ℂ)) := fun t => by
    rw [radialPlanePoint_zero', radialPlanePoint_one', planeToC_radialPlanePoint, Complex.exp_add,
      mul_comm ((gegenbauerPolynomial _ j).eval t)]
    push_cast
    ring_nf
  simp only [gegenbauerPlaneWaveTransformC, e, intervalIntegral.integral_const_mul]
  rw [mul_left_comm, h, ← Complex.ofReal_exp, planeWaveBesselConstant,
    show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 2) / 2 + 1 / 2 by ring,
    show ((m : ℝ) - 2) / 2 = ((m : ℝ) - 2) / 2 by rfl]
  push_cast
  ring

private theorem neg_I_mul_I_pow_succ (k : ℕ) (a : ℂ) : -I * (a * I ^ (k + 1)) = a * I ^ k := by
  rw [pow_succ]
  calc -I * (a * (I ^ k * I)) = a * I ^ k * -(I * I) := by ring
    _ = a * I ^ k := by rw [I_mul_I, neg_neg, mul_one]

private theorem I_pow_add_two (k : ℕ) : I ^ (k + 2) = -I ^ k := by
  rw [pow_add, I_sq, mul_neg_one]

/-- **[PSS17b, Example 1], `B_h`**: for `h = e^{x+iy}`, `m ≥ 3`, `r > 0`,
`B_h(x₀, r) = C_h(x₀, r) = κₘ iᵏ eˣ⁰ b(r)`, `b(r) = r^{−k−m/2} J_{k+m/2}(r)`. -/
theorem twoSidedPlaneWaveB_exp (hm : 3 ≤ m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    twoSidedPlaneWaveB m k Complex.exp (radialPlanePoint x₀ r) =
      ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₂ k m (fun α s => besselJ α s) r :
        ℝ) : ℂ) * I ^ k := by
  rw [twoSidedPlaneWaveB, radialPlanePoint_one', gegenbauerPlaneWaveTransformC_exp hm _ x₀ hr,
    mul_assoc, ← mul_assoc ((((r ^ (k + 1))⁻¹ : ℝ)) : ℂ), ← Complex.ofReal_mul,
    neg_I_mul_I_pow_succ]
  congr 2
  have hpow : r ^ (-((k : ℝ) + m / 2)) = (r ^ (k + 1))⁻¹ * r ^ (-(((m : ℝ) - 2) / 2)) := by
    rw [Real.rpow_neg hr.le, Real.rpow_neg hr.le,
      show (k : ℝ) + m / 2 = ((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2 by push_cast; ring,
      Real.rpow_add hr, Real.rpow_natCast, mul_inv]
  rw [cylinderA₂, hpow, show (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) = k + m / 2 by push_cast; ring]
  ring

/-- **[PSS17b, Example 1], `D_h`**: `D_h(x₀, r) = κₘ iᵏ eˣ⁰ d(r)`,
`d(r) = r^{−k−m/2−1} J_{k+m/2+1}(r)`. -/
theorem twoSidedPlaneWaveD_exp (hm : 3 ≤ m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    twoSidedPlaneWaveD m k Complex.exp (radialPlanePoint x₀ r) =
      ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₃ k m (fun α s => besselJ α s) r :
        ℝ) : ℂ) * I ^ k := by
  rw [twoSidedPlaneWaveD, radialPlanePoint_one', gegenbauerPlaneWaveTransformC_exp hm _ x₀ hr,
    I_pow_add_two]
  have hpow : r ^ (-((k : ℝ) + m / 2) - 1) = (r ^ (k + 2))⁻¹ * r ^ (-(((m : ℝ) - 2) / 2)) := by
    rw [show -((k : ℝ) + m / 2) - 1 = -(((k + 2 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_natCast, mul_inv]
  rw [cylinderA₃, hpow,
    show (((k + 2 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) = k + m / 2 + 1 by push_cast; ring]
  push_cast
  ring

private theorem twoSidedA_combine (a c μ X Y : ℝ) (k : ℕ) :
    ((a : ℝ) : ℂ) * (((c : ℝ) : ℂ) * (((X : ℝ) : ℂ) * I ^ k) + (μ : ℂ) * (((Y : ℝ) : ℂ) * -I ^ k)) =
      ((a * (c * X - μ * Y) : ℝ) : ℂ) * I ^ k := by
  push_cast; ring

/-- **[PSS17b, Example 1], `A_h`**: `A_h(x₀, r) = κₘ iᵏ eˣ⁰ a(r)`,
`a = (2k + m − μₗ) b − r² d`, through `(2ν/r) J_ν = J_{ν−1} + J_{ν+1}`. -/
theorem twoSidedPlaneWaveA_exp (hm : 3 ≤ m) (k l : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    twoSidedPlaneWaveA m k l Complex.exp (radialPlanePoint x₀ r) =
      ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₁ k m l (fun α s => besselJ α s) r :
        ℝ) : ℂ) * I ^ k := by
  rw [twoSidedPlaneWaveA, radialPlanePoint_one', gegenbauerPlaneWaveTransformC_exp hm _ x₀ hr,
    gegenbauerPlaneWaveTransformC_exp hm _ x₀ hr, I_pow_add_two, twoSidedA_combine]
  refine congrArg (fun z : ℝ => (z : ℂ) * I ^ k) ?_
  have hrec := besselJ_add_recurrence_of_real ((k : ℝ) + m / 2) hr
  rw [show (k : ℝ) + m / 2 - 1 = k + ((m : ℝ) - 2) / 2 by ring] at hrec
  rw [show ((k + 2 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2 = k + m / 2 + 1 by push_cast; ring]
  have h1 : r ^ ((k : ℝ) + m / 2) = r ^ k * r * r ^ (((m : ℝ) - 2) / 2) := by
    rw [show (k : ℝ) + m / 2 = ((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2 by push_cast; ring,
      Real.rpow_add hr, Real.rpow_natCast, pow_succ]
  have hpow1 : r ^ (-(((m : ℝ) - 2) / 2)) = r ^ k * (r * r ^ (-((k : ℝ) + m / 2))) := by
    rw [Real.rpow_neg hr.le, Real.rpow_neg hr.le, h1]
    have : r ^ (((m : ℝ) - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
  simp only [cylinderA₁, cylinderA₂, cylinderA₃, hpow1, Real.rpow_sub_one hr.ne', twoSidedMu,
    pow_succ]
  generalize besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) r = J0 at hrec ⊢
  generalize besselJ ((k : ℝ) + m / 2) r = J1 at hrec ⊢
  generalize besselJ ((k : ℝ) + m / 2 + 1) r = J2 at hrec ⊢
  generalize r ^ (-((k : ℝ) + m / 2)) = R
  have hJ0 : J0 = 2 * ((k : ℝ) + m / 2) / r * J1 - J2 := by linarith
  rw [hJ0]
  have hkm : (2 * k + m : ℝ) ≠ 0 := by positivity
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp
  ring

private theorem radialAxialDomain_univ :
    radialAxialDomain m (planeToC ⁻¹' (univ : Set ℂ)) = univ := by
  ext p; simp [radialAxialDomain]

private theorem invariant_univ : ∀ z ∈ (univ : Set ℂ), ∀ a ∈ Icc (-1 : ℝ) 1,
    (z.re : ℂ) + ((a * z.im : ℝ) : ℂ) * I ∈ (univ : Set ℂ) := fun _ _ _ _ => trivial

/-- **[PSS17b, Example 1], the real part of `I_h`**: for `h = e^{x+iy}` and `m ≥ 3`, off `x = 0`,
`Re I_h = κₘ Re(iᵏ) eˣ⁰ (a Pₖ,ₗ + b x Pₖ,ₗ + b Pₖ,ₗ x + d x Pₖ,ₗ x)`; for every `m` the constant
is `κₘ = √π 2^{(m−2)/2} Γ((m − 1)/2)`, the printed `√(2π)(m − 3)!!` only for odd `m`. -/
theorem twoSidedPlaneWaveRe_exp (hm : 3 ≤ m) {k l : ℕ} {Pp : CliffordPolynomial m}
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l)
    {p : ℝ × EuclideanPoint m} (hx : p.2 ≠ 0) :
    twoSidedPlaneWaveRe m Complex.exp (cliffordPolynomialRealize m Pp) p =
      twoSidedAxialMul m
        (fun t => planeWaveBesselConstant m * (I ^ k).re * Real.exp (t 0) *
          cylinderA₁ k m l (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).re * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).re * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).re * Real.exp (t 0) *
          cylinderA₃ k m (fun α s => besselJ α s) (t 1)) (cliffordPolynomialRealize m Pp) p := by
  have hr := sqrt_euclideanNormSq_pos hx
  rw [twoSidedPlaneWaveRe_eq_twoSidedAxialMul hm invariant_univ
    Complex.differentiable_exp.differentiableOn hPp hgr
    (by rw [radialAxialDomain_univ]; trivial) hx]
  simp only [twoSidedAxialMul, twoSidedPlaneWaveA_exp hm k l _ hr, twoSidedPlaneWaveB_exp hm k _ hr,
    twoSidedPlaneWaveD_exp hm k _ hr, Complex.re_ofReal_mul, radialPlanePoint_zero',
    radialPlanePoint_one']
  match_scalars <;> ring

/-- **[PSS17b, Example 1], the imaginary part of `I_h`**:
`Im I_h = κₘ Im(iᵏ) eˣ⁰ (a Pₖ,ₗ + b x Pₖ,ₗ + b Pₖ,ₗ x + d x Pₖ,ₗ x)` off `x = 0`. -/
theorem twoSidedPlaneWaveIm_exp (hm : 3 ≤ m) {k l : ℕ} {Pp : CliffordPolynomial m}
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l)
    {p : ℝ × EuclideanPoint m} (hx : p.2 ≠ 0) :
    twoSidedPlaneWaveIm m Complex.exp (cliffordPolynomialRealize m Pp) p =
      twoSidedAxialMul m
        (fun t => planeWaveBesselConstant m * (I ^ k).im * Real.exp (t 0) *
          cylinderA₁ k m l (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).im * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).im * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => planeWaveBesselConstant m * (I ^ k).im * Real.exp (t 0) *
          cylinderA₃ k m (fun α s => besselJ α s) (t 1)) (cliffordPolynomialRealize m Pp) p := by
  have hr := sqrt_euclideanNormSq_pos hx
  rw [twoSidedPlaneWaveIm_eq_twoSidedAxialMul hm invariant_univ
    Complex.differentiable_exp.differentiableOn hPp hgr
    (by rw [radialAxialDomain_univ]; trivial) hx]
  simp only [twoSidedAxialMul, twoSidedPlaneWaveA_exp hm k l _ hr, twoSidedPlaneWaveB_exp hm k _ hr,
    twoSidedPlaneWaveD_exp hm k _ hr, Complex.im_ofReal_mul, radialPlanePoint_zero',
    radialPlanePoint_one']
  match_scalars <;> ring

/-- **[PSS17b, Example 1] as printed, for odd `m`**: `Re I_h = √(2π)(m − 3)!! Re(iᵏ) eˣ⁰ (a Pₖ,ₗ +
b x Pₖ,ₗ + b Pₖ,ₗ x + d x Pₖ,ₗ x)` off `x = 0` (`κₘ = √(2π)(m − 3)!!` for odd `m`). -/
theorem twoSidedPlaneWaveRe_exp_odd (hm : 3 ≤ m) (hodd : Odd m) {k l : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l)
    {p : ℝ × EuclideanPoint m} (hx : p.2 ≠ 0) :
    twoSidedPlaneWaveRe m Complex.exp (cliffordPolynomialRealize m Pp) p =
      twoSidedAxialMul m
        (fun t => √(2 * Real.pi) * ((m - 3)‼ : ℝ) * (I ^ k).re * Real.exp (t 0) *
          cylinderA₁ k m l (fun α s => besselJ α s) (t 1))
        (fun t => √(2 * Real.pi) * ((m - 3)‼ : ℝ) * (I ^ k).re * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => √(2 * Real.pi) * ((m - 3)‼ : ℝ) * (I ^ k).re * Real.exp (t 0) *
          cylinderA₂ k m (fun α s => besselJ α s) (t 1))
        (fun t => √(2 * Real.pi) * ((m - 3)‼ : ℝ) * (I ^ k).re * Real.exp (t 0) *
          cylinderA₃ k m (fun α s => besselJ α s) (t 1)) (cliffordPolynomialRealize m Pp) p := by
  rw [twoSidedPlaneWaveRe_exp hm hPp hgr hx, planeWaveBesselConstant_odd hm hodd]

/-! ## Example 2: `h = (x + iy)^N` -/

/-- **`G_j(N) = C_j(1)⁻¹ ∫_{−1}^{1} tᴺ C_j(t)(1 − t²)^{(m−3)/2} dt`**, `C_j = C_j^{(m−2)/2}`. -/
def gegenbauerMoment (m j N : ℕ) : ℝ :=
  ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1)⁻¹ *
    ∫ t in (-1 : ℝ)..1, t ^ N * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)

/-- **`C_j(1)⁻¹ ∫ (irt)ᴺ C_j(t) w(t) dt = iᴺ rᴺ G_j(N)`**: `h(0, rt) = (irt)ᴺ` [PSS17b, p. 13]. -/
theorem gegenbauerPlaneWaveTransformC_pow (m j N : ℕ) (r : ℝ) :
    gegenbauerPlaneWaveTransformC m j (fun z => z ^ N) (radialPlanePoint 0 r) =
      I ^ N * ((r ^ N * gegenbauerMoment m j N : ℝ) : ℂ) := by
  have e : ∀ t : ℝ, (planeToC (radialPlanePoint (radialPlanePoint 0 r 0)
      (radialPlanePoint 0 r 1 * t))) ^ N *
        (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ) =
      (I ^ N * (r : ℂ) ^ N) * ((t ^ N * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ) := fun t => by
    rw [radialPlanePoint_zero', radialPlanePoint_one', planeToC_radialPlanePoint, mul_assoc (t ^ N),
      Complex.ofReal_mul (t ^ N)]
    push_cast
    ring
  simp only [gegenbauerPlaneWaveTransformC, e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, gegenbauerMoment]
  push_cast
  ring

private theorem gegenbauer_param_pos (hm : 3 ≤ m) : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- **`G_j(j + 2ρ) = (j + 2ρ)! √π Γ((m − 1)/2)/(2^{j+2ρ} ρ! Γ(j + ρ + m/2))`**, `m ≥ 3`. -/
theorem gegenbauerMoment_add_two_mul (hm : 3 ≤ m) (j ρ : ℕ) :
    gegenbauerMoment m j (j + 2 * ρ) = (j + 2 * ρ)! * √Real.pi * Real.Gamma (((m : ℝ) - 1) / 2) /
      (2 ^ (j + 2 * ρ) * ρ ! * Real.Gamma (j + ρ + m / 2)) := by
  have hν := gegenbauer_param_pos hm
  have h := integral_pow_mul_gegenbauer hν j ρ
  rw [show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring] at h
  have hC : (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1 ≠ 0 :=
    (gegenbauerPolynomial_eval_one_pos hm j).ne'
  rw [gegenbauerMoment, h, ← mul_assoc, inv_mul_cancel₀ hC, one_mul,
    show ((m : ℝ) - 2) / 2 + 1 / 2 = ((m : ℝ) - 1) / 2 by ring,
    show ((m : ℝ) - 2) / 2 + j + ρ + 1 = j + ρ + m / 2 by ring]

/-- **`G_j(N) = 0` unless `N = j + 2ρ`**: odd integrands and the orthogonality of `C_j`. -/
theorem gegenbauerMoment_eq_zero (hm : 3 ≤ m) {j N : ℕ} (h : ∀ ρ : ℕ, N ≠ j + 2 * ρ) :
    gegenbauerMoment m j N = 0 := by
  have h0 := integral_pow_div_factorial_mul_gegenbauer_eq_zero (gegenbauer_param_pos hm) h
  rw [show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring] at h0
  have hf : ((N ! : ℕ) : ℝ) ≠ 0 := by positivity
  have e : ∫ t in (-1 : ℝ)..1, t ^ N * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) = (N ! : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ N / (N ! : ℝ) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp
  rw [gegenbauerMoment, e, h0, mul_zero, mul_zero]

private theorem realize_radiusSq (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRadiusSq F) y =
      euclideanNormSq y • cliffordPolynomialRealize m F y := by
  rw [polynomialRadiusSq_apply, map_neg, Pi.neg_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← mul_assoc,
    ι_mul_ι_self, smul_mul_assoc, one_mul, neg_smul, neg_neg]

private theorem realize_iterate_radiusSq (n : ℕ) (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRadiusSq^[n] F) y =
      euclideanNormSq y ^ n • cliffordPolynomialRealize m F y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', realize_radiusSq, ih, smul_smul, pow_succ']

private theorem realize_rightPosition (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRightPosition F) y =
      cliffordPolynomialRealize m F y * ιₘ y := by
  have hrev : ∀ (G : CliffordPolynomial m) (z : EuclideanPoint m),
      cliffordPolynomialRealize m (polynomialReverse G) z =
        CliffordAlgebra.reverse (cliffordPolynomialRealize m G z) := fun G z =>
    (congrFun (smoothReverse_cliffordPolynomialRealize G) z).symm
  have h := polynomialReverse_polynomialPosition (polynomialReverse F)
  rw [polynomialReverse_polynomialReverse] at h
  rw [← h, hrev, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    CliffordAlgebra.reverse.map_mul, hrev, CliffordAlgebra.reverse_reverse,
    CliffordAlgebra.reverse_ι]

/-- **The identity theorem from `x₀ = 0`**: for `h` entire, if `Re I_h(0, x) = c g(x)` for
`x ≠ 0`, then `Re I_h = c CK[g]` on `ℝ^{m+1}`. -/
private theorem twoSidedPlaneWaveRe_eq_of_zero_fst (hm : 3 ≤ m) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (Pp : CliffordPolynomial m) (c : ℝ) (g : CliffordPolynomial m)
    (h0 : ∀ x : EuclideanPoint m, x ≠ 0 →
      twoSidedPlaneWaveRe m h (cliffordPolynomialRealize m Pp) (0, x) =
        c • cliffordPolynomialRealize m g x) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveRe m h (cliffordPolynomialRealize m Pp) p =
      c • ckRealize m (ckExtension g) p := by
  have h1 : SmoothCKMonogenicOnNhd (twoSidedPlaneWaveRe m h (cliffordPolynomialRealize m Pp))
      univ := by
    have := smoothCKMonogenicOnNhd_twoSidedPlaneWaveRe (m := m) isOpen_univ invariant_univ
      hh.differentiableOn (cliffordPolynomialRealize_smooth Pp)
    rwa [radialAxialDomain_univ] at this
  have h2 := smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension c g
  have hW : IsOpen {q : ℝ × EuclideanPoint m | q.2 ≠ 0} := isOpen_ne_fun continuous_snd
    continuous_const
  have he : (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint m) ≠ 0 := by
    intro h'
    have := congrFun h' ⟨0, by omega⟩
    simp at this
  refine eqOn_of_smoothCKMonogenicOnNhd (by omega) isOpen_univ isPreconnected_univ h1 h2 hW
    (subset_univ _) (p₀ := (0, Pi.single ⟨0, by omega⟩ 1)) he rfl (fun q hq hq0 => ?_)
    (mem_univ p)
  obtain ⟨q1, q2⟩ := q
  simp only at hq0
  subst hq0
  rw [h0 q2 hq, ckRealize_zero_fst, ckBoundaryEval_ckExtension]

private theorem differentiable_const_mul_pow (c : ℂ) (N : ℕ) :
    Differentiable ℂ (fun z : ℂ => c * z ^ N) :=
  (differentiable_const c).mul (differentiable_pow N)

private theorem gegenbauerPlaneWaveTransformC_const_mul (m j : ℕ) (c : ℂ) (h : ℂ → ℂ)
    (s : Fin 2 → ℝ) :
    gegenbauerPlaneWaveTransformC m j (fun z => c * h z) s =
      c * gegenbauerPlaneWaveTransformC m j h s := by
  simp only [gegenbauerPlaneWaveTransformC, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- The real parts of the coefficients for `h = c zᴺ` at `x₀ = 0`. -/
private theorem coeffs_pow (m k l N : ℕ) (c : ℂ) (r : ℝ) :
    (twoSidedPlaneWaveA m k l (fun z => c * z ^ N) (radialPlanePoint 0 r)).re =
        (r ^ k)⁻¹ / (2 * k + m) * (((2 * k + m : ℝ) - twoSidedMu m l) *
          ((c * I ^ N).re * (r ^ N * gegenbauerMoment m k N)) +
          twoSidedMu m l * ((c * I ^ N).re * (r ^ N * gegenbauerMoment m (k + 2) N))) ∧
      (twoSidedPlaneWaveB m k (fun z => c * z ^ N) (radialPlanePoint 0 r)).re =
        (r ^ (k + 1))⁻¹ * ((c * I ^ N).im * (r ^ N * gegenbauerMoment m (k + 1) N)) ∧
      (twoSidedPlaneWaveD m k (fun z => c * z ^ N) (radialPlanePoint 0 r)).re =
        -((r ^ (k + 2))⁻¹ * ((c * I ^ N).re * (r ^ N * gegenbauerMoment m (k + 2) N))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [re_twoSidedPlaneWaveA, gegenbauerPlaneWaveTransformC_const_mul,
      gegenbauerPlaneWaveTransformC_const_mul, gegenbauerPlaneWaveTransformC_pow,
      gegenbauerPlaneWaveTransformC_pow, ← mul_assoc, ← mul_assoc, Complex.re_mul_ofReal,
      Complex.re_mul_ofReal, radialPlanePoint_one']
  · rw [re_twoSidedPlaneWaveB, gegenbauerPlaneWaveTransformC_const_mul,
      gegenbauerPlaneWaveTransformC_pow, ← mul_assoc, Complex.im_mul_ofReal, radialPlanePoint_one']
  · rw [re_twoSidedPlaneWaveD, gegenbauerPlaneWaveTransformC_const_mul,
      gegenbauerPlaneWaveTransformC_pow, ← mul_assoc, Complex.re_mul_ofReal, radialPlanePoint_one']

/-- **The corrected constant of the first family** of [PSS17b, Example 2]:
`(−1)^{n+1} √π Γ((m − 1)/2)(k + 2n)!/(2^{k+2n}(n − 1)! Γ(k + n + m/2 + 1))`. -/
def twoSidedPlaneWaveEvenConstant (m k n : ℕ) : ℝ :=
  (-1) ^ (n + 1) * √Real.pi * Real.Gamma (((m : ℝ) - 1) / 2) * (k + 2 * n)! /
    (2 ^ (k + 2 * n) * (n - 1)! * Real.Gamma (k + n + m / 2 + 1))

private theorem I_pow_add_two_mul (k n : ℕ) : I ^ (k + 2 * n) = ((-1 : ℝ) ^ n : ℝ) * I ^ k := by
  rw [pow_add, pow_mul, I_sq]; push_cast; ring

/-- `Re I_h(0, x)` for `h = c z^{k+2n}`, `n ≥ 1`, from Theorem 5. -/
private theorem twoSidedPlaneWaveRe_pow_even_zero_fst (hm : 3 ≤ m) {k l n : ℕ} (hn : 1 ≤ n)
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (c : ℂ)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    twoSidedPlaneWaveRe m (fun z => c * z ^ (k + 2 * n)) (cliffordPolynomialRealize m Pp) (0, x) =
      (twoSidedPlaneWaveEvenConstant m k n * (c * I ^ k).re) •
        cliffordPolynomialRealize m (twoSidedAxialEven m k l n Pp) x := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = √(euclideanNormSq x) := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ sqrt_euclideanNormSq_pos hx
  have hr2 : euclideanNormSq x = r ^ 2 := by rw [hr_def, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  rw [twoSidedPlaneWaveRe_eq_twoSidedAxialMul hm invariant_univ
    (differentiable_const_mul_pow c _).differentiableOn hPp hgr
    (by rw [radialAxialDomain_univ]; trivial) hx]
  simp only [twoSidedAxialMul]
  rw [← hr_def]
  obtain ⟨hA, hB, hD⟩ := coeffs_pow m k l (k + 2 * (n' + 1)) c r
  rw [hA, hB, hD, I_pow_add_two_mul, mul_left_comm c, Complex.re_ofReal_mul,
    gegenbauerMoment_eq_zero hm (j := k + 1) (fun ρ => by omega), gegenbauerMoment_add_two_mul hm,
    show k + 2 * (n' + 1) = k + 2 + 2 * n' by ring, gegenbauerMoment_add_two_mul hm]
  simp only [twoSidedAxialEven, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    realize_iterate_radiusSq, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    realize_rightPosition, twoSidedPlaneWaveEvenConstant, Nat.add_sub_cancel, hr2]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.Gamma (k + n' + 1 + m / 2) := ⟨_, rfl⟩
  have hXpos : 0 < X := hX ▸ Real.Gamma_pos_of_pos (by positivity)
  have hG1 : Real.Gamma ((k : ℝ) + ((n' + 1 : ℕ) : ℝ) + m / 2) = X := by
    rw [hX]; push_cast; ring_nf
  have hG2 : Real.Gamma (((k + 2 : ℕ) : ℝ) + (n' : ℝ) + m / 2) = (k + n' + 1 + m / 2) * X := by
    rw [hX, ← Real.Gamma_add_one (by positivity)]; push_cast; ring_nf
  have hG3 : Real.Gamma ((k : ℝ) + ((n' + 1 : ℕ) : ℝ) + m / 2 + 1) = (k + n' + 1 + m / 2) * X := by
    rw [hX, ← Real.Gamma_add_one (by positivity)]; push_cast; ring_nf
  rw [hG1, hG2, hG3, Nat.factorial_succ n']
  have hkm : (2 * k + m : ℝ) ≠ 0 := by positivity
  have hq : (k + n' + 1 + m / 2 : ℝ) ≠ 0 := by positivity
  simp only [mul_assoc]
  match_scalars <;> (field_simp; ring_nf)

/-- **The corrected constant of the second family** of [PSS17b, Example 2]:
`(−1)ⁿ √π Γ((m − 1)/2)(k + 2n + 1)!/(2^{k+2n+1} n! Γ(k + n + m/2 + 1))`. -/
def twoSidedPlaneWaveOddConstant (m k n : ℕ) : ℝ :=
  (-1) ^ n * √Real.pi * Real.Gamma (((m : ℝ) - 1) / 2) * (k + 2 * n + 1)! /
    (2 ^ (k + 2 * n + 1) * n ! * Real.Gamma (k + n + m / 2 + 1))

/-- **The constant of the case `n = 0`** of the first family:
`(2k + m − μₗ) k! √π Γ((m − 1)/2)/(2^{k+1} Γ(k + m/2 + 1))`, the limit `n → 0` of `c αₙ,ₗ`. -/
def twoSidedPlaneWaveZeroConstant (m k l : ℕ) : ℝ :=
  ((2 * k + m : ℝ) - twoSidedMu m l) * k ! * √Real.pi * Real.Gamma (((m : ℝ) - 1) / 2) /
    (2 ^ (k + 1) * Real.Gamma (k + m / 2 + 1))

private theorem im_mul_I_pow_odd (c : ℂ) (k n : ℕ) :
    (c * I ^ (k + 2 * n + 1)).im = (-1) ^ n * (c * I ^ k).re := by
  rw [pow_succ, I_pow_add_two_mul, show c * (((-1 : ℝ) ^ n : ℝ) * I ^ k * I) =
    (((-1 : ℝ) ^ n : ℝ) : ℂ) * ((c * I ^ k) * I) by ring, Complex.im_ofReal_mul, Complex.mul_I_im]

/-- `Re I_h(0, x)` for `h = c z^{k+2n+1}`, from Theorem 5. -/
private theorem twoSidedPlaneWaveRe_pow_odd_zero_fst (hm : 3 ≤ m) {k l n : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (c : ℂ)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    twoSidedPlaneWaveRe m (fun z => c * z ^ (k + 2 * n + 1)) (cliffordPolynomialRealize m Pp)
        (0, x) =
      (twoSidedPlaneWaveOddConstant m k n * (c * I ^ k).re) •
        cliffordPolynomialRealize m (twoSidedAxialOdd m n Pp) x := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = √(euclideanNormSq x) := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ sqrt_euclideanNormSq_pos hx
  have hr2 : euclideanNormSq x = r ^ 2 := by rw [hr_def, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  rw [twoSidedPlaneWaveRe_eq_twoSidedAxialMul hm invariant_univ
    (differentiable_const_mul_pow c _).differentiableOn hPp hgr
    (by rw [radialAxialDomain_univ]; trivial) hx]
  simp only [twoSidedAxialMul]
  rw [← hr_def]
  obtain ⟨hA, hB, hD⟩ := coeffs_pow m k l (k + 2 * n + 1) c r
  rw [hA, hB, hD, im_mul_I_pow_odd, gegenbauerMoment_eq_zero hm (j := k) (fun ρ => by omega),
    gegenbauerMoment_eq_zero hm (j := k + 2) (fun ρ => by omega),
    show k + 2 * n + 1 = k + 1 + 2 * n by ring, gegenbauerMoment_add_two_mul hm]
  simp only [twoSidedAxialOdd, map_add, Pi.add_apply, realize_iterate_radiusSq,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition, realize_rightPosition,
    twoSidedPlaneWaveOddConstant, hr2]
  have hG : Real.Gamma (((k + 1 : ℕ) : ℝ) + (n : ℝ) + m / 2) =
      Real.Gamma ((k : ℝ) + n + m / 2 + 1) := by push_cast; ring_nf
  rw [hG]
  have hGpos : 0 < Real.Gamma ((k : ℝ) + n + m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  simp only [mul_assoc, smul_add]
  match_scalars <;> (field_simp; ring_nf)

/-- `Re I_h(0, x)` for `h = c zᵏ` (the case `n = 0` of the first family), from Theorem 5. -/
private theorem twoSidedPlaneWaveRe_pow_zero_zero_fst (hm : 3 ≤ m) {k l : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (c : ℂ)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    twoSidedPlaneWaveRe m (fun z => c * z ^ k) (cliffordPolynomialRealize m Pp) (0, x) =
      (twoSidedPlaneWaveZeroConstant m k l * (c * I ^ k).re) • cliffordPolynomialRealize m Pp x := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = √(euclideanNormSq x) := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ sqrt_euclideanNormSq_pos hx
  rw [twoSidedPlaneWaveRe_eq_twoSidedAxialMul hm invariant_univ
    (differentiable_const_mul_pow c _).differentiableOn hPp hgr
    (by rw [radialAxialDomain_univ]; trivial) hx]
  simp only [twoSidedAxialMul]
  rw [← hr_def]
  obtain ⟨hA, hB, hD⟩ := coeffs_pow m k l k c r
  have h0 := gegenbauerMoment_add_two_mul hm k 0
  simp only [mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    CharP.cast_eq_zero] at h0
  rw [hA, hB, hD, gegenbauerMoment_eq_zero hm (j := k + 1) (fun ρ => by omega),
    gegenbauerMoment_eq_zero hm (j := k + 2) (fun ρ => by omega), h0]
  simp only [twoSidedPlaneWaveZeroConstant]
  have hG : Real.Gamma ((k : ℝ) + m / 2 + 1) = (k + m / 2) * Real.Gamma ((k : ℝ) + m / 2) := by
    rw [Real.Gamma_add_one (by positivity)]
  rw [hG]
  have hGpos : 0 < Real.Gamma ((k : ℝ) + m / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hkm : (2 * k + m : ℝ) ≠ 0 := by positivity
  have hq : (k + m / 2 : ℝ) ≠ 0 := by positivity
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  match_scalars <;> (field_simp; ring_nf)

/-! ### The identities on `ℝ^{m+1}` -/

/-- **[PSS17b, Example 2], first family, the real part, corrected**: for `m ≥ 3`, `n ≥ 1` and
`h = (x + iy)^{k+2n}`, on all of `ℝ^{m+1}`,
`Re I_h = c Re(iᵏ) CK[αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x]`, `c = twoSidedPlaneWaveEvenConstant`. -/
theorem twoSidedPlaneWaveRe_pow_even (hm : 3 ≤ m) {k l n : ℕ} (hn : 1 ≤ n)
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveRe m (fun z => z ^ (k + 2 * n)) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveEvenConstant m k n * (I ^ k).re) •
        ckRealize m (ckExtension (twoSidedAxialEven m k l n Pp)) p := by
  have h := twoSidedPlaneWaveRe_eq_of_zero_fst hm (differentiable_const_mul_pow 1 (k + 2 * n)) Pp
    _ _ (fun x hx => twoSidedPlaneWaveRe_pow_even_zero_fst hm hn hPp hgr 1 hx) p
  simpa only [one_mul] using h

/-- **[PSS17b, Example 2], first family, the imaginary part, corrected**:
`Im I_h = c Im(iᵏ) CK[αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x]`. -/
theorem twoSidedPlaneWaveIm_pow_even (hm : 3 ≤ m) {k l n : ℕ} (hn : 1 ≤ n)
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveIm m (fun z => z ^ (k + 2 * n)) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveEvenConstant m k n * (I ^ k).im) •
        ckRealize m (ckExtension (twoSidedAxialEven m k l n Pp)) p := by
  rw [twoSidedPlaneWaveIm, twoSidedPlaneWaveRe_eq_of_zero_fst hm
    (differentiable_const_mul_pow (-I) (k + 2 * n)) Pp _ _
    (fun x hx => twoSidedPlaneWaveRe_pow_even_zero_fst hm hn hPp hgr (-I) hx) p]
  simp

/-- **[PSS17b, Example 2], second family, the real part, corrected**: for `m ≥ 3` and
`h = (x + iy)^{k+2n+1}`, `Re I_h = c Re(iᵏ) CK[|x|²ⁿ(x Pₖ,ₗ + Pₖ,ₗ x)]`,
`c = twoSidedPlaneWaveOddConstant`. -/
theorem twoSidedPlaneWaveRe_pow_odd (hm : 3 ≤ m) {k l n : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveRe m (fun z => z ^ (k + 2 * n + 1)) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveOddConstant m k n * (I ^ k).re) •
        ckRealize m (ckExtension (twoSidedAxialOdd m n Pp)) p := by
  have h := twoSidedPlaneWaveRe_eq_of_zero_fst hm
    (differentiable_const_mul_pow 1 (k + 2 * n + 1)) Pp _ _
    (fun x hx => twoSidedPlaneWaveRe_pow_odd_zero_fst hm (l := l) hPp hgr 1 hx) p
  simpa only [one_mul] using h

/-- **[PSS17b, Example 2], second family, the imaginary part, corrected**:
`Im I_h = c Im(iᵏ) CK[|x|²ⁿ(x Pₖ,ₗ + Pₖ,ₗ x)]`. -/
theorem twoSidedPlaneWaveIm_pow_odd (hm : 3 ≤ m) {k l n : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveIm m (fun z => z ^ (k + 2 * n + 1)) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveOddConstant m k n * (I ^ k).im) •
        ckRealize m (ckExtension (twoSidedAxialOdd m n Pp)) p := by
  rw [twoSidedPlaneWaveIm, twoSidedPlaneWaveRe_eq_of_zero_fst hm
    (differentiable_const_mul_pow (-I) (k + 2 * n + 1)) Pp _ _
    (fun x hx => twoSidedPlaneWaveRe_pow_odd_zero_fst hm (l := l) hPp hgr (-I) hx) p]
  simp

/-- **[PSS17b, Example 2], the case `n = 0` of the first family, the real part**: for
`h = (x + iy)ᵏ`, `Re I_h = c₀ Re(iᵏ) CK[Pₖ,ₗ]`, `c₀ = twoSidedPlaneWaveZeroConstant`. -/
theorem twoSidedPlaneWaveRe_pow_zero (hm : 3 ≤ m) {k l : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveRe m (fun z => z ^ k) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveZeroConstant m k l * (I ^ k).re) • ckRealize m (ckExtension Pp) p := by
  have h := twoSidedPlaneWaveRe_eq_of_zero_fst hm (differentiable_const_mul_pow 1 k) Pp _ _
    (fun x hx => twoSidedPlaneWaveRe_pow_zero_zero_fst hm hPp hgr 1 hx) p
  simpa only [one_mul] using h

/-- **[PSS17b, Example 2], the case `n = 0`, the imaginary part**: `Im I_h = c₀ Im(iᵏ) CK[Pₖ,ₗ]`. -/
theorem twoSidedPlaneWaveIm_pow_zero (hm : 3 ≤ m) {k l : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (p : ℝ × EuclideanPoint m) :
    twoSidedPlaneWaveIm m (fun z => z ^ k) (cliffordPolynomialRealize m Pp) p =
      (twoSidedPlaneWaveZeroConstant m k l * (I ^ k).im) • ckRealize m (ckExtension Pp) p := by
  rw [twoSidedPlaneWaveIm, twoSidedPlaneWaveRe_eq_of_zero_fst hm
    (differentiable_const_mul_pow (-I) k) Pp _ _
    (fun x hx => twoSidedPlaneWaveRe_pow_zero_zero_fst hm hPp hgr (-I) hx) p]
  simp

/-- **[PSS17b, p. 13]: `B_h(0, r) = C_h(0, r) = 0`** for `h = (x + iy)^{k+2n}`: `h(0, rt) C_{k+1}(t)`
is odd in `t`. -/
theorem twoSidedPlaneWaveB_pow_even (hm : 3 ≤ m) (k n : ℕ) (r : ℝ) :
    twoSidedPlaneWaveB m k (fun z => z ^ (k + 2 * n)) (radialPlanePoint 0 r) = 0 := by
  rw [twoSidedPlaneWaveB, gegenbauerPlaneWaveTransformC_pow,
    gegenbauerMoment_eq_zero hm (j := k + 1) (fun ρ => by omega)]
  simp

private theorem gamma_half_pos (hm : 3 ≤ m) : 0 < Real.Gamma (((m : ℝ) - 1) / 2) :=
  Real.Gamma_pos_of_pos (by have h3 : (3 : ℝ) ≤ m := (by exact_mod_cast hm); linarith)

private theorem twoSidedPlaneWaveEvenConstant_ne_zero (hm : 3 ≤ m) (k n : ℕ) :
    twoSidedPlaneWaveEvenConstant m k n ≠ 0 := by
  have h2 : 0 < Real.Gamma (k + n + m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs.ne')
    (gamma_half_pos hm).ne') (by positivity)) (by positivity)

private theorem twoSidedPlaneWaveOddConstant_ne_zero (hm : 3 ≤ m) (k n : ℕ) :
    twoSidedPlaneWaveOddConstant m k n ≠ 0 := by
  have h2 : 0 < Real.Gamma (k + n + m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs.ne')
    (gamma_half_pos hm).ne') (by positivity)) (by positivity)

private theorem twoSidedPlaneWaveZeroConstant_ne_zero (hm : 3 ≤ m) {k l : ℕ}
    (hμ : twoSidedMu m l ≠ 2 * k + m) : twoSidedPlaneWaveZeroConstant m k l ≠ 0 := by
  have h2 : 0 < Real.Gamma (k + m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h1 : (2 * k + m : ℝ) - twoSidedMu m l ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (by positivity)) hs.ne')
    (gamma_half_pos hm).ne') (by positivity)

/-- **The form of [PSS17b, Example 2] used for Remark 3, first family**: for `m ≥ 3`, `n ≥ 1`,
`h = (x + iy)^{k+2n}`, there is a nonzero `c ∈ ℂ` (`c = twoSidedPlaneWaveEvenConstant · iᵏ`) with
`Re I_h = Re c · CK[g]` and `Im I_h = Im c · CK[g]`, `g = αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x`. -/
theorem exists_twoSidedPlaneWave_pow_even (hm : 3 ≤ m) {k l n : ℕ} (hn : 1 ≤ n)
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ p : ℝ × EuclideanPoint m,
      twoSidedPlaneWaveRe m (fun z => z ^ (k + 2 * n)) (cliffordPolynomialRealize m Pp) p =
          c.re • ckRealize m (ckExtension (twoSidedAxialEven m k l n Pp)) p ∧
        twoSidedPlaneWaveIm m (fun z => z ^ (k + 2 * n)) (cliffordPolynomialRealize m Pp) p =
          c.im • ckRealize m (ckExtension (twoSidedAxialEven m k l n Pp)) p :=
  ⟨(twoSidedPlaneWaveEvenConstant m k n : ℂ) * I ^ k,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (twoSidedPlaneWaveEvenConstant_ne_zero hm k n))
      (pow_ne_zero _ I_ne_zero),
    fun p => ⟨by rw [twoSidedPlaneWaveRe_pow_even hm hn hPp hgr, Complex.re_ofReal_mul],
      by rw [twoSidedPlaneWaveIm_pow_even hm hn hPp hgr, Complex.im_ofReal_mul]⟩⟩

/-- **The form of [PSS17b, Example 2] used for Remark 3, second family**: for `m ≥ 3`,
`h = (x + iy)^{k+2n+1}`, a nonzero `c` with `Re I_h = Re c · CK[|x|²ⁿ(x Pₖ,ₗ + Pₖ,ₗ x)]` and
`Im I_h = Im c · CK[|x|²ⁿ(x Pₖ,ₗ + Pₖ,ₗ x)]`. -/
theorem exists_twoSidedPlaneWave_pow_odd (hm : 3 ≤ m) {k l n : ℕ}
    {Pp : CliffordPolynomial m} (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ p : ℝ × EuclideanPoint m,
      twoSidedPlaneWaveRe m (fun z => z ^ (k + 2 * n + 1)) (cliffordPolynomialRealize m Pp) p =
          c.re • ckRealize m (ckExtension (twoSidedAxialOdd m n Pp)) p ∧
        twoSidedPlaneWaveIm m (fun z => z ^ (k + 2 * n + 1)) (cliffordPolynomialRealize m Pp) p =
          c.im • ckRealize m (ckExtension (twoSidedAxialOdd m n Pp)) p :=
  ⟨(twoSidedPlaneWaveOddConstant m k n : ℂ) * I ^ k,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (twoSidedPlaneWaveOddConstant_ne_zero hm k n))
      (pow_ne_zero _ I_ne_zero),
    fun p => ⟨by rw [twoSidedPlaneWaveRe_pow_odd hm (l := l) hPp hgr, Complex.re_ofReal_mul],
      by rw [twoSidedPlaneWaveIm_pow_odd hm (l := l) hPp hgr, Complex.im_ofReal_mul]⟩⟩

/-- **The form used for Remark 3, the case `n = 0`**: for `h = (x + iy)ᵏ` and `μₗ ≠ 2k + m`, a
nonzero `c` with `Re I_h = Re c · CK[Pₖ,ₗ]` and `Im I_h = Im c · CK[Pₖ,ₗ]`. -/
theorem exists_twoSidedPlaneWave_pow_zero (hm : 3 ≤ m) {k l : ℕ}
    (hμ : twoSidedMu m l ≠ 2 * k + m) {Pp : CliffordPolynomial m}
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ p : ℝ × EuclideanPoint m,
      twoSidedPlaneWaveRe m (fun z => z ^ k) (cliffordPolynomialRealize m Pp) p =
          c.re • ckRealize m (ckExtension Pp) p ∧
        twoSidedPlaneWaveIm m (fun z => z ^ k) (cliffordPolynomialRealize m Pp) p =
          c.im • ckRealize m (ckExtension Pp) p :=
  ⟨(twoSidedPlaneWaveZeroConstant m k l : ℂ) * I ^ k,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (twoSidedPlaneWaveZeroConstant_ne_zero hm hμ))
      (pow_ne_zero _ I_ne_zero),
    fun p => ⟨by rw [twoSidedPlaneWaveRe_pow_zero hm hPp hgr, Complex.re_ofReal_mul],
      by rw [twoSidedPlaneWaveIm_pow_zero hm hPp hgr, Complex.im_ofReal_mul]⟩⟩

/-! ### The printed constants -/

private theorem Gamma_seven_halves : Real.Gamma (7 / 2) = 15 / 8 * √Real.pi := by
  have h := Gamma_nat_add_half_eq 3
  norm_num [Nat.factorial] at h
  rw [h]
  ring

private theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * √Real.pi := by
  have h := Gamma_nat_add_half_eq 2
  norm_num [Nat.factorial] at h
  rw [h]
  ring

private theorem sqrt_two_pi_ne_two : √(2 * Real.pi) ≠ 2 := by
  intro h
  have := congrArg (· ^ 2) h
  simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at this
  nlinarith [Real.pi_gt_three]

/-- `D_h(0, 1) = 4/15` for `m = 3`, `k = 0`, `h = (x + iy)²`. -/
theorem twoSidedPlaneWaveD_sq : twoSidedPlaneWaveD 3 0 (fun z => z ^ 2) (radialPlanePoint 0 1) =
    4 / 15 := by
  have hG := gegenbauerMoment_add_two_mul (m := 3) le_rfl 2 0
  norm_num [Nat.factorial, Gamma_seven_halves] at hG
  rw [twoSidedPlaneWaveD, radialPlanePoint_one', gegenbauerPlaneWaveTransformC_pow, hG]
  have hs : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp
  norm_num [I_sq]

/-- **The first constant of [PSS17b, Example 2] is wrong**: for `m = 3`, `k = 0`, `n = 1`,
`h = (x + iy)²`, the printed `I_h = (−1)^{n+1}√(2π)(k + 2n)!(m − 3)!! iᵏ/((2n − 2)!!(2k + 2n + m)!!)
CK[…]` gives `D_h(0, r) = 2√(2π)/15` (`(2k + 2n + m)!! = 5!! = 15`), while `D_h(0, 1) = 4/15`. -/
theorem twoSidedPlaneWaveD_sq_ne_printed :
    twoSidedPlaneWaveD 3 0 (fun z => z ^ 2) (radialPlanePoint 0 1) ≠
      ((2 * √(2 * Real.pi) / 15 : ℝ) : ℂ) := by
  rw [twoSidedPlaneWaveD_sq]
  intro h
  have h' : (4 / 15 : ℝ) = 2 * √(2 * Real.pi) / 15 :=
    Complex.ofReal_injective (by rw [← h]; norm_num)
  exact sqrt_two_pi_ne_two (by linarith)

/-- `B_h(0, 1) = 2/3` for `m = 3`, `k = 0`, `h = x + iy`. -/
theorem twoSidedPlaneWaveB_id : twoSidedPlaneWaveB 3 0 (fun z => z ^ 1) (radialPlanePoint 0 1) =
    2 / 3 := by
  have hG := gegenbauerMoment_add_two_mul (m := 3) le_rfl 1 0
  norm_num [Nat.factorial, Gamma_five_halves] at hG
  rw [twoSidedPlaneWaveB, radialPlanePoint_one', gegenbauerPlaneWaveTransformC_pow, hG]
  have hs : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp
  norm_num [I_sq]

/-- **The second constant of [PSS17b, Example 2] is wrong**: for `m = 3`, `k = 0`, `n = 0`,
`h = x + iy`, the printed `I_h = (−1)ⁿ√(2π)(k + 2n + 1)!(m − 3)!! iᵏ/((2n)!!(2k + 2n + m)!!) CK[…]`
gives `B_h(0, r) = √(2π)/3`, while `B_h(0, 1) = 2/3`. -/
theorem twoSidedPlaneWaveB_id_ne_printed :
    twoSidedPlaneWaveB 3 0 (fun z => z ^ 1) (radialPlanePoint 0 1) ≠
      ((√(2 * Real.pi) / 3 : ℝ) : ℂ) := by
  rw [twoSidedPlaneWaveB_id]
  intro h
  have h' : (2 / 3 : ℝ) = √(2 * Real.pi) / 3 :=
    Complex.ofReal_injective (by rw [← h]; norm_num)
  exact sqrt_two_pi_ne_two (by linarith)

end CliffordAnalysis
