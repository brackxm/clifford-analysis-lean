/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The conjugate Poisson kernel of the disc

[BVA93, §2]: in the plane the Poisson kernel `P(x, y) = (1/2π)(1 − |x|²)/|y − x|²` and its
conjugate harmonic `Q(x, y) = (1/2π)(x ȳ − x̄ y)/|y − x|²` (`planePoisson`, `planeConjPoisson`;
`Q` includes the imaginary unit) are the real and imaginary parts of the holomorphic
`(1/2π)(y + x)/(y − x)` (`planePoisson_add_planeConjPoisson`), whence, with the Cauchy kernel
`E(z) = 1/(2πz)` (`planeCauchyKernel`),

`P + Q + 1/2π = 2 E(y − x) y`,   `P = E(y − x) y − E(y − x*) y`,  `x* = x/|x|²`

(`planePoisson_add_planeConjPoisson_add`, `planePoisson_eq_sub`). For `x = rξ` with `ξ, y` on the
unit circle and `t = ⟨ξ, y⟩`, `(y + x)/(y − x) = 1 + 2 ∑_{k≥1} (r ξ ȳ)ᵏ` gives the Chebyshev series

`P = (1/2π)(1 + ∑_{k≥1} 2 T_k(t) rᵏ)`,   `Q = (1/2π) ∑_{k≥1} 2 U_{k−1}(t) rᵏ ξ ∧ y`

(`hasSum_planePoisson`, `hasSum_planeConjPoisson`), `ξ ∧ y = −i(ξ₁y₂ − ξ₂y₁)` (`planeWedge`).

[BVA93, §6]: with `A(r, t) = 1 − 2rt + r²` (`conjPoissonA`), the primitives
`I_m(r, t) = ∫₀ʳ ρ^{m−2}/A^{m/2} dρ` (`conjPoissonPrimitive`) satisfy the recurrence
`I_{m+2} = (1/m)(m − 1 + t d/dt) I_m − (1/m) r^{m−1}/A^{m/2}` (`conjPoissonPrimitive_add_two`),
proved by differentiating `∂_t I_m` under the integral (`hasDerivAt_conjPoissonPrimitive`) and
comparing derivatives in `r`; `I₂` and `I₃` are the paper's closed forms
(`hasDerivAt_conjPoissonPrimitive_two`, `hasDerivAt_conjPoissonPrimitive_three`); and
`m ∫₀ʳ (1 − ρ²)ρ^{m−2}/A^{m/2+1} dρ = 2r^{m−1}/A(r)^{m/2} − (m − 2) I_m(r, t)` for `|t| ≤ 1`,
`0 ≤ r < 1` (`integral_conjPoissonKernel_eq`), the identity behind the closed form of `Q_m`.

The paper's own statements: `Literature/BrackxVanAcker1993ConjugatePoisson.lean`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Polynomial.Chebyshev

namespace ClassicalAnalysis

/-- The Poisson kernel of the unit disc, `P(x, y) = (1/2π)(1 − |x|²)/|y − x|²`. -/
def planePoisson (x y : ℂ) : ℝ := (1 - ‖x‖ ^ 2) / (2 * Real.pi * ‖y - x‖ ^ 2)

/-- The conjugate Poisson kernel of the unit disc, `Q(x, y) = (1/2π)(x ȳ − x̄ y)/|y − x|²`,
with the imaginary unit included. -/
def planeConjPoisson (x y : ℂ) : ℂ :=
  (x * conj y - conj x * y) / ((2 * Real.pi * ‖y - x‖ ^ 2 : ℝ) : ℂ)

/-- The Cauchy kernel of the plane, `E(z) = (1/2π)(1/z)`. -/
def planeCauchyKernel (z : ℂ) : ℂ := 1 / (2 * Real.pi * z)

/-- The outer product of two plane vectors, `ξ ∧ y = −i(ξ₁y₂ − ξ₂y₁)`. -/
def planeWedge (ξ y : ℂ) : ℂ := -I * ((ξ.re * y.im - ξ.im * y.re : ℝ) : ℂ)

theorem ofReal_sq_norm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [mul_conj']; push_cast; rfl

/-- `x ȳ − x̄ y = 2 x ∧ y`. -/
theorem mul_conj_sub_conj_mul_eq_planeWedge (x y : ℂ) :
    x * conj y - conj x * y = 2 * planeWedge x y := by
  apply Complex.ext
  · simp [planeWedge]
  · simp [planeWedge]; ring

/-- **[BVA93, §2]**: `P + Q = (1/2π)(y + x)/(y − x)` for `|y| = 1`, `x ≠ y`. -/
theorem planePoisson_add_planeConjPoisson {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y = 1 / (2 * Real.pi) * ((y + x) / (y - x)) := by
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hcyx : conj (y - x) ≠ 0 := by rwa [map_ne_zero]
  have hyy : y * conj y = 1 := by rw [← ofReal_sq_norm, hy]; simp
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [planePoisson, planeConjPoisson]
  push_cast
  rw [← mul_conj', ← mul_conj', map_sub]
  have hcyx' : conj y - conj x ≠ 0 := by rwa [map_sub] at hcyx
  field_simp
  linear_combination -hyy

/-- **[BVA93, §2]**: `P + Q + 1/2π = 2 E(y − x) y`. -/
theorem planePoisson_add_planeConjPoisson_add {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y + 1 / (2 * Real.pi) =
      2 * planeCauchyKernel (y - x) * y := by
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [planePoisson_add_planeConjPoisson hy hxy, planeCauchyKernel]
  field_simp
  ring

/-- **[BVA93, §2]**: `P(x, y) = E(y − x) y − E(y − x*) y`, `x* = x/|x|²`, for
`0 < |x| < 1 = |y|`. -/
theorem planePoisson_eq_sub {x y : ℂ} (hy : ‖y‖ = 1) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    (planePoisson x y : ℂ) =
      planeCauchyKernel (y - x) * y - planeCauchyKernel (y - (‖x‖ ^ 2 : ℝ)⁻¹ • x) * y := by
  have hxy : x ≠ y := by rintro rfl; exact absurd hy hx.ne
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hcyx : conj y - conj x ≠ 0 := by rw [← map_sub]; rwa [map_ne_zero]
  have hyy : y * conj y = 1 := by rw [← ofReal_sq_norm, hy]; simp
  have hxx : x * conj x ≠ 0 := mul_ne_zero hx0 ((map_ne_zero _).2 hx0)
  have hcx : conj x ≠ 0 := (map_ne_zero _).2 hx0
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hstar : y * conj x - 1 ≠ 0 := by
    intro h
    have : ‖y * conj x‖ = 1 := by rw [sub_eq_zero.1 h, norm_one]
    rw [norm_mul, hy, one_mul, Complex.norm_conj] at this
    exact hx.ne this
  have hsm : y - (‖x‖ ^ 2 : ℝ)⁻¹ • x = (y * conj x - 1) / conj x := by
    rw [real_smul, ofReal_inv, ofReal_sq_norm]
    field_simp
  rw [hsm, planePoisson, planeCauchyKernel, planeCauchyKernel]
  push_cast
  rw [← mul_conj', ← mul_conj', map_sub]
  have hstar' : conj x * y - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  linear_combination (1 - x * conj x) * hyy

/-- `Q` is purely imaginary. -/
theorem planeConjPoisson_re (x y : ℂ) : (planeConjPoisson x y).re = 0 := by
  rw [planeConjPoisson, div_ofReal_re]
  simp [mul_re]

/-- The series of `P + Q − 1/2π` in powers of `z = r ξ ȳ`. -/
theorem hasSum_planePoisson_add_planeConjPoisson {ξ y : ℂ} (hy : ‖y‖ = 1) {r : ℝ}
    (hz : ‖(r : ℂ) * (ξ * conj y)‖ < 1) (hxy : (r : ℂ) * ξ ≠ y) :
    HasSum (fun k : ℕ => 1 / (2 * Real.pi) * (2 * ((r : ℂ) * (ξ * conj y)) ^ (k + 1)))
      ((planePoisson (r * ξ) y : ℂ) + planeConjPoisson (r * ξ) y - 1 / (2 * Real.pi)) := by
  set z : ℂ := (r : ℂ) * (ξ * conj y) with hzdef
  have hyy : y * conj y = 1 := by rw [← ofReal_sq_norm, hy]; simp
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hz1 : 1 - z ≠ 0 := by
    intro h; rw [← sub_eq_zero.1 h, norm_one] at hz; exact lt_irrefl _ hz
  have hx : (r : ℂ) * ξ = z * y := by rw [hzdef]; linear_combination -(r : ℂ) * ξ * hyy
  have hG : HasSum (fun k : ℕ => z ^ (k + 1)) (z * (1 - z)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  convert (hG.mul_left 2).mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  rw [planePoisson_add_planeConjPoisson hy hxy, hx]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hzy : y - z * y ≠ 0 := by rw [← one_sub_mul]; exact mul_ne_zero hz1 hy0
  field_simp
  ring

/-- The point `r ξ ȳ` with `ξ, y` on the unit circle is `r e^{iθ}`, `cos θ = ⟨ξ, y⟩`. -/
theorem exists_mul_conj_eq_exp {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) :
    ∃ θ : ℝ, ξ * conj y = exp (θ * I) ∧ ξ.re * y.re + ξ.im * y.im = Real.cos θ ∧
      planeWedge ξ y = I * Real.sin θ := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (ξ * conj y)).1 (by
    rw [norm_mul, hξ, Complex.norm_conj, hy, one_mul])
  refine ⟨θ, hθ.symm, ?_, ?_⟩
  · have h := congrArg Complex.re hθ
    rw [exp_ofReal_mul_I_re] at h
    rw [h]; simp [mul_re]
  · have h := congrArg Complex.im hθ
    rw [exp_ofReal_mul_I_im] at h
    rw [h, planeWedge]
    apply Complex.ext
    · simp [mul_im]
    · simp [mul_im]
      ring

/-- **[BVA93, §2]**: `P(x, y) = (1/2π)(1 + ∑_{k≥1} 2 T_k(t) rᵏ)` for `x = rξ`, `0 ≤ r < 1`,
`ξ, y ∈ S¹`, `t = ⟨ξ, y⟩`. -/
theorem hasSum_planePoisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) :
    HasSum (fun k : ℕ => 1 / (2 * Real.pi) *
      (2 * (T ℝ ((k : ℤ) + 1)).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)))
      (planePoisson (r * ξ) y - 1 / (2 * Real.pi)) := by
  obtain ⟨θ, hθ, ht, -⟩ := exists_mul_conj_eq_exp hξ hy
  have hz : ‖(r : ℂ) * (ξ * conj y)‖ < 1 := by
    rw [norm_mul, norm_mul, hξ, Complex.norm_conj, hy, norm_real, Real.norm_of_nonneg hr0]
    simpa using hr
  have hxy : (r : ℂ) * ξ ≠ y := by
    intro h; rw [← h, norm_mul, hξ, norm_real, Real.norm_of_nonneg hr0] at hy; linarith
  have h := Complex.hasSum_re (hasSum_planePoisson_add_planeConjPoisson hy hz hxy)
  convert h using 1
  · funext k
    rw [ht, T_real_cos, hθ, mul_pow, ← Complex.exp_nat_mul, ← ofReal_pow]
    have : ((k + 1 : ℕ) : ℂ) * (θ * I) = (((k + 1 : ℕ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    have h2 : (1 / (2 * (Real.pi : ℂ)) * (2 * (((r ^ (k + 1) : ℝ) : ℂ) *
        exp ((((k + 1 : ℕ) * θ : ℝ) : ℂ) * I)))) = ((1 / (2 * Real.pi) * 2 * r ^ (k + 1) : ℝ) : ℂ) *
        exp ((((k + 1 : ℕ) * θ : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h2, re_ofReal_mul, exp_ofReal_mul_I_re]
    push_cast
    ring
  · simp [planeConjPoisson_re]

/-- **[BVA93, §2]**: `Q(x, y) = (1/2π) ∑_{k≥1} 2 U_{k−1}(t) rᵏ ξ ∧ y` for `x = rξ`, `0 ≤ r < 1`,
`ξ, y ∈ S¹`, `t = ⟨ξ, y⟩`. -/
theorem hasSum_planeConjPoisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) :
    HasSum (fun k : ℕ => ((1 / (2 * Real.pi) *
      (2 * (U ℝ k).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)) : ℝ) : ℂ) * planeWedge ξ y)
      (planeConjPoisson (r * ξ) y) := by
  obtain ⟨θ, hθ, ht, hw⟩ := exists_mul_conj_eq_exp hξ hy
  have hz : ‖(r : ℂ) * (ξ * conj y)‖ < 1 := by
    rw [norm_mul, norm_mul, hξ, Complex.norm_conj, hy, norm_real, Real.norm_of_nonneg hr0]
    simpa using hr
  have hxy : (r : ℂ) * ξ ≠ y := by
    intro h; rw [← h, norm_mul, hξ, norm_real, Real.norm_of_nonneg hr0] at hy; linarith
  have h := (Complex.hasSum_ofReal.2
    (Complex.hasSum_im (hasSum_planePoisson_add_planeConjPoisson hy hz hxy))).mul_left I
  convert h using 1
  · funext k
    rw [ht, hw, hθ, mul_pow, ← Complex.exp_nat_mul, ← ofReal_pow]
    have : ((k + 1 : ℕ) : ℂ) * (θ * I) = (((k + 1 : ℕ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    have h2 : (1 / (2 * (Real.pi : ℂ)) * (2 * (((r ^ (k + 1) : ℝ) : ℂ) *
        exp ((((k + 1 : ℕ) * θ : ℝ) : ℂ) * I)))) = ((1 / (2 * Real.pi) * 2 * r ^ (k + 1) : ℝ) : ℂ) *
        exp ((((k + 1 : ℕ) * θ : ℝ) : ℂ) * I) := by push_cast; ring
    have hU : Real.sin (((k + 1 : ℕ) : ℝ) * θ) = (U ℝ k).eval (Real.cos θ) * Real.sin θ := by
      rw [U_real_cos]; push_cast; ring_nf
    rw [h2, im_ofReal_mul, exp_ofReal_mul_I_im, hU]
    push_cast
    ring
  · apply Complex.ext
    · simp [planeConjPoisson_re]
    · simp

/-! ### The primitives `I_m` of [BVA93, §6] -/

/-- `A(r, t) = 1 − 2rt + r²`. -/
def conjPoissonA (r t : ℝ) : ℝ := 1 - 2 * r * t + r ^ 2

/-- The primitive `I_m(r, t) = ∫₀ʳ ρ^{m−2}/A(ρ, t)^{m/2} dρ` vanishing at `r = 0`. -/
def conjPoissonPrimitive (m : ℕ) (r t : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ρ ^ (m - 2) / conjPoissonA ρ t ^ ((m : ℝ) / 2)

theorem conjPoissonA_pos {t : ℝ} (ht : |t| < 1) (r : ℝ) : 0 < conjPoissonA r t := by
  have h : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 ht
  rw [conjPoissonA]; nlinarith [sq_nonneg (r - t)]

theorem continuous_conjPoissonA_rpow {t : ℝ} (ht : |t| < 1) (q : ℝ) :
    Continuous fun ρ => conjPoissonA ρ t ^ q :=
  (by unfold conjPoissonA; fun_prop : Continuous fun ρ => conjPoissonA ρ t).rpow_const
    fun ρ => Or.inl (conjPoissonA_pos ht ρ).ne'

theorem hasDerivAt_conjPoissonA_rpow_of_ne {t r : ℝ} (h0 : conjPoissonA r t ≠ 0) (q : ℝ) :
    HasDerivAt (fun ρ => conjPoissonA ρ t ^ q)
      ((2 * r - 2 * t) * q * conjPoissonA r t ^ (q - 1)) r := by
  have h : HasDerivAt (fun ρ => conjPoissonA ρ t) (2 * r - 2 * t) r := by
    have := (((hasDerivAt_id r).mul_const (2 * t)).const_sub 1).add (hasDerivAt_pow 2 r)
    convert this using 1
    · funext ρ; simp [conjPoissonA]; ring
    · simp; ring
  exact h.rpow_const (Or.inl h0)

theorem hasDerivAt_conjPoissonA_rpow {t : ℝ} (ht : |t| < 1) (q r : ℝ) :
    HasDerivAt (fun ρ => conjPoissonA ρ t ^ q)
      ((2 * r - 2 * t) * q * conjPoissonA r t ^ (q - 1)) r :=
  hasDerivAt_conjPoissonA_rpow_of_ne (conjPoissonA_pos ht r).ne' q

/-- **[BVA93, §6]**: `I₂ = (1/√(1 − t²)) arctan((r − t)/√(1 − t²))` is a primitive of `1/A`. -/
theorem hasDerivAt_conjPoissonPrimitive_two {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => 1 / √(1 - t ^ 2) * Real.arctan ((r - t) / √(1 - t ^ 2)))
      (1 / conjPoissonA r t) r := by
  have h1 : 0 < 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 h1
  have hss : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  have hA := conjPoissonA_pos ht r
  have := ((((hasDerivAt_id r).sub_const t).div_const (√(1 - t ^ 2))).arctan).const_mul
    (1 / √(1 - t ^ 2))
  have this' : HasDerivAt (fun r => 1 / √(1 - t ^ 2) * Real.arctan ((r - t) / √(1 - t ^ 2))) _ r :=
    this
  convert this' using 1
  unfold conjPoissonA at hA ⊢
  simp only [id]
  field_simp
  rw [hss]
  ring

/-- **[BVA93, §6]**: `I₃ = (rt − 1)/((1 − t²)√(1 − 2rt + r²))` is a primitive of `r/A^{3/2}`. -/
theorem hasDerivAt_conjPoissonPrimitive_three {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => (r * t - 1) / ((1 - t ^ 2) * √(conjPoissonA r t)))
      (r / conjPoissonA r t ^ ((3 : ℝ) / 2)) r := by
  have h1 : 0 < 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  have hA := conjPoissonA_pos ht r
  have hsA : 0 < √(conjPoissonA r t) := Real.sqrt_pos.2 hA
  have hss : √(conjPoissonA r t) ^ 2 = conjPoissonA r t := Real.sq_sqrt hA.le
  have h32 : conjPoissonA r t ^ ((3 : ℝ) / 2) = conjPoissonA r t * √(conjPoissonA r t) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hA,
      Real.rpow_one]
  have hd := hasDerivAt_conjPoissonA_rpow ht (1 / 2) r
  simp only [← Real.sqrt_eq_rpow] at hd
  have := (((hasDerivAt_id r).mul_const t).sub_const 1).div (hd.const_mul (1 - t ^ 2))
    (mul_pos h1 hsA).ne'
  have this' : HasDerivAt (fun r => (r * t - 1) / ((1 - t ^ 2) * √(conjPoissonA r t))) _ r := this
  convert this' using 1
  rw [h32, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hA.le,
    ← Real.sqrt_eq_rpow]
  simp only [id]
  field_simp
  rw [hss, conjPoissonA]
  ring

/-- `I_m` in the form `∫₀ʳ ρ^{m−2} A^{−m/2}`. -/
theorem conjPoissonPrimitive_eq {t : ℝ} (ht : |t| < 1) (m : ℕ) (r : ℝ) :
    conjPoissonPrimitive m r t =
      ∫ ρ in (0 : ℝ)..r, ρ ^ (m - 2) * conjPoissonA ρ t ^ (-((m : ℝ) / 2)) := by
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  simp only [Real.rpow_neg (conjPoissonA_pos ht ρ).le, div_eq_mul_inv]

/-- **[BVA93, §6]**: `∂_t I_m(r, t) = ∫₀ʳ m ρ^{m−1}/A^{m/2+1} dρ`, `m ≥ 2`, `|t| < 1`. -/
theorem hasDerivAt_conjPoissonPrimitive {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun s => conjPoissonPrimitive m r s)
      (∫ ρ in (0 : ℝ)..r, m * ρ ^ (m - 1) / conjPoissonA ρ t ^ ((m : ℝ) / 2 + 1)) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set ε := (1 - |t|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hball : ∀ s ∈ Metric.closedBall t ε, |s| < 1 := fun s hs => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s t
    linarith
  set p : ℝ := ((n + 2 : ℕ) : ℝ) / 2
  let F : ℝ → ℝ → ℝ := fun s ρ => ρ ^ n * conjPoissonA ρ s ^ (-p)
  let F' : ℝ → ℝ → ℝ := fun s ρ => (n + 2 : ℕ) * ρ ^ (n + 1) * conjPoissonA ρ s ^ (-p - 1)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Metric.closedBall t ε ×ˢ Set.univ) := by
    refine ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const (by unfold conjPoissonA; fun_prop) ?_)
    rintro ⟨s, ρ⟩ ⟨hs, -⟩
    exact Or.inl (conjPoissonA_pos (hball s hs) ρ).ne'
  obtain ⟨C, hC⟩ := (isCompact_closedBall t ε |>.prod
    (isCompact_uIcc (a := 0) (b := r))).exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  have hderiv : ∀ s ∈ Metric.closedBall t ε, ∀ ρ, HasDerivAt (fun s => F s ρ) (F' s ρ) s := by
    intro s hs ρ
    have hA : HasDerivAt (fun s => conjPoissonA ρ s) (-2 * ρ) s := by
      have := ((hasDerivAt_id s).const_mul (2 * ρ)).const_sub 1 |>.add_const (ρ ^ 2)
      convert this using 1
      · funext s; simp [conjPoissonA]
      · simp
    have := (hA.rpow_const (p := -p) (Or.inl (conjPoissonA_pos (hball s hs) ρ).ne')).const_mul
      (ρ ^ n)
    convert this using 1
    simp only [F', p]
    push_cast
    ring
  have hFc : ∀ s, |s| < 1 → Continuous (F s) := fun s hs =>
    (continuous_pow n).mul (continuous_conjPoissonA_rpow hs _)
  have hball_nhds := Metric.closedBall_mem_nhds t hε0
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := r) (F := F) (F' := F') (x₀ := t)
    (bound := fun _ => C) hball_nhds
    (Filter.mem_of_superset hball_nhds fun s hs =>
      ((hFc s (hball s hs)).continuousOn).aestronglyMeasurable measurableSet_uIoc)
    ((hFc t ht).intervalIntegrable _ _)
    (((continuous_const.mul (continuous_pow _)).mul
      (continuous_conjPoissonA_rpow ht _)).continuousOn.aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun ρ hρ s hs =>
      hC (s, ρ) ⟨hs, Set.uIoc_subset_uIcc hρ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ρ _ s hs => hderiv s hs ρ)
  have hFeq : (fun s => conjPoissonPrimitive (n + 2) r s) =ᶠ[nhds t]
      fun s => ∫ ρ in (0 : ℝ)..r, F s ρ :=
    Filter.mem_of_superset hball_nhds fun s hs => by
      simp only [Set.mem_ofPred_eq]
      rw [conjPoissonPrimitive_eq (hball s hs)]
      simp [F, p]
  refine (key.2.congr_of_eventuallyEq hFeq).congr_deriv ?_
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  simp only [F', p]
  rw [show -(((n + 2 : ℕ) : ℝ) / 2) - 1 = -(((n + 2 : ℕ) : ℝ) / 2 + 1) by ring,
    Real.rpow_neg (conjPoissonA_pos ht ρ).le]
  simp [div_eq_mul_inv]

/-- **[BVA93, §6]**: `I_m(0, t) = 0`. -/
theorem conjPoissonPrimitive_zero (m : ℕ) (t : ℝ) : conjPoissonPrimitive m 0 t = 0 :=
  intervalIntegral.integral_same

/-- **[BVA93, §6]**: `∂_r I_m(r, t) = r^{m−2}/A^{m/2}`, `|t| < 1`. -/
theorem hasDerivAt_conjPoissonPrimitive_right {t : ℝ} (ht : |t| < 1) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun r => conjPoissonPrimitive m r t)
      (r ^ (m - 2) / conjPoissonA r t ^ ((m : ℝ) / 2)) r :=
  (((continuous_pow _).div (continuous_conjPoissonA_rpow ht _) fun ρ =>
    (Real.rpow_pos_of_pos (conjPoissonA_pos ht ρ) _).ne').integral_hasStrictDerivAt 0 r).hasDerivAt

/-- **[BVA93, §6]**: the recurrence `I_{m+2} = (1/m)(m − 1 + t d/dt) I_m − (1/m) r^{m−1}/A^{m/2}`
for the primitives vanishing at `r = 0`, `m ≥ 2`, `|t| < 1`. -/
theorem conjPoissonPrimitive_add_two {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    conjPoissonPrimitive (m + 2) r t =
      1 / m * ((m - 1) * conjPoissonPrimitive m r t +
        t * deriv (fun s => conjPoissonPrimitive m r s) t) -
      1 / m * (r ^ (m - 1) / conjPoissonA r t ^ ((m : ℝ) / 2)) := by
  rw [(hasDerivAt_conjPoissonPrimitive hm ht r).deriv]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set p : ℝ := ((n + 2 : ℕ) : ℝ) / 2 with hp
  have hA := conjPoissonA_pos ht
  let B : ℝ → ℝ := fun ρ => conjPoissonA ρ t ^ (-p - 1)
  have hB : Continuous B := continuous_conjPoissonA_rpow ht _
  have hAB : ∀ ρ, conjPoissonA ρ t ^ (-p) = conjPoissonA ρ t * B ρ := fun ρ => by
    simp only [B]
    rw [Real.rpow_sub_one (hA ρ).ne']
    field_simp [(hA ρ).ne']
  have hdiv : ∀ ρ (a q : ℝ), a / conjPoissonA ρ t ^ q = a * conjPoissonA ρ t ^ (-q) :=
    fun ρ a q => by rw [Real.rpow_neg (hA ρ).le, div_eq_mul_inv]
  -- the three integrals in terms of `B`
  have e1 : conjPoissonPrimitive (n + 2 + 2) r t = ∫ ρ in (0 : ℝ)..r, ρ ^ (n + 2) * B ρ := by
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [hdiv, B]
    congr 2
    rw [hp]; push_cast; ring
  have e2 : conjPoissonPrimitive (n + 2) r t =
      ∫ ρ in (0 : ℝ)..r, ρ ^ n * (conjPoissonA ρ t * B ρ) := by
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [hdiv, ← hAB, hp]
    simp
  have e3 : (∫ ρ in (0 : ℝ)..r, ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 2 - 1) /
      conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)) =
      ∫ ρ in (0 : ℝ)..r, ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) * B ρ := by
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [hdiv, B, hp]
    congr 2
    ring
  have e4 : r ^ (n + 2 - 1) / conjPoissonA r t ^ (((n + 2 : ℕ) : ℝ) / 2) =
      r ^ (n + 1) * conjPoissonA r t ^ (-p) := by
    rw [hdiv, hp]
    rfl
  rw [e1, e2, e3, e4]
  -- the right-hand side as a function of `r` has derivative `ρ^{n+2} B(ρ)`
  set Φ : ℝ → ℝ := fun u => 1 / ((n + 2 : ℕ) : ℝ) *
      ((((n + 2 : ℕ) : ℝ) - 1) * (∫ ρ in (0 : ℝ)..u, ρ ^ n * (conjPoissonA ρ t * B ρ)) +
        t * ∫ ρ in (0 : ℝ)..u, ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) * B ρ) -
      1 / ((n + 2 : ℕ) : ℝ) * (u ^ (n + 1) * conjPoissonA u t ^ (-p)) with hΦ
  have hc1 : Continuous fun ρ => ρ ^ n * (conjPoissonA ρ t * B ρ) :=
    (continuous_pow n).mul
      ((by unfold conjPoissonA; fun_prop : Continuous fun ρ => conjPoissonA ρ t).mul hB)
  have hc2 : Continuous fun ρ => ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) * B ρ :=
    (continuous_const.mul (continuous_pow _)).mul hB
  have hd : ∀ u, HasDerivAt Φ (u ^ (n + 2) * B u) u := fun u => by
    have h1 := (hc1.integral_hasStrictDerivAt 0 u).hasDerivAt
    have h2 := (hc2.integral_hasStrictDerivAt 0 u).hasDerivAt
    have h3 := (hasDerivAt_pow (n + 1) u).mul (hasDerivAt_conjPoissonA_rpow ht (-p) u)
    have := (((h1.const_mul (((n + 2 : ℕ) : ℝ) - 1)).add (h2.const_mul t)).const_mul
      (1 / ((n + 2 : ℕ) : ℝ))).sub (h3.const_mul (1 / ((n + 2 : ℕ) : ℝ)))
    have this' : HasDerivAt Φ _ u := this
    convert this' using 1
    rw [hAB u, show conjPoissonA u t ^ (-p - 1) = B u from rfl, hp, Nat.add_sub_cancel]
    have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (fun u _ => hd u)
    (((continuous_pow _).mul hB).intervalIntegrable _ _)
  rw [this, hΦ0, sub_zero]

/-- `A(ρ, t) ≥ (1 − ρ)² > 0` for `|t| ≤ 1`, `0 ≤ ρ < 1`. -/
theorem conjPoissonA_pos_of_le {t ρ : ℝ} (ht : |t| ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    0 < conjPoissonA ρ t := by
  have h1 : t ≤ 1 := (abs_le.1 ht).2
  rw [conjPoissonA]
  nlinarith [mul_nonneg hρ0 (sub_nonneg.2 h1)]

/-- **[BVA93, §6]**, the identity behind the closed form of `Q_m`:
`m ∫₀ʳ (1 − ρ²) ρ^{m−2}/A^{m/2+1} dρ = 2 r^{m−1}/A(r)^{m/2} − (m − 2) F_m(r, t)`,
`m = n + 2`, `|t| ≤ 1`, `0 ≤ r < 1`. -/
theorem integral_conjPoissonKernel_eq {n : ℕ} {t r : ℝ} (ht : |t| ≤ 1) (hr0 : 0 ≤ r)
    (hr : r < 1) :
    ((n + 2 : ℕ) : ℝ) * ∫ ρ in (0 : ℝ)..r, (1 - ρ ^ 2) * ρ ^ n /
        conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1) =
      2 * (r ^ (n + 1) / conjPoissonA r t ^ (((n + 2 : ℕ) : ℝ) / 2)) -
        n * conjPoissonPrimitive (n + 2) r t := by
  set p : ℝ := ((n + 2 : ℕ) : ℝ) / 2 with hp
  have hI : Set.uIcc (0 : ℝ) r = Set.Icc 0 r := Set.uIcc_of_le hr0
  have hA : ∀ ρ ∈ Set.uIcc (0 : ℝ) r, 0 < conjPoissonA ρ t := fun ρ hρ => by
    rw [hI] at hρ
    exact conjPoissonA_pos_of_le ht hρ.1 (lt_of_le_of_lt hρ.2 hr)
  have hcA : Continuous fun ρ => conjPoissonA ρ t := by unfold conjPoissonA; fun_prop
  have hcont : ∀ q : ℝ, ContinuousOn (fun ρ => conjPoissonA ρ t ^ q) (Set.uIcc 0 r) :=
    fun q => hcA.continuousOn.rpow_const fun ρ hρ => Or.inl (hA ρ hρ).ne'
  -- `r^{n+1} A(r)^{−p}` by the fundamental theorem of calculus
  set D : ℝ → ℝ := fun ρ => ((n + 1 : ℕ) : ℝ) * ρ ^ n * conjPoissonA ρ t ^ (-p) +
    ρ ^ (n + 1) * ((2 * ρ - 2 * t) * -p * conjPoissonA ρ t ^ (-p - 1)) with hD
  have hDc : ContinuousOn D (Set.uIcc 0 r) :=
    ((continuousOn_const.mul (continuous_pow n).continuousOn).mul (hcont _)).add
      ((continuous_pow _).continuousOn.mul ((by fun_prop : Continuous fun ρ : ℝ =>
        (2 * ρ - 2 * t) * -p).continuousOn.mul (hcont _)))
  have hftc : ∫ ρ in (0 : ℝ)..r, D ρ = r ^ (n + 1) * conjPoissonA r t ^ (-p) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ =>
      ρ ^ (n + 1) * conjPoissonA ρ t ^ (-p)) (fun ρ hρ => ?_) (hDc.intervalIntegrable)]
    · simp
    · have := (hasDerivAt_pow (n + 1) ρ).mul
        (hasDerivAt_conjPoissonA_rpow_of_ne (hA ρ hρ).ne' (-p))
      convert this using 1
      simp [hD]
  have hdiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) r, ∀ a q : ℝ,
      a / conjPoissonA ρ t ^ q = a * conjPoissonA ρ t ^ (-q) := fun ρ hρ a q => by
    rw [Real.rpow_neg (hA ρ hρ).le, div_eq_mul_inv]
  have hprim : conjPoissonPrimitive (n + 2) r t =
      ∫ ρ in (0 : ℝ)..r, ρ ^ n * conjPoissonA ρ t ^ (-p) := by
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    simp only [hdiv ρ hρ, hp]
    simp
  have hcP : ContinuousOn (fun ρ => ρ ^ n * conjPoissonA ρ t ^ (-p)) (Set.uIcc 0 r) :=
    (continuous_pow n).continuousOn.mul (hcont _)
  rw [hprim, div_eq_mul_inv, ← Real.rpow_neg (hA r Set.right_mem_uIcc).le, ← hftc,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hDc.intervalIntegrable).const_mul 2) ((hcP.intervalIntegrable).const_mul _)]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  have hA0 := (hA ρ hρ).ne'
  have hAB : conjPoissonA ρ t ^ (-p) = conjPoissonA ρ t * conjPoissonA ρ t ^ (-p - 1) := by
    rw [Real.rpow_sub_one hA0]; field_simp
  simp only [hD, hdiv ρ hρ, hAB]
  rw [show -(p + 1) = -p - 1 by ring, hp]
  unfold conjPoissonA
  push_cast
  ring

end ClassicalAnalysis
