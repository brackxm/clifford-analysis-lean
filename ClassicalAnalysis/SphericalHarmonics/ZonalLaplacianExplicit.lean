/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauer
public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators
public import ClassicalAnalysis.PotentialTheory.NewtonianPotential
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The Laplacian of `C_k^λ(w)|x|^ℓ`, explicitly

The explicit computations of [ADW21, §2, p. 8 and Appendix A, pp. 21–22], on a finite-dimensional
real inner product space `E` of dimension `N` (coordinate forms on `ℝᴺ = EuclideanSpace ℝ (Fin N)`
with `∂_{x_i}` the derivative along `eᵢ`), `w = ⟨x, y⟩/(|x||y|)`, off the origin (where the
expressions are undefined), with `C_m = 0` for `m < 0`:

* `fderiv_norm_rpow_apply`: `∂_e|x|^α = α⟨x, e⟩|x|^{α−2}` [ADW21, p. 8];
* `fderiv_inner_div_norm_mul_norm_apply`, `fderiv_inner_div_norm_mul_norm_single`: (2.1);
* `fderiv_fderiv_inner_div_norm_mul_norm_apply`, `fderiv_fderiv_inner_div_norm_mul_norm_single`:
  (A.1) corrected, `∂²_{x_i}w = (−2x_iy_i − ⟨x, y⟩ + 3⟨x, y⟩x_i²/|x|²)/(|x|³|y|)`; the printed
  `−3x_iy_i` is refuted by `not_forall_fderiv_fderiv_inner_div_norm_mul_norm_single_printed`;
* `fderiv_inner_div_norm_mul_norm_single_sq`: (A.2);
* `fderiv_gegenbauer_mul_norm_pow_apply`/`_single` and
  `fderiv_fderiv_gegenbauer_mul_norm_pow_apply`/`_single`: the first and (corrected) second
  partial derivatives of `C_k^λ(w)|x|^ℓ` [ADW21, p. 21]
  (`not_forall_fderiv_fderiv_gegenbauer_mul_norm_pow_single_printed`);
* `laplacian_eval_inner_div_mul_norm_rpow`: for any polynomial `f` and real `α`,
  `Δₓ[f(w)|x|^α] = |x|^{α−2}(α(α + N − 2)f(w) + (1 − w²)f''(w) − (N − 1)wf'(w))`;
* `laplacian_gegenbauer_mul_norm_pow`: **the key formula** [ADW21, p. 22],
  `Δₓ[C_k^λ(w)|x|^ℓ] = |x|^{ℓ−2}{2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w) + (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)}`
  for every `ℓ ∈ ℕ`, `k ∈ ℕ` and real `λ`, with the intermediate lines of the display
  (`laplacian_gegenbauer_mul_norm_pow_eq_sum_partials` (corrected, refuted as printed by
  `not_forall_laplacian_gegenbauer_mul_norm_pow_printed`), `_eq_sum`, `_eq_ode`,
  `_eq_one_eleven`).

The second derivatives are computed in a direction `e` from product forms of `w` and `|x|^α`
(`|x|^α` through `hasFDerivAt_norm_sq_rpow`), and the Laplacian is their trace
over an orthonormal basis (`laplacian_eq_sum_fderiv_fderiv`).  The Gegenbauer identities used are
(1.7), the Gegenbauer equation and (1.11), the latter from
`derivative_gegenbauerPolynomial_succ_eq` and `gegenbauerPolynomial_succ_mul_eq`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Polynomial

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem sq_rpow_half (z : E) (β : ℝ) : (‖z‖ ^ 2) ^ (β / 2) = ‖z‖ ^ β := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ E] in
private theorem rpow_eq_div {x : E} (hx : x ≠ 0) (a : ℝ) (m : ℕ) :
    ‖x‖ ^ (a - m) = ‖x‖ ^ a / ‖x‖ ^ m := by
  rw [Real.rpow_sub (norm_pos_iff.2 hx), Real.rpow_natCast]

omit [InnerProductSpace ℝ E] in
private theorem rpow_neg_eq_inv {x : E} (m : ℕ) : ‖x‖ ^ (-(m : ℝ)) = (‖x‖ ^ m)⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]

/-- **The derivative of `|x|^α`** [ADW21, §2, p. 8]: off the origin, `∇|x|^α = α|x|^{α−2} x`. -/
theorem hasFDerivAt_norm_rpow_of_ne_zero (α : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖ ^ α) ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x) x := by
  have h := hasFDerivAt_norm_sq_rpow (α / 2) hx
  simp only [sq_rpow_half] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [show α / 2 - 1 = (α - 2) / 2 by ring, sq_rpow_half]
  simp only [innerSL_apply_apply, smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  ring

/-- **[ADW21, §2, p. 8]**: `∂_e |x|^α = α⟨x, e⟩|x|^{α−2}`, off the origin. -/
theorem fderiv_norm_rpow_apply (α : ℝ) {x : E} (hx : x ≠ 0) (e : E) :
    fderiv ℝ (fun z : E => ‖z‖ ^ α) x e = α * inner ℝ x e * ‖x‖ ^ (α - 2) := by
  rw [(hasFDerivAt_norm_rpow_of_ne_zero α hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_inner_left' (v z : E) :
    HasFDerivAt (fun z : E => inner ℝ z v) (innerSL ℝ v) z := by
  have : (fun z : E => inner ℝ z v) = fun z => innerSL ℝ v z := by
    funext z; simp [real_inner_comm]
  rw [this]
  exact (innerSL ℝ v).hasFDerivAt

private theorem inner_div_eq (x y : E) :
    inner ℝ x y / (‖x‖ * ‖y‖) = inner ℝ x y * ‖x‖ ^ (-1 : ℝ) * ‖y‖⁻¹ := by
  rw [Real.rpow_neg_one, div_eq_mul_inv, mul_inv, mul_assoc]

/-- The gradient of `w = ⟨x, y⟩/(|x||y|)` in `x` [ADW21, (2.1), p. 8]:
`∇ₓw = y/(|x||y|) − ⟨x, y⟩ x/(|x|³|y|)`. -/
theorem hasFDerivAt_inner_div_norm_mul_norm {x : E} (hx : x ≠ 0) (y : E) :
    HasFDerivAt (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖))
      (innerSL ℝ ((‖x‖ * ‖y‖)⁻¹ • y - (inner ℝ x y / (‖x‖ ^ 3 * ‖y‖)) • x)) x := by
  simp only [inner_div_eq]
  have h := ((hasFDerivAt_inner_left' y x).mul
    (hasFDerivAt_norm_rpow_of_ne_zero (-1) hx)).mul_const ‖y‖⁻¹
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_eq_inv, Real.rpow_neg_one]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm v y, real_inner_comm v x]
  field_simp
  ring

/-! ## The general second directional derivative -/

/-- `w` as a product, for the derivatives. -/
private def wq (y z : E) : ℝ := inner ℝ z y * ‖z‖ ^ (-1 : ℝ) * ‖y‖⁻¹

/-- `∂_e w` as a product. -/
private def dW (y e z : E) : ℝ :=
  inner ℝ y e * ‖z‖ ^ (-1 : ℝ) * ‖y‖⁻¹ - inner ℝ z y * inner ℝ z e * ‖z‖ ^ (-3 : ℝ) * ‖y‖⁻¹

private theorem hasFDerivAt_wq (y : E) {z : E} (hz : z ≠ 0) :
    HasFDerivAt (wq y) (innerSL ℝ ((‖z‖ ^ (-1 : ℝ) * ‖y‖⁻¹) • y -
      (inner ℝ z y * ‖z‖ ^ (-3 : ℝ) * ‖y‖⁻¹) • z)) z := by
  have h := ((hasFDerivAt_inner_left' y z).mul
    (hasFDerivAt_norm_rpow_of_ne_zero (-1) hz)).mul_const ‖y‖⁻¹
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [show (-1 : ℝ) - 2 = -3 by norm_num]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm v y, real_inner_comm v z]
  ring

private theorem contDiffAt_wq (y : E) {z : E} (hz : z ≠ 0) : ContDiffAt ℝ 2 (wq y) z := by
  have h1 : ContDiff ℝ 2 (fun z : E => inner ℝ z y) := contDiff_id.inner ℝ contDiff_const
  exact (h1.contDiffAt.mul ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.2 hz))).mul
    contDiffAt_const

private theorem contDiffAt_F (f : ℝ[X]) (α : ℝ) (y : E) {z : E} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun z => f.eval (wq y z) * ‖z‖ ^ α) z := by
  have hf : ContDiff ℝ 2 (fun t : ℝ => f.eval t) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) f 2
  exact (hf.contDiffAt.comp z (contDiffAt_wq y hz)).mul
    ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.2 hz))

private theorem fderiv_F_apply (f : ℝ[X]) (α : ℝ) (y e : E) {z : E} (hz : z ≠ 0) :
    fderiv ℝ (fun z => f.eval (wq y z) * ‖z‖ ^ α) z e =
      (derivative f).eval (wq y z) * dW y e z * ‖z‖ ^ α +
        f.eval (wq y z) * (α * ‖z‖ ^ (α - 2) * inner ℝ z e) := by
  have h := ((f.hasDerivAt (wq y z)).comp_hasFDerivAt z (hasFDerivAt_wq y hz)).mul
    (hasFDerivAt_norm_rpow_of_ne_zero α hz)
  rw [HasFDerivAt.fderiv (f := fun z => f.eval (wq y z) * ‖z‖ ^ α) h]
  simp only [dW, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real, Function.comp_apply]
  ring

/-- The second directional derivative of `f(w)|x|^α`, in product form. -/
private theorem fderiv_fderiv_F_apply (f : ℝ[X]) (α : ℝ) {y : E} (hy : y ≠ 0) (e : E) {x : E}
    (hx : x ≠ 0) :
    fderiv ℝ (fun z => fderiv ℝ (fun z => f.eval (wq y z) * ‖z‖ ^ α) z e) x e =
      (derivative (derivative f)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ α *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y * inner ℝ x e / (‖x‖ ^ 3 * ‖y‖)) ^ 2 +
        2 * α * (derivative f).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ α / ‖x‖ ^ 2 *
          inner ℝ x e *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y * inner ℝ x e / (‖x‖ ^ 3 * ‖y‖)) +
        (derivative f).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ α *
          ((-2 * inner ℝ x e * inner ℝ y e - inner ℝ x y * ‖e‖ ^ 2 +
            3 * inner ℝ x y * inner ℝ x e ^ 2 / ‖x‖ ^ 2) / (‖x‖ ^ 3 * ‖y‖)) +
        f.eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (α * (α - 2) * ‖x‖ ^ α / ‖x‖ ^ 4 * inner ℝ x e ^ 2 +
            α * ‖x‖ ^ α / ‖x‖ ^ 2 * ‖e‖ ^ 2) := by
  have hev : (fun z => fderiv ℝ (fun z => f.eval (wq y z) * ‖z‖ ^ α) z e) =ᶠ[𝓝 x]
      fun z => (derivative f).eval (wq y z) * dW y e z * ‖z‖ ^ α +
        f.eval (wq y z) * (α * ‖z‖ ^ (α - 2) * inner ℝ z e) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact fderiv_F_apply f α y e hz
  rw [hev.fderiv_eq]
  have hw := hasFDerivAt_wq y hx
  have hf1 := ((derivative f).hasDerivAt (wq y x)).comp_hasFDerivAt x hw
  have hf0 := (f.hasDerivAt (wq y x)).comp_hasFDerivAt x hw
  have hie := hasFDerivAt_inner_left' e x
  have hiy := hasFDerivAt_inner_left' y x
  have hdW := (((hasFDerivAt_norm_rpow_of_ne_zero (-1) hx).const_mul (inner ℝ y e)).mul_const
    ‖y‖⁻¹).sub (((hiy.mul hie).mul (hasFDerivAt_norm_rpow_of_ne_zero (-3) hx)).mul_const ‖y‖⁻¹)
  have hG := ((hf1.mul hdW).mul (hasFDerivAt_norm_rpow_of_ne_zero α hx)).add
    (hf0.mul (((hasFDerivAt_norm_rpow_of_ne_zero (α - 2) hx).const_mul α).mul hie))
  rw [HasFDerivAt.fderiv (f := fun z => (derivative f).eval (wq y z) * dW y e z * ‖z‖ ^ α +
        f.eval (wq y z) * (α * ‖z‖ ^ (α - 2) * inner ℝ z e)) hG]
  simp only [wq, add_apply, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, Function.comp_apply, Pi.mul_apply,
    Pi.sub_apply, real_inner_self_eq_norm_sq]
  have h1 : ‖x‖ ^ (-1 : ℝ) = ‖x‖⁻¹ := Real.rpow_neg_one _
  have h3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_eq_inv]
  have h5 : ‖x‖ ^ (-5 : ℝ) = (‖x‖ ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, rpow_neg_eq_inv]
  have h2 : ‖x‖ ^ (α - 2) = ‖x‖ ^ α / ‖x‖ ^ 2 := by exact_mod_cast rpow_eq_div hx α 2
  have h4 : ‖x‖ ^ (α - 4) = ‖x‖ ^ α / ‖x‖ ^ 4 := by exact_mod_cast rpow_eq_div hx α 4
  rw [show (-1 : ℝ) - 2 = -3 by norm_num, show (-3 : ℝ) - 2 = -5 by norm_num,
    show α - 2 - 2 = α - 4 by ring, h1, h3, h5, h2, h4]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [div_eq_mul_inv (inner ℝ x y), mul_inv, mul_assoc (inner ℝ x y)]
  generalize ‖x‖ ^ α = P
  field_simp
  ring

private theorem fderiv_fderiv_apply_eq {F : E → ℝ} {x : E}
    (h : DifferentiableAt ℝ (fderiv ℝ F) x) (v : E) :
    fderiv ℝ (fderiv ℝ F) x v v = fderiv ℝ (fun z => fderiv ℝ F z v) x v := by
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

private theorem fun_eq_wq (f : ℝ[X]) (α : ℝ) (y : E) :
    (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ α) =
      fun z => f.eval (wq y z) * ‖z‖ ^ α := by
  funext z
  rw [inner_div_eq]
  rfl

/-! ## The derivatives of `w` -/

/-- **[ADW21, (2.1), p. 8]** in a direction `e`: off the origin,
`∂_e w = ⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|)`. -/
theorem fderiv_inner_div_norm_mul_norm_apply {x : E} (hx : x ≠ 0) (y e : E) :
    fderiv ℝ (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖)) x e =
      inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y * inner ℝ x e / (‖x‖ ^ 3 * ‖y‖) := by
  rw [(hasFDerivAt_inner_div_norm_mul_norm hx y).fderiv]
  simp only [innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- **[ADW21, (A.1), p. 21]**, corrected, in a direction `e`: for `x ≠ 0`, `y ≠ 0`,
`∂_e² w = (−2⟨x, e⟩⟨y, e⟩ − ⟨x, y⟩|e|² + 3⟨x, y⟩⟨x, e⟩²/|x|²)/(|x|³|y|)`. -/
theorem fderiv_fderiv_inner_div_norm_mul_norm_apply {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖)) z e) x e =
      (-2 * inner ℝ x e * inner ℝ y e - inner ℝ x y * ‖e‖ ^ 2 +
        3 * inner ℝ x y * inner ℝ x e ^ 2 / ‖x‖ ^ 2) / (‖x‖ ^ 3 * ‖y‖) := by
  have hfun : (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖)) =
      fun z => (X : ℝ[X]).eval (wq y z) * ‖z‖ ^ (0 : ℝ) := by
    funext z
    rw [eval_X, Real.rpow_zero, mul_one, inner_div_eq]
    rfl
  rw [hfun, fderiv_fderiv_F_apply X 0 hy e hx]
  simp

/-! ## The derivatives of `C_k^λ(w)|x|^ℓ` -/

/-! ## The Laplacian of `f(w)|x|^α` -/

variable [FiniteDimensional ℝ E]

/-- **The Laplacian of `f(w)|x|^α`**, `w = ⟨x, y⟩/(|x||y|)`, for a polynomial `f`, off the origin
(the computation of [ADW21, Appendix A, p. 22] for a general profile): with `N = dim E`,
`Δₓ[f(w)|x|^α] = |x|^{α−2}(α(α + N − 2) f(w) + (1 − w²) f''(w) − (N − 1) w f'(w))`. -/
theorem laplacian_eval_inner_div_mul_norm_rpow (f : ℝ[X]) (α : ℝ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ α) x =
      ‖x‖ ^ (α - 2) * (α * (α + Module.finrank ℝ E - 2) *
          f.eval (inner ℝ x y / (‖x‖ * ‖y‖)) +
        (1 - (inner ℝ x y / (‖x‖ * ‖y‖)) ^ 2) *
          (derivative (derivative f)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) -
        (Module.finrank ℝ E - 1) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (derivative f).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := by
  rw [fun_eq_wq, laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E)]
  set b := stdOrthonormalBasis ℝ E
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z => f.eval (wq y z) * ‖z‖ ^ α)) x :=
    ((contDiffAt_F f α y hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  set t := inner ℝ x y / (‖x‖ * ‖y‖) with ht
  set f0 := f.eval t
  set f1 := (derivative f).eval t
  set f2 := (derivative (derivative f)).eval t
  set P := ‖x‖ ^ α with hP
  set r := ‖x‖ with hr
  set s := ‖y‖ with hs
  set q := inner ℝ x y with hq
  have hr0 : r ≠ 0 := norm_ne_zero_iff.2 hx
  have hs0 : s ≠ 0 := norm_ne_zero_iff.2 hy
  have hterm : ∀ i, fderiv ℝ (fderiv ℝ (fun z => f.eval (wq y z) * ‖z‖ ^ α)) x (b i) (b i) =
      (f2 * P * q ^ 2 / (r ^ 6 * s ^ 2) - 2 * α * f1 * P * q / (r ^ 5 * s) +
          3 * f1 * P * q / (r ^ 5 * s) + f0 * α * (α - 2) * P / r ^ 4) *
          (inner ℝ x (b i) * inner ℝ (b i) x) +
        (-2 * f2 * P * q / (r ^ 4 * s ^ 2) + 2 * α * f1 * P / (r ^ 3 * s) -
          2 * f1 * P / (r ^ 3 * s)) * (inner ℝ x (b i) * inner ℝ (b i) y) +
        f2 * P / (r ^ 2 * s ^ 2) * (inner ℝ y (b i) * inner ℝ (b i) y) +
        (-f1 * P * q / (r ^ 3 * s) + f0 * α * P / r ^ 2) := by
    intro i
    rw [fderiv_fderiv_apply_eq hd, fderiv_fderiv_F_apply f α hy (b i) hx, b.orthonormal.1 i,
      real_inner_comm (b i) x, real_inner_comm (b i) y]
    field_simp
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hr, ← hs, ← hq,
    show r ^ (α - 2) = P / r ^ 2 by exact_mod_cast rpow_eq_div hx α 2, ht]
  field_simp
  ring

/-! ## Gegenbauer identities at a point -/

/-- [ADW21, (1.7), p. 6] at a point, with `C_{−1} = 0`. -/
private theorem eval_derivative_gegenbauer (μ : ℝ) (k : ℕ) (t : ℝ) :
    (derivative (gegenbauerPolynomial μ k)).eval t =
      2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval t else 0) := by
  rcases k with _ | n
  · simp
  · rw [derivative_gegenbauerPolynomial]
    simp

/-- (1.7) twice, with `C_{−1} = C_{−2} = 0`. -/
private theorem eval_derivative_derivative_gegenbauer (μ : ℝ) (k : ℕ) (t : ℝ) :
    (derivative (derivative (gegenbauerPolynomial μ k))).eval t =
      2 * μ * (2 * μ + 2) *
        (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval t else 0) := by
  rcases k with _ | _ | n
  · simp
  · simp
  · rw [derivative_gegenbauerPolynomial, derivative_C_mul, derivative_gegenbauerPolynomial,
      show μ + 1 + 1 = μ + 2 by ring]
    simp
    ring

/-- [ADW21, (1.11), p. 6] at a point, with `C_{−1} = C_{−2} = 0`:
`2λ t C_{k−1}^{λ+1}(t) − k C_k^λ(t) = 2λ C_{k−2}^{λ+1}(t)`, in the form
`t (C_k^λ)'(t) − k C_k^λ(t) = 2λ C_{k−2}^{λ+1}(t)`. -/
private theorem eval_gegenbauer_one_eleven (μ : ℝ) (k : ℕ) (t : ℝ) :
    t * (derivative (gegenbauerPolynomial μ k)).eval t - k * (gegenbauerPolynomial μ k).eval t =
      2 * μ * (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval t else 0) := by
  rcases k with _ | n
  · simp
  have h1 := congrArg (eval t) (derivative_gegenbauerPolynomial_succ_eq μ n)
  have h2 := congrArg (eval t) (gegenbauerPolynomial_succ_mul_eq μ n)
  have h3 := eval_derivative_gegenbauer μ n t
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow] at h1 h2
  have h : 2 * μ * (if 2 ≤ n + 1 then (gegenbauerPolynomial (μ + 1) (n + 1 - 2)).eval t else 0) =
      (derivative (gegenbauerPolynomial μ n)).eval t := by
    rw [h3]
    rcases n with _ | m
    · simp
    · simp
  rw [h]
  push_cast
  linear_combination t * h1 - h2

/-! ## The Laplacian of `C_k^λ(w)|x|^ℓ` -/

omit [FiniteDimensional ℝ E] in
private theorem fun_eq_rpow (f : ℝ[X]) (ℓ : ℕ) (y : E) :
    (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) =
      fun z => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ (ℓ : ℝ) := by
  funext z
  rw [Real.rpow_natCast]

omit [FiniteDimensional ℝ E] in
/-- `f(w)|x|^ℓ` is `C²` off the origin, for a polynomial `f`. -/
theorem contDiffAt_eval_inner_div_mul_norm_pow (f : ℝ[X]) (ℓ : ℕ) (y : E) {x : E}
    (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x := by
  rw [fun_eq_rpow, fun_eq_wq]
  exact contDiffAt_F f ℓ y hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem zpow_nat_sub_eq_div {x : E} (hx : x ≠ 0) (ℓ m : ℕ) :
    ‖x‖ ^ ((ℓ : ℤ) - m) = ‖x‖ ^ ℓ / ‖x‖ ^ m := by
  rw [zpow_sub₀ (norm_ne_zero_iff.2 hx), zpow_natCast, zpow_natCast]

/-- `Δₓ[f(w)|x|^ℓ]` for `ℓ ∈ ℕ`. -/
private theorem laplacian_eval_mul_norm_pow (f : ℝ[X]) (ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * ((ℓ : ℝ) * (ℓ + Module.finrank ℝ E - 2) *
          f.eval (inner ℝ x y / (‖x‖ * ‖y‖)) +
        (1 - (inner ℝ x y / (‖x‖ * ‖y‖)) ^ 2) *
          (derivative (derivative f)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) -
        (Module.finrank ℝ E - 1) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (derivative f).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := by
  rw [fun_eq_rpow, laplacian_eval_inner_div_mul_norm_rpow f _ hx hy,
    show (ℓ : ℝ) - 2 = (((ℓ : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- **[ADW21, Appendix A, p. 22, second line of the first display]**: for `x ≠ 0`, `y ≠ 0`,
`ℓ ∈ ℕ`, with `C_m = 0` for `m < 0`,
`Δₓ[C_k^λ(w)|x|^ℓ] = ℓ(N + ℓ − 2)C_k^λ(w)|x|^{ℓ−2} + 2λ(1 − N)wC_{k−1}^{λ+1}(w)|x|^{ℓ−2}
+ 2λ(2λ + 2)(1 − w²)C_{k−2}^{λ+2}(w)|x|^{ℓ−2}`. -/
theorem laplacian_gegenbauer_mul_norm_pow_eq_sum (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ℓ * (Module.finrank ℝ E + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (1 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (2 * μ + 2) * (1 - (inner ℝ x y / (‖x‖ * ‖y‖)) ^ 2) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) := by
  rw [laplacian_eval_mul_norm_pow _ ℓ hx hy, eval_derivative_gegenbauer,
    eval_derivative_derivative_gegenbauer]
  ring

/-- **[ADW21, Appendix A, p. 22, last line of the first display]**, by the Gegenbauer equation:
`Δₓ[C_k^λ(w)|x|^ℓ] = 2λ(2λ + 2 − N)wC_{k−1}^{λ+1}(w)|x|^{ℓ−2}
+ [ℓ(N + ℓ − 2) − k(k + 2λ)]C_k^λ(w)|x|^{ℓ−2}` (printed with `n` for `N`). -/
theorem laplacian_gegenbauer_mul_norm_pow_eq_ode (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        (ℓ * (Module.finrank ℝ E + ℓ - 2) - k * (k + 2 * μ)) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) := by
  have hode := gegenbauerPolynomial_differentialEquation_eval μ k (inner ℝ x y / (‖x‖ * ‖y‖))
  rw [laplacian_eval_mul_norm_pow _ ℓ hx hy, eval_derivative_gegenbauer]
  rw [eval_derivative_gegenbauer] at hode
  linear_combination ‖x‖ ^ ((ℓ : ℤ) - 2) * hode

/-- **The key formula [ADW21, Appendix A, p. 22]**: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, any `λ`, with
`C_m = 0` for `m < 0`,
`Δₓ[C_k^λ(w)|x|^ℓ] = |x|^{ℓ−2}{2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w) + (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)}`. -/
theorem laplacian_gegenbauer_mul_norm_pow (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := by
  have hode := gegenbauerPolynomial_differentialEquation_eval μ k (inner ℝ x y / (‖x‖ * ‖y‖))
  have h11 := eval_gegenbauer_one_eleven μ k (inner ℝ x y / (‖x‖ * ‖y‖))
  rw [laplacian_eval_mul_norm_pow _ ℓ hx hy]
  linear_combination ‖x‖ ^ ((ℓ : ℤ) - 2) * hode +
    ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ + 2 - Module.finrank ℝ E) * h11

/-- **[ADW21, Appendix A, p. 22, the display after "thanks to formula (1.8)"]**:
`Δₓ[C_k^λ(w)|x|^ℓ] = |x|^{ℓ−2}{(2λ + 2 − N)(2λC_{k−2}^{λ+1}(w) + kC_k^λ(w))
+ (ℓ(N + ℓ − 2) − k(k + 2λ))C_k^λ(w)}`; the identity used is (1.11), not (1.8). -/
theorem laplacian_gegenbauer_mul_norm_pow_eq_one_eleven (μ : ℝ) (k ℓ : ℕ) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * ((2 * μ + 2 - Module.finrank ℝ E) *
          (2 * μ * (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            k * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) +
        (ℓ * (Module.finrank ℝ E + ℓ - 2) - k * (k + 2 * μ)) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := by
  rw [laplacian_gegenbauer_mul_norm_pow μ k ℓ hx hy]
  ring

omit [FiniteDimensional ℝ E] in
/-- **[ADW21, Appendix A, p. 21, the first partial derivative]** in a direction `e`: for `x ≠ 0`,
`ℓ ∈ ℕ`, with `C_{−1} = 0`,
`∂_e[C_k^λ(w)|x|^ℓ] = 2λC_{k−1}^{λ+1}(w)|x|^ℓ(⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|))
+ ℓC_k^λ(w)|x|^{ℓ−2}⟨x, e⟩`. -/
theorem fderiv_gegenbauer_mul_norm_pow_apply (μ : ℝ) (k ℓ : ℕ) {x : E} (hx : x ≠ 0) (y e : E) :
    fderiv ℝ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) *
        ‖z‖ ^ ℓ) x e =
      2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e := by
  rw [fun_eq_rpow, fun_eq_wq, fderiv_F_apply _ _ y e hx]
  have h1 : ‖x‖ ^ (-1 : ℝ) = ‖x‖⁻¹ := Real.rpow_neg_one _
  have h3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_eq_inv]
  have hw : wq y x = inner ℝ x y / (‖x‖ * ‖y‖) := (inner_div_eq x y).symm
  have h2 : ‖x‖ ^ ((ℓ : ℝ) - 2) = ‖x‖ ^ ℓ / ‖x‖ ^ 2 := by
    rw [← Real.rpow_natCast]; exact_mod_cast rpow_eq_div hx (ℓ : ℝ) 2
  have hz2 : ‖x‖ ^ ((ℓ : ℤ) - 2) = ‖x‖ ^ ℓ / ‖x‖ ^ 2 := by
    exact_mod_cast zpow_nat_sub_eq_div hx ℓ 2
  rw [dW, hw, h1, h3, h2, hz2, Real.rpow_natCast, eval_derivative_gegenbauer]
  ring

omit [FiniteDimensional ℝ E] in
/-- **[ADW21, Appendix A, p. 21, the second partial derivative]**, corrected, in a direction
`e`: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, with `C_m = 0` for `m < 0`, `∂_e²[C_k^λ(w)|x|^ℓ]` is
`2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(∂_e w)² + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}⟨x, e⟩∂_e w
+ 2λC_{k−1}^{λ+1}(w)|x|^ℓ(−⟨x,e⟩⟨y,e⟩/(|x|³|y|) − ⟨x,e⟩⟨y,e⟩/(|x|³|y|) − ⟨x,y⟩|e|²/(|x|³|y|)
+ 3⟨x,y⟩⟨x,e⟩²/(|x|⁵|y|)) + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}⟨x, e⟩∂_e w
+ C_k^λ(w)ℓ(ℓ − 2)|x|^{ℓ−4}⟨x, e⟩² + ℓC_k^λ(w)|x|^{ℓ−2}|e|²`,
`∂_e w = ⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|)`; the source prints `−2⟨x,e⟩⟨y,e⟩` for the
second `−⟨x,e⟩⟨y,e⟩` (`not_forall_fderiv_fderiv_gegenbauer_mul_norm_pow_single_printed`). -/
theorem fderiv_fderiv_gegenbauer_mul_norm_pow_apply (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) (e : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : E =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z e) x e =
      2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) ^ 2 +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (-(inner ℝ x e * inner ℝ y e) / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x e * inner ℝ y e / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x y * ‖e‖ ^ 2 / (‖x‖ ^ 3 * ‖y‖) +
            3 * inner ℝ x y * inner ℝ x e ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
          ‖x‖ ^ ((ℓ : ℤ) - 4) * inner ℝ x e ^ 2 +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * ‖e‖ ^ 2 := by
  have hz2 : ‖x‖ ^ ((ℓ : ℤ) - 2) = ‖x‖ ^ ℓ / ‖x‖ ^ 2 := by
    exact_mod_cast zpow_nat_sub_eq_div hx ℓ 2
  have hz4 : ‖x‖ ^ ((ℓ : ℤ) - 4) = ‖x‖ ^ ℓ / ‖x‖ ^ 4 := by
    exact_mod_cast zpow_nat_sub_eq_div hx ℓ 4
  rw [fun_eq_rpow, fun_eq_wq, fderiv_fderiv_F_apply _ _ hy e hx, Real.rpow_natCast,
    hz2, hz4, eval_derivative_gegenbauer,
    eval_derivative_derivative_gegenbauer]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  field_simp
  ring

/-! ### Coordinates -/

private theorem inner_single (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  simp [EuclideanSpace.inner_single_right]

private theorem norm_single (n : ℕ) (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 i

/-- **[ADW21, (2.1), p. 8]**: on `ℝᴺ`, for `x ≠ 0`,
`∂_{x_i} w = y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|)`. -/
theorem fderiv_inner_div_norm_mul_norm_single {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => inner ℝ z y / (‖z‖ * ‖y‖)) x
        (EuclideanSpace.single i 1) =
      y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i := by
  rw [fderiv_inner_div_norm_mul_norm_apply hx, inner_single, inner_single]
  ring

/-- **[ADW21, (A.1), p. 21]**, corrected: on `ℝᴺ`, for `x ≠ 0`, `y ≠ 0`,
`∂²_{x_i} w = (1/(|x|³|y|))(−2x_iy_i − ⟨x, y⟩ + 3⟨x, y⟩x_i²/|x|²)`. -/
theorem fderiv_fderiv_inner_div_norm_mul_norm_single {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (i : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        inner ℝ z y / (‖z‖ * ‖y‖)) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
      1 / (‖x‖ ^ 3 * ‖y‖) *
        (-2 * x i * y i - inner ℝ x y + 3 * inner ℝ x y * x i ^ 2 / ‖x‖ ^ 2) := by
  rw [fderiv_fderiv_inner_div_norm_mul_norm_apply hx hy, inner_single, inner_single, norm_single]
  ring

/-- **The misprint in [ADW21, (A.1), p. 21]**: the printed
`∂²_{x_i} w = (1/(|x|³|y|))(−3x_iy_i − ⟨x, y⟩ + 3⟨x, y⟩x_i²/|x|²)` fails at `x = y = e₀`
(where `∂²_{x_0} w = 0`); the coefficient is `−2`
(`fderiv_fderiv_inner_div_norm_mul_norm_single`). -/
theorem not_forall_fderiv_fderiv_inner_div_norm_mul_norm_single_printed (n : ℕ) :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)), x ≠ 0 → y ≠ 0 →
      fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          inner ℝ z y / (‖z‖ * ‖y‖)) z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) =
        1 / (‖x‖ ^ 3 * ‖y‖) *
          (-3 * x i * y i - inner ℝ x y + 3 * inner ℝ x y * x i ^ 2 / ‖x‖ ^ 2) := by
  intro h
  have he : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_single]; exact one_ne_zero)
  have h1 := h _ _ 0 he he
  rw [fderiv_fderiv_inner_div_norm_mul_norm_single he he, real_inner_self_eq_norm_sq,
    norm_single] at h1
  simp at h1

/-- **[ADW21, (A.2), p. 21]**: on `ℝᴺ`, for `x ≠ 0`,
`(∂_{x_i} w)² = (y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|))²
= (1/(|x||y|)²)(y_i² − 2⟨x, y⟩x_iy_i/|x|² + ⟨x, y⟩²x_i²/|x|⁴)`. -/
theorem fderiv_inner_div_norm_mul_norm_single_sq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => inner ℝ z y / (‖z‖ * ‖y‖)) x
        (EuclideanSpace.single i 1)) ^ 2 =
      (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 ∧
    (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 =
      1 / (‖x‖ * ‖y‖) ^ 2 * (y i ^ 2 - 2 * inner ℝ x y * (x i * y i) / ‖x‖ ^ 2 +
        inner ℝ x y ^ 2 * x i ^ 2 / ‖x‖ ^ 4) := by
  refine ⟨by rw [fderiv_inner_div_norm_mul_norm_single hx], ?_⟩
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rcases eq_or_ne ‖y‖ 0 with hs | hs
  · simp [hs]
  field_simp
  ring

/-- **[ADW21, Appendix A, p. 21, the first partial derivative]** on `ℝᴺ`: for `x ≠ 0`,
`∂_{x_i}[C_k^λ(w)|x|^ℓ] = 2λC_{k−1}^{λ+1}(w)|x|^ℓ(y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|))
+ ℓC_k^λ(w)|x|^{ℓ−2}x_i`. -/
theorem fderiv_gegenbauer_mul_norm_pow_single (μ : ℝ) (k ℓ : ℕ) {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x
        (EuclideanSpace.single i 1) =
      2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * x i := by
  rw [fderiv_gegenbauer_mul_norm_pow_apply μ k ℓ hx, inner_single, inner_single]

/-- **[ADW21, Appendix A, p. 21, the second partial derivative]**, corrected, on `ℝᴺ`: for
`x ≠ 0`, `y ≠ 0`, `∂²_{x_i}[C_k^λ(w)|x|^ℓ]` is the printed display with
`−x_iy_i/(|x|³|y|) − x_iy_i/(|x|³|y|)` for the printed `−x_iy_i/(|x|³|y|) − 2x_iy_i/(|x|³|y|)`:
`2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(∂_{x_i}w)² + (2λ)ℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}x_i∂_{x_i}w
+ 2λC_{k−1}^{λ+1}(w)|x|^ℓ(−x_iy_i/(|x|³|y|) − x_iy_i/(|x|³|y|) − ⟨x, y⟩/(|x|³|y|)
+ 3⟨x, y⟩x_i²/(|x|⁵|y|)) + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}x_i∂_{x_i}w
+ C_k^λ(w)ℓ(ℓ − 2)|x|^{ℓ−4}x_i² + ℓC_k^λ(w)|x|^{ℓ−2}`. -/
theorem fderiv_fderiv_gegenbauer_mul_norm_pow_single (μ : ℝ) (k ℓ : ℕ) {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (i : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (-(x i * y i) / (‖x‖ ^ 3 * ‖y‖) - x i * y i / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) + 3 * inner ℝ x y * x i ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
          ‖x‖ ^ ((ℓ : ℤ) - 4) * x i ^ 2 +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) := by
  rw [fderiv_fderiv_gegenbauer_mul_norm_pow_apply μ k ℓ hx hy, inner_single, inner_single,
    norm_single]
  ring

/-- **The misprint in the second partial derivative of [ADW21, Appendix A, p. 21]**: with the
printed `−x_iy_i/(|x|³|y|) − 2x_iy_i/(|x|³|y|)` the display fails at `x = y = e₀`, `λ = 1`,
`k = 1`, `ℓ = 0` (where `∂²_{x_0}[C_1^1(w)] = 0` and the printed right side is `−2`). -/
theorem not_forall_fderiv_fderiv_gegenbauer_mul_norm_pow_single_printed (n : ℕ) :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      x ≠ 0 → y ≠ 0 →
      fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z
            (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
        2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 +
          2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
          2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (-(x i * y i) / (‖x‖ ^ 3 * ‖y‖) - 2 * (x i * y i) / (‖x‖ ^ 3 * ‖y‖) -
              inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) + 3 * inner ℝ x y * x i ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
          2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
            ‖x‖ ^ ((ℓ : ℤ) - 4) * x i ^ 2 +
          ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) := by
  intro h
  have he : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_single]; exact one_ne_zero)
  have h1 := h 1 1 0 _ _ 0 he he
  rw [fderiv_fderiv_gegenbauer_mul_norm_pow_single 1 1 0 he he, real_inner_self_eq_norm_sq,
    norm_single] at h1
  norm_num at h1

/-- **[ADW21, Appendix A, p. 22, first line of the first display]**, corrected: summing the second
partial derivatives,
`Δₓ[C_k^λ(w)|x|^ℓ] = NℓC_k^λ(w)|x|^{ℓ−2} + ℓ(ℓ − 2)C_k^λ(w)|x|^{ℓ−2}
+ 2λC_{k−1}^{λ+1}(w)|x|^{ℓ−2}(⟨x, y⟩/(|x||y|))(1 − N)
+ 2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(1/|x|² − ⟨x, y⟩²/(|x|⁴|y|²))`; the source prints `|x|^ℓ` for
`|x|^{ℓ−2}` in the third term (`not_forall_laplacian_gegenbauer_mul_norm_pow_printed`). -/
theorem laplacian_gegenbauer_mul_norm_pow_eq_sum_partials (μ : ℝ) (k ℓ : ℕ) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      Module.finrank ℝ E * ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) +
        ℓ * (ℓ - 2) * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) *
          (inner ℝ x y / (‖x‖ * ‖y‖)) * (1 - Module.finrank ℝ E) +
        2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (1 / ‖x‖ ^ 2 - inner ℝ x y ^ 2 / (‖x‖ ^ 4 * ‖y‖ ^ 2)) := by
  rw [laplacian_gegenbauer_mul_norm_pow_eq_sum μ k ℓ hx hy]
  have hz2 : ‖x‖ ^ ((ℓ : ℤ) - 2) = ‖x‖ ^ ℓ / ‖x‖ ^ 2 := by
    exact_mod_cast zpow_nat_sub_eq_div hx ℓ 2
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [hz2]
  field_simp
  ring

/-- **The misprint in the first line of the Laplacian display of [ADW21, Appendix A, p. 22]**:
with the printed factor `|x|^ℓ` (for `|x|^{ℓ−2}`) in the third term the line fails on `ℝ²` at
`x = 2e₀`, `y = e₀`, `λ = 1`, `k = 1`, `ℓ = 0`. -/
theorem not_forall_laplacian_gegenbauer_mul_norm_pow_printed :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin 2)), x ≠ 0 → y ≠ 0 →
      Δ (fun z : EuclideanSpace ℝ (Fin 2) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) * ℓ *
            (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
          ℓ * (ℓ - 2) * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) +
          2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (inner ℝ x y / (‖x‖ * ‖y‖)) * (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) +
          2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (1 / ‖x‖ ^ 2 - inner ℝ x y ^ 2 / (‖x‖ ^ 4 * ‖y‖ ^ 2)) := by
  intro h
  have hne : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := norm_single 2 0
  have he : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hne]; exact one_ne_zero)
  have h2e : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    smul_ne_zero two_ne_zero he
  have h1 := h 1 1 0 _ _ h2e he
  rw [laplacian_gegenbauer_mul_norm_pow_eq_sum_partials 1 1 0 h2e he, inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, hne] at h1
  norm_num at h1

end ClassicalAnalysis
