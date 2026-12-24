/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.ZonalLadder
public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators
public import ClassicalAnalysis.PotentialTheory.NewtonianPotential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Zonal harmonics from iterated Laplacians of Chebyshev kernels

The scalar computations of [ADW21, §5, pp. 18–20], Clifford-free, on a finite-dimensional real
inner product space `E` of dimension `N = n + 1`, with `w = ⟨x, y⟩/(|x||y|)`.  The scalar part
`((x y^c)^{−k})₀` of the paravector power is the Chebyshev kernel `|x|^{−k}|y|^{−k} T_k(w)`
(`solidChebyshevInv`); the identification with the Clifford power is not made here.

* `⟨x, y⟩/|x|^{n+1} = 1/(1 − n) ⟨y, ∇ₓ⟩K[1](x)`, `n ≠ 1`
  (`inner_div_norm_pow_eq_dirDeriv_realKelvin_one`).
* `((x y^c)^{−k})₀ = |y|^{−2(k−1)} (−1)^{k−1}/(k − 1)! ⟨y, ∇ₓ⟩^{k−1}[⟨x, y⟩/(|x|²|y|²)]`
  (`solidChebyshevInv_succ_eq_dirDeriv_iterate`): along `t ↦ x + ty` the function
  `⟨x, y⟩/(|x|²|y|²)` is `Re (c + t|y|)⁻¹/|y|` with `c = |x| e^{iθ}`, `cos θ = w`, a geometric
  series in `t` whose coefficients are `Re c^{−(k+1)} = |x|^{−(k+1)} T_{k+1}(w)`.
* For `n = 2m + 1` odd: `Δ(⟨y, x⟩(|x|²)^a) = 2a(2a + N)⟨y, x⟩(|x|²)^{a−1}`
  (`laplacian_inner_mul_norm_sq_rpow`), hence `Δᵐ [⟨x, y⟩/|x|²] = (−4)ᵐ (m!)² ⟨x, y⟩/|x|^{n+1}`
  (`laplacian_iterate_inner_div_norm_sq`); `Δᵐ` commutes with `⟨y, ∇⟩ʲ` off the origin
  (`laplacian_iterate_dirDeriv_iterate_eqOn`).
* **(5.1) and Theorem 5.1, corrected** (`realKelvin_laplacian_iterate_solidChebyshevInv`,
  `realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal`): for `n = 2m + 1`, `m ≥ 1`,
  `k ≥ 1`, `x ≠ 0`, `y ≠ 0`,
  `K[Δᵐ ((x y^c)^{−k})₀] = |y|^{−2k} (−4)ᵐ(m!)²/(n − 1) (−1)ᵏ/(k − 1)! (K⟨y, ∇ₓ⟩K)ᵏ[1]` and
  `K[Δᵐ ((x y^{−1})^{−k})₀] = (−4)ᵐ (m!)² k/(2k + n − 1) Z_k^m(x, y)`; the case `m = 0`
  (`n = 1`, the plane, `Z_k^0 = 2(|x||y|)ᵏ T_k(w)`) is
  `realKelvin_solidChebyshevInv_of_finrank_eq_two`.  The printed constants `(n − 2)! i^{n−1}` in
  (5.1) and `(n − 1)! i^{n−1}` in (5.2) are wrong by the factor `4ᵐ(m!)²/(2m)!` (`= 2` at `n = 3`):
  `γ_{1,n}/γ_{1,2} = Γ((n+1)/2)Γ(n/2)/(Γ(1)Γ(3/2))` is `2^{2−n}(n − 1)!` only for `n ≤ 2`;
  refuted at `n = 3`, `k = 1`
  (`not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_printed`,
  `not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Set
open scoped Nat ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The directional derivative of `K[1]` -/

/-- **[ADW21, p. 19]**: `⟨x, y⟩/|x|^{n+1} = 1/(1 − n) ⟨y, ∇ₓ⟩K[1](x)`, `N = n + 1 ≠ 2`, `x ≠ 0`. -/
theorem inner_div_norm_pow_eq_dirDeriv_realKelvin_one (hN : Module.finrank ℝ E ≠ 2) {x : E}
    (hx : x ≠ 0) (y : E) :
    inner ℝ x y / ‖x‖ ^ Module.finrank ℝ E =
      1 / (2 - (Module.finrank ℝ E : ℝ)) * dirDeriv y (realKelvin (fun _ => (1 : ℝ))) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hN' : (2 : ℝ) - Module.finrank ℝ E ≠ 0 := by
    intro h
    exact hN (by exact_mod_cast (by linarith : (Module.finrank ℝ E : ℝ) = 2))
  rw [realKelvin_one]
  simp only [dirDeriv]
  rw [(hasFDerivAt_norm_sq_rpow _ hx).fderiv, innerSL_apply_apply, real_inner_smul_left]
  have hp : (‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2) - 1) =
      (‖x‖ ^ Module.finrank ℝ E)⁻¹ := by
    rw [show -(((Module.finrank ℝ E : ℝ) - 2) / 2) - 1 = -((Module.finrank ℝ E : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← norm_rpow_eq_sq_rpow, Real.rpow_natCast]
  rw [hp]
  field_simp
  ring

/-! ## The Chebyshev kernel `((x y^c)^{−k})₀` -/

/-- **The Chebyshev kernel** `|x|^{−k}|y|^{−k} T_k(w)`, `w = ⟨x, y⟩/(|x||y|)`: the scalar part
`((x y^c)^{−k})₀` of [ADW21, p. 19] (`x`, `y` paravectors, `x y^c = ⟨x, y⟩ + …` of norm `|x||y|`),
written Clifford-free as `(|x||y|)ᵏ T_k(w)/(|x|²|y|²)ᵏ`. -/
def solidChebyshevInv (k : ℕ) (x y : E) : ℝ :=
  solidChebyshev k x y / (‖x‖ ^ 2 * ‖y‖ ^ 2) ^ k

/-- `T_n(w) = cos(n arccos w)` on `[−1, 1]`. -/
private theorem chebyshev_T_eval_eq_cos {w : ℝ} (hw : |w| ≤ 1) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval w = Real.cos (n * Real.arccos w) := by
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos w) n
  rw [Real.cos_arccos (abs_le.1 hw).1 (abs_le.1 hw).2] at h
  exact_mod_cast h

/-- **The derivatives of `t ↦ ⟨x + ty, y⟩/(|x + ty|²|y|²)` at `0`**: with `c = |x| e^{iθ}`,
`cos θ = w`, the function is `Re (c + t|y|)⁻¹/|y|`, a geometric series in `t`, and
`Re c^{−(k+1)} = |x|^{−(k+1)} T_{k+1}(w)`. -/
private theorem iteratedDeriv_inner_div_line {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => inner ℝ (x + t • y) y / (‖x + t • y‖ ^ 2 * ‖y‖ ^ 2)) 0 =
      k ! * ((-‖y‖) ^ k * ((‖x‖ ^ (k + 1))⁻¹ *
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖))) / ‖y‖) := by
  set r := ‖x‖ with hr
  set s := ‖y‖ with hs
  have hr0 : 0 < r := norm_pos_iff.2 hx
  have hs0 : 0 < s := norm_pos_iff.2 hy
  set w := inner ℝ x y / (r * s) with hw
  have hw1 : |w| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one x y
  have hxy : inner ℝ x y = r * w * s := by rw [hw]; field_simp
  set θ := Real.arccos w with hθ
  have hcos : Real.cos θ = w := Real.cos_arccos (abs_le.1 hw1).1 (abs_le.1 hw1).2
  have hsin2 : Real.sin θ ^ 2 = 1 - w ^ 2 := by rw [Real.sin_sq, hcos]
  set c : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I) with hc
  have hcre : c.re = r * w := by
    rw [hc, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos]
  have hcim : c.im = r * Real.sin θ := by
    rw [hc, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hcn : ‖c‖ = r := by
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, mul_one]
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hcn]; exact hr0.ne'
  have hpow : ∀ n : ℕ, ((c ^ (n + 1))⁻¹).re =
      (r ^ (n + 1))⁻¹ * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval w := by
    intro n
    have h1 : (c ^ (n + 1))⁻¹ =
        ((r ^ (n + 1))⁻¹ : ℝ) * Complex.exp (((-(((n + 1 : ℕ) : ℝ) * θ)) : ℝ) * Complex.I) := by
      rw [hc, mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg]
      push_cast
      ring_nf
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      chebyshev_T_eval_eq_cos hw1, ← hθ]
  clear_value c
  set ρ : NNReal := ⟨r / (2 * s), by positivity⟩
  have hρ : (ρ : ℝ) = r / (2 * s) := rfl
  refine iteratedDeriv_zero_eq_of_hasSum (ρ := ρ)
    (a := fun n => (-s) ^ n *
      ((r ^ (n + 1))⁻¹ * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval w) / s)
    (by rw [← NNReal.coe_pos, hρ]; positivity) ?_ ?_ k
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_two.mul_right (1 / (r * s)))
    rw [chebyshev_T_eval_eq_cos hw1, hρ]
    have hcos1 := Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * θ)
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hs0, abs_inv, abs_pow,
      abs_of_pos hr0]
    set C := |Real.cos (((n + 1 : ℕ) : ℝ) * θ)|
    have hs' : s ^ n * (s⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow]
    calc s ^ n * ((r ^ (n + 1))⁻¹ * C) / s * (r / (2 * s)) ^ n
        = (1 / 2) ^ n * (1 / (r * s)) * C * (s ^ n * (s⁻¹) ^ n) := by
          have h2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
          rw [div_pow, mul_pow, div_eq_mul_inv (r ^ n), mul_inv, inv_pow s]
          field_simp
          linear_combination (-(r ^ (n + 1) * C)) * h2
      _ ≤ (1 / 2) ^ n * (1 / (r * s)) * 1 := by rw [hs', mul_one]; gcongr
      _ = (1 / 2) ^ n * (1 / (r * s)) := mul_one _
  · intro t ht
    rw [hρ] at ht
    have hts : |t| * s < r / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).1 ht
      linarith
    set ξ : ℂ := -((t * s : ℝ) : ℂ) / c with hξ
    have hξn : ‖ξ‖ < 1 := by
      rw [hξ, norm_div, norm_neg, hcn, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hs0, div_lt_one hr0]
      linarith
    have hcts : c + ((t * s : ℝ) : ℂ) ≠ 0 := by
      intro h
      have h' : ‖c‖ = ‖((t * s : ℝ) : ℂ)‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg]
      rw [hcn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs0] at h'
      linarith
    have hg := ((hasSum_geometric_of_norm_lt_one hξn).mul_left c⁻¹)
    have hre := (Complex.reCLM.hasSum hg).div_const s
    simp only [Complex.reCLM_apply] at hre
    convert hre using 1
    · funext n
      have h1 : c⁻¹ * ξ ^ n = (((-s) ^ n * t ^ n : ℝ) : ℂ) * (c ^ (n + 1))⁻¹ := by
        rw [hξ, div_eq_mul_inv, mul_pow, pow_succ', mul_inv, inv_pow]
        push_cast
        ring
      rw [h1, Complex.re_ofReal_mul, hpow n]
      ring
    · have h1 : c⁻¹ * (1 - ξ)⁻¹ = (c + ((t * s : ℝ) : ℂ))⁻¹ := by
        rw [hξ, ← mul_inv]
        congr 1
        field_simp
        ring
      have hD : ‖x + t • y‖ ^ 2 = (r * w + t * s) ^ 2 + (r * Real.sin θ) ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hxy, ← hr, ← hs]
        linear_combination (-r ^ 2) * hsin2
      have hDpos : 0 < (r * w + t * s) ^ 2 + (r * Real.sin θ) ^ 2 := by
        have h2 : (c + ((t * s : ℝ) : ℂ)).re = r * w + t * s := by
          rw [Complex.add_re, hcre, Complex.ofReal_re]
        have h3 : (c + ((t * s : ℝ) : ℂ)).im = r * Real.sin θ := by
          rw [Complex.add_im, hcim, Complex.ofReal_im, add_zero]
        have := Complex.normSq_pos.2 hcts
        rw [Complex.normSq_apply, h2, h3] at this
        nlinarith
      rw [h1, Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im, hcre, hcim,
        Complex.ofReal_re, Complex.ofReal_im, add_zero, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hD, hxy, ← hs]
      field_simp

/-- The function `x ↦ ⟨x, y⟩/(|x|²|y|²)` is smooth off the origin. -/
private theorem contDiffOn_inner_div (y : E) (hy : y ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : E => inner ℝ z y / (‖z‖ ^ 2 * ‖y‖ ^ 2)) {z | z ≠ 0} := by
  intro z hz
  have hz' : z ≠ 0 := hz
  exact ((contDiff_id.inner ℝ contDiff_const).contDiffAt.div
    ((contDiff_norm_sq ℝ).contDiffAt.mul contDiffAt_const) (by positivity)).contDiffWithinAt

/-- **[ADW21, p. 19]**: for `k ≥ 0`, `x ≠ 0`, `y ≠ 0`, the Chebyshev kernel of degree `k + 1` is
`((x y^c)^{−(k+1)})₀ = |y|^{−2k} (−1)ᵏ/k! ⟨y, ∇ₓ⟩ᵏ [x ↦ ⟨x, y⟩/(|x|²|y|²)]`. -/
theorem solidChebyshevInv_succ_eq_dirDeriv_iterate {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (k : ℕ) :
    solidChebyshevInv (k + 1) x y =
      1 / ‖y‖ ^ (2 * k) * ((-1) ^ k / (k ! : ℝ)) *
        (dirDeriv y)^[k] (fun z => inner ℝ z y / (‖z‖ ^ 2 * ‖y‖ ^ 2)) x := by
  rw [dirDeriv_iterate_eq_iteratedDeriv isOpen_ne y k (contDiffOn_inner_div y hy) x hx,
    iteratedDeriv_inner_div_line hx hy k, solidChebyshevInv, solidChebyshev]
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hf : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [neg_pow ‖y‖]
  set T := (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖))
  rw [show 1 / ‖y‖ ^ (2 * k) * ((-1) ^ k / (k ! : ℝ)) *
      (k ! * ((-1) ^ k * ‖y‖ ^ k * ((‖x‖ ^ (k + 1))⁻¹ * T) / ‖y‖)) =
      ((-1) ^ k * (-1) ^ k) * ((k ! : ℝ) / k !) *
        (‖y‖ ^ k / (‖y‖ ^ (2 * k) * ‖y‖) * (‖x‖ ^ (k + 1))⁻¹ * T) by ring, hsq, div_self hf]
  field_simp
  ring

/-! ## Directional derivatives on an open set -/

/-- `⟨y, ∇⟩ᵏ` on an open set depends only on the function there. -/
theorem dirDeriv_iterate_eqOn {U : Set E} (hU : IsOpen U) (y : E) {F G : E → ℝ}
    (h : EqOn F G U) : ∀ j : ℕ, EqOn ((dirDeriv y)^[j] F) ((dirDeriv y)^[j] G) U
  | 0 => h
  | j + 1 => fun z hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [dirDeriv]
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (dirDeriv_iterate_eqOn hU y h j)).fderiv_eq]

/-- `⟨y, ∇⟩ᵏ` keeps smoothness on an open set. -/
theorem contDiffOn_dirDeriv_iterate {U : Set E} (hU : IsOpen U) (y : E) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) : ∀ j : ℕ, ContDiffOn ℝ ∞ ((dirDeriv y)^[j] F) U
  | 0 => hF
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((contDiffOn_dirDeriv_iterate hU y hF j).fderiv_of_isOpen hU (by simp)).clm_apply
      contDiffOn_const

/-- `⟨y, ∇⟩ᵏ` is homogeneous. -/
theorem dirDeriv_iterate_smul (y : E) (a : ℝ) (F : E → ℝ) :
    ∀ j : ℕ, (dirDeriv y)^[j] (a • F) = a • (dirDeriv y)^[j] F
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dirDeriv_iterate_smul y a F j]
    funext z
    simp [dirDeriv, fderiv_const_smul_field]

private theorem contDiffOn_inner_mul_rpow (y : E) (a : ℝ) :
    ContDiffOn ℝ ∞ (fun z : E => inner ℝ y z * (‖z‖ ^ 2) ^ a) {z | z ≠ 0} := by
  intro z hz
  have hz' : z ≠ 0 := hz
  exact ((contDiff_const.inner ℝ contDiff_id).contDiffAt.mul
    ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity))).contDiffWithinAt

variable [FiniteDimensional ℝ E]

/-- **`Δᵐ ⟨y, ∇⟩ʲ = ⟨y, ∇⟩ʲ Δᵐ`** on functions smooth on an open set. -/
theorem laplacian_iterate_dirDeriv_iterate_eqOn {U : Set E} (hU : IsOpen U) (y : E) (m : ℕ) :
    ∀ (j : ℕ) {F : E → ℝ}, ContDiffOn ℝ ∞ F U →
      EqOn (laplacian^[m] ((dirDeriv y)^[j] F)) ((dirDeriv y)^[j] (laplacian^[m] F)) U
  | 0, _, _ => fun _ _ => rfl
  | j + 1, F, hF => fun z hz => by
    have hDF : ContDiffOn ℝ ∞ (dirDeriv y F) U :=
      (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    rw [Function.iterate_succ_apply (dirDeriv y) j F,
      laplacian_iterate_dirDeriv_iterate_eqOn hU y m j hDF hz, Function.iterate_succ_apply]
    exact dirDeriv_iterate_eqOn hU y (laplacian_iterate_fderiv_eqOn hU hF y m) j hz

/-! ## Iterated Laplacians of `⟨x, y⟩ |x|^{2a}` -/

/-- **`Δ(⟨y, x⟩ (|x|²)^a) = 2a(2a + N) ⟨y, x⟩ (|x|²)^{a−1}`** off the origin [ADW21, p. 19]. -/
theorem laplacian_inner_mul_norm_sq_rpow (y : E) (a : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun z => inner ℝ y z * (‖z‖ ^ 2) ^ a) x =
      2 * a * (2 * a + Module.finrank ℝ E) * (inner ℝ y x * (‖x‖ ^ 2) ^ (a - 1)) := by
  have hu : ContDiffAt ℝ 2 (fun z : E => (‖z‖ ^ 2) ^ a) x :=
    (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity)
  rw [laplacian_inner_mul y hu, laplacian_norm_sq_rpow a hx,
    (hasFDerivAt_norm_sq_rpow a hx).fderiv, innerSL_apply_apply, real_inner_smul_left,
    real_inner_comm x y]
  ring

/-- `Δʲ(⟨y, x⟩ (|x|²)^a) = ∏_{i<j} 2(a − i)(2(a − i) + N) · ⟨y, x⟩ (|x|²)^{a−j}` off the origin. -/
theorem laplacian_iterate_inner_mul_norm_sq_rpow (y : E) :
    ∀ (j : ℕ) (a : ℝ), EqOn (laplacian^[j] (fun z => inner ℝ y z * (‖z‖ ^ 2) ^ a))
      (fun z => (∏ i ∈ Finset.range j, (2 * (a - i) * (2 * (a - i) + Module.finrank ℝ E))) *
        (inner ℝ y z * (‖z‖ ^ 2) ^ (a - j))) {z | z ≠ 0}
  | 0, a => fun z _ => by simp
  | j + 1, a => fun z hz => by
    have h1 : EqOn (Δ (fun z => inner ℝ y z * (‖z‖ ^ 2) ^ a))
        ((2 * a * (2 * a + Module.finrank ℝ E)) •
          fun z => inner ℝ y z * (‖z‖ ^ 2) ^ (a - 1)) {z | z ≠ 0} := fun z hz => by
      rw [Pi.smul_apply, smul_eq_mul, laplacian_inner_mul_norm_sq_rpow y a hz]
    rw [Function.iterate_succ_apply, laplacian_iterate_eqOn_of_eqOn isOpen_ne h1 j hz,
      laplacian_iterate_smul_eqOn isOpen_ne (contDiffOn_inner_mul_rpow y (a - 1)) _ j hz,
      Pi.smul_apply, smul_eq_mul, laplacian_iterate_inner_mul_norm_sq_rpow y j (a - 1) hz,
      Finset.prod_range_succ']
    have hp : ∏ i ∈ Finset.range j, (2 * (a - 1 - i) * (2 * (a - 1 - i) + Module.finrank ℝ E)) =
        ∏ i ∈ Finset.range j,
          (2 * (a - ((i + 1 : ℕ) : ℝ)) * (2 * (a - ((i + 1 : ℕ) : ℝ)) + Module.finrank ℝ E)) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [hp, show a - 1 - (j : ℝ) = a - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    push_cast
    ring

/-- `∏_{i<m} 2(−1 − i)(2(−1 − i) + 2m + 2) = (−4)ᵐ (m!)²`. -/
private theorem prod_coeff_neg_one (m : ℕ) :
    ∏ i ∈ Finset.range m, (2 * ((-1 : ℝ) - i) * (2 * ((-1 : ℝ) - i) + (2 * m + 2))) =
      (-4) ^ m * (m ! : ℝ) ^ 2 := by
  have h1 : ∀ i ∈ Finset.range m,
      2 * ((-1 : ℝ) - i) * (2 * ((-1 : ℝ) - i) + (2 * m + 2)) =
        (-4) * (((i + 1 : ℕ) : ℝ) * ((m - 1 - i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have := Finset.mem_range.1 hi
    rw [show m - 1 - i + 1 = m - i by omega, Nat.cast_sub this.le]
    push_cast
    ring
  have h2 : ∏ i ∈ Finset.range m, ((m - 1 - i + 1 : ℕ) : ℝ) =
      ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) :=
    Finset.prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ)) m
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib, h2, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  ring

/-- **[ADW21, p. 19]**: for `n = N − 1 = 2m + 1` odd and `x ≠ 0`,
`Δᵐ [x ↦ ⟨x, y⟩/|x|²] = (−4)ᵐ (m!)² ⟨x, y⟩/|x|^{n+1}`. -/
theorem laplacian_iterate_inner_div_norm_sq {m : ℕ}
    (hN : Module.finrank ℝ E = 2 * m + 2) {x : E} (hx : x ≠ 0) (y : E) :
    laplacian^[m] (fun z => inner ℝ z y / ‖z‖ ^ 2) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * (inner ℝ x y / ‖x‖ ^ Module.finrank ℝ E) := by
  have hfun : (fun z : E => inner ℝ z y / ‖z‖ ^ 2) =
      fun z => inner ℝ y z * (‖z‖ ^ 2) ^ (-1 : ℝ) := by
    funext z
    rw [Real.rpow_neg_one, real_inner_comm, div_eq_mul_inv]
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * m + 2 := by rw [hN]; push_cast; ring
  rw [hfun, laplacian_iterate_inner_mul_norm_sq_rpow y m (-1) hx]
  beta_reduce
  rw [hN', prod_coeff_neg_one,
    show (-1 : ℝ) - m = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← pow_mul, hN,
    show 2 * (m + 1) = 2 * m + 2 by ring, real_inner_comm y x, div_eq_mul_inv]

/-! ## Theorem 5.1 -/

/-- The core of [ADW21, (5.1)]: for `n = 2m + 1`, `m ≥ 1`, `y ≠ 0`, off the origin,
`Δᵐ ((x y^c)^{−(j+1)})₀ = |y|^{−2(j+1)} (−4)ᵐ(m!)²/(2m) (−1)^{j+1}/j! ⟨y, ∇⟩^{j+1} K[1]`. -/
private theorem laplacian_iterate_solidChebyshevInv_eqOn {m : ℕ} (hm : 0 < m)
    (hN : Module.finrank ℝ E = 2 * m + 2) {y : E} (hy : y ≠ 0) (j : ℕ) :
    EqOn (laplacian^[m] (fun z => solidChebyshevInv (j + 1) z y))
      (fun z => 1 / ‖y‖ ^ (2 * (j + 1)) * ((-4) ^ m * (m ! : ℝ) ^ 2 / (2 * m)) *
        ((-1) ^ (j + 1) / (j ! : ℝ)) *
          (dirDeriv y)^[j + 1] (realKelvin (fun _ => (1 : ℝ))) z) {z | z ≠ 0} := by
  intro z hz
  have hs0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set g1 : E → ℝ := fun z => inner ℝ z y / (‖z‖ ^ 2 * ‖y‖ ^ 2) with hg1
  set c1 : ℝ := 1 / ‖y‖ ^ (2 * j) * ((-1) ^ j / (j ! : ℝ)) with hc1
  have hN2 : Module.finrank ℝ E ≠ 2 := by omega
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * m + 2 := by rw [hN]; push_cast; ring
  have h1 : EqOn (fun z => solidChebyshevInv (j + 1) z y) (c1 • (dirDeriv y)^[j] g1)
      {z | z ≠ 0} := fun z hz => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact solidChebyshevInv_succ_eq_dirDeriv_iterate hz hy j
  have hg1s : ContDiffOn ℝ ∞ g1 {z | z ≠ 0} := contDiffOn_inner_div y hy
  have hbase : ContDiffOn ℝ ∞ (fun z : E => inner ℝ z y / ‖z‖ ^ 2) {z | z ≠ 0} := by
    intro z hz
    have hz' : z ≠ 0 := hz
    exact ((contDiff_id.inner ℝ contDiff_const).contDiffAt.div
      (contDiff_norm_sq ℝ).contDiffAt (by positivity)).contDiffWithinAt
  -- `Δᵐ g₁ = c₂ ⟨y, ∇⟩ K[1]` off the origin
  set c2 : ℝ := 1 / ‖y‖ ^ 2 * ((-4) ^ m * (m ! : ℝ) ^ 2) * (1 / (2 - (2 * m + 2 : ℝ))) with hc2
  have h2 : EqOn (laplacian^[m] g1) (c2 • dirDeriv y (realKelvin (fun _ => (1 : ℝ))))
      {z | z ≠ 0} := by
    have hg : g1 = (1 / ‖y‖ ^ 2) • fun z : E => inner ℝ z y / ‖z‖ ^ 2 := by
      funext z
      simp only [hg1, Pi.smul_apply, smul_eq_mul]
      ring
    intro z hz
    rw [hg, laplacian_iterate_smul_eqOn isOpen_ne hbase _ m hz, Pi.smul_apply, smul_eq_mul,
      laplacian_iterate_inner_div_norm_sq hN hz y,
      inner_div_norm_pow_eq_dirDeriv_realKelvin_one hN2 hz y, Pi.smul_apply, smul_eq_mul, hc2,
      hN']
    ring
  have hK : ContDiffOn ℝ ∞ (dirDeriv y (realKelvin (fun _ => (1 : ℝ)))) {z | z ≠ 0} := by
    have hK0 : ContDiffOn ℝ ∞ (realKelvin (fun _ => (1 : ℝ)) : E → ℝ) {z | z ≠ 0} := by
      rw [realKelvin_one]
      intro u hu
      have hu' : u ≠ 0 := hu
      exact ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity)).contDiffWithinAt
    exact (hK0.fderiv_of_isOpen isOpen_ne (by simp)).clm_apply contDiffOn_const
  rw [laplacian_iterate_eqOn_of_eqOn isOpen_ne h1 m hz,
    laplacian_iterate_smul_eqOn isOpen_ne (contDiffOn_dirDeriv_iterate isOpen_ne y hg1s j) _ m hz,
    Pi.smul_apply, smul_eq_mul,
    laplacian_iterate_dirDeriv_iterate_eqOn isOpen_ne y m j hg1s hz,
    dirDeriv_iterate_eqOn isOpen_ne y h2 j hz, dirDeriv_iterate_smul, Pi.smul_apply,
    smul_eq_mul, ← Function.iterate_succ_apply (dirDeriv y) j]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hf : ((j ! : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [hc1, hc2]
  rw [pow_succ (-1 : ℝ) j, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
  field_simp
  ring_nf
  rw [mul_right_comm, mul_inv_cancel₀ hm', one_mul]

/-- **[ADW21, (5.1), p. 19], corrected**: for `n = N − 1 = 2m + 1` odd with `m ≥ 1` (`n ≥ 3`),
`k ≥ 1`, `x ≠ 0`, `y ≠ 0`,
`K[Δᵐ ((x y^c)^{−k})₀](x) = |y|^{−2k} (−4)ᵐ(m!)²/(n − 1) (−1)ᵏ/(k − 1)! (K⟨y, ∇ₓ⟩K)ᵏ[1](x)`.
The printed constant `(n − 2)! i^{n−1}` is wrong
(`not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_printed`). -/
theorem realKelvin_laplacian_iterate_solidChebyshevInv {m : ℕ} (hm : 0 < m)
    (hN : Module.finrank ℝ E = 2 * m + 2) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (laplacian^[m] (fun z => solidChebyshevInv k z y)) x =
      1 / ‖y‖ ^ (2 * k) * ((-4) ^ m * (m ! : ℝ) ^ 2 / (2 * m + 1 - 1)) *
        ((-1) ^ k / ((k - 1) ! : ℝ)) * (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [realKelvin_apply, laplacian_iterate_solidChebyshevInv_eqOn hm hN hy j
    (inv_sq_smul_ne_zero hx), kelvinLadder_iterate y _ _ hx, realKelvin_apply,
    Nat.add_sub_cancel, add_sub_cancel_right]
  ring

/-- **[ADW21, Theorem 5.1, (5.2), p. 20], corrected**: for `n = N − 1 = 2m + 1` odd with
`m ≥ 1`, `k ≥ 1`, `x ≠ 0`, `y ≠ 0`, with `((x y^{−1})^{−k})₀ = |y|^{2k} ((x y^c)^{−k})₀`,
`K[Δᵐ ((x y^{−1})^{−k})₀](x) = (−4)ᵐ (m!)² k/(2k + n − 1) Z_k^m(x, y)`, i.e. the constant is
`λₙ i^{n−1} k/(2k + n − 1)` with `λₙ = 2^{n−1} Γ((n + 1)/2)²`.  The printed constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` is wrong, off by `4ᵐ(m!)²/(2m)!`
(`not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal_printed`). -/
theorem realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal {m : ℕ} (hm : 0 < m)
    (hN : Module.finrank ℝ E = 2 * m + 2) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (laplacian^[m] (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y)) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * ((k : ℝ) / (2 * k + (2 * m + 1) - 1)) *
        solidZonal (m : ℝ) k x y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hs : ContDiffOn ℝ ∞ (fun z => solidChebyshevInv (j + 1) z y) {z | z ≠ 0} := by
    have h := (contDiffOn_dirDeriv_iterate isOpen_ne y (contDiffOn_inner_div y hy) j).const_smul
      (1 / ‖y‖ ^ (2 * j) * ((-1) ^ j / (j ! : ℝ)))
    exact h.congr fun z hz => solidChebyshevInv_succ_eq_dirDeriv_iterate hz hy j
  have hsm : EqOn (laplacian^[m] (fun z => ‖y‖ ^ (2 * (j + 1)) * solidChebyshevInv (j + 1) z y))
      (‖y‖ ^ (2 * (j + 1)) • laplacian^[m] (fun z => solidChebyshevInv (j + 1) z y))
      {z | z ≠ 0} :=
    laplacian_iterate_smul_eqOn isOpen_ne hs _ m
  have hμ : ((Module.finrank ℝ E : ℝ) - 2) / 2 = m := by rw [hN]; push_cast; ring
  have hval := realKelvin_laplacian_iterate_solidChebyshevInv hm hN hx hy (k := j + 1)
    (by omega)
  rw [realKelvin_apply] at hval
  rw [realKelvin_apply, hsm (inv_sq_smul_ne_zero hx), Pi.smul_apply, smul_eq_mul, mul_left_comm,
    hval, kelvinLadder_iterate_one hx, hμ, solidZonal]
  have hs0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hf : ((j ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : ((-1 : ℝ) ^ (j + 1)) * (-1) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [Nat.add_sub_cancel]
  have hA : ‖y‖ ^ (2 * (j + 1)) * (1 / ‖y‖ ^ (2 * (j + 1))) = 1 := by field_simp
  have hcoef : (-1 : ℝ) ^ (j + 1) / (j ! : ℝ) * ((-1) ^ (j + 1) * ((j + 1 : ℕ) ! : ℝ)) =
      (j : ℝ) + 1 := by
    rw [Nat.factorial_succ]
    push_cast
    rw [show (-1 : ℝ) ^ (j + 1) / (j ! : ℝ) * ((-1) ^ (j + 1) * ((j + 1) * (j ! : ℝ))) =
      ((-1) ^ (j + 1) * (-1) ^ (j + 1)) * (j + 1) * ((j ! : ℝ) / j !) by ring, hsq,
      div_self hf]
    ring
  have hR : ((j : ℝ) + 1) / (2 * ((j : ℝ) + 1) + (2 * m + 1) - 1) * (((j : ℝ) + 1 + m) / m) =
      ((j : ℝ) + 1) / (2 * m) := by
    rw [show (2 * ((j : ℝ) + 1) + (2 * m + 1) - 1) = 2 * ((j : ℝ) + 1 + m) by ring]
    have : ((j : ℝ) + 1 + m) ≠ 0 := by positivity
    field_simp
  push_cast
  linear_combination
    ((-4) ^ m * (m ! : ℝ) ^ 2 / (2 * m + 1 - 1) * solidGegenbauer (m : ℝ) (j + 1) x y *
      ((-1 : ℝ) ^ (j + 1) / (j ! : ℝ)) * ((-1) ^ (j + 1) * ((j + 1 : ℕ) ! : ℝ))) * hA +
    ((-4) ^ m * (m ! : ℝ) ^ 2 / (2 * m + 1 - 1) * solidGegenbauer (m : ℝ) (j + 1) x y) * hcoef -
    ((-4) ^ m * (m ! : ℝ) ^ 2 * solidGegenbauer (m : ℝ) (j + 1) x y) * hR

omit [FiniteDimensional ℝ E] in
/-- **[ADW21, Theorem 5.1 at `n = 1`, Remark 5.2 and (1.17)]**: in the plane (`N = 2`, `m = 0`,
no Laplacian), for `x ≠ 0`, `y ≠ 0`, `K[((x y^{−1})^{−k})₀](x) = (|x||y|)ᵏ T_k(w)`, which is
`½ Z_k^0(x, y)` with the planar zonal harmonic `Z_k^0 = 2 (|x||y|)ᵏ T_k(w)` of (1.14). -/
theorem realKelvin_solidChebyshevInv_of_finrank_eq_two (hN : Module.finrank ℝ E = 2) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    realKelvin (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y) x = solidChebyshev k x y := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [realKelvin_apply, hN, solidChebyshevInv, solidChebyshev, solidChebyshev, norm_inv_sq_smul,
    real_inner_smul_left]
  have hw : (‖x‖ ^ 2)⁻¹ * inner ℝ x y / (‖x‖⁻¹ * ‖y‖) = inner ℝ x y / (‖x‖ * ‖y‖) := by
    field_simp
  rw [hw, Nat.cast_ofNat, sub_self, Real.rpow_zero]
  set T := (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖))
  have hxk : (‖x‖ * ‖x‖⁻¹) ^ k = 1 := by rw [mul_inv_cancel₀ hr.ne', one_pow]
  field_simp
  linear_combination (-(‖y‖ ^ (k * 3) * ‖x‖⁻¹ ^ k * T)) * hxk

/-- **The Gamma display of [ADW21, §5, p. 19]**: with
`γ_{k,a} = iᵏ Γ((k + a)/2)/Γ((k + n + 1 − a)/2)` of (1.3), for `n ≥ 1`,
`γ_{1,n}/γ_{1,2} = Γ((n + 1)/2) Γ(n/2)/(Γ(1) Γ(3/2)) = 2^{2−n} Γ(n) = 2^{2−n} (n − 1)!`.
(Stein's constant has the further factor `2^{a−(n+1)/2}`, which (1.3) omits; its ratio
`2^{n−2}` cancels the `2^{2−n}` here, and this is the source of the wrong constants of (5.1) and
Theorem 5.1.) -/
theorem gamma_one_div_gamma_one_two {n : ℕ} (hn : 1 ≤ n) :
    Complex.I ^ 1 * ((Real.Gamma ((1 + n) / 2) / Real.Gamma ((1 + n + 1 - n) / 2) : ℝ) : ℂ) /
        (Complex.I ^ 1 * ((Real.Gamma ((1 + 2) / 2) / Real.Gamma ((1 + n + 1 - 2) / 2) : ℝ) : ℂ)) =
      ((Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2) / (Real.Gamma 1 * Real.Gamma (3 / 2)) : ℝ) :
        ℂ) ∧
    Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2) / (Real.Gamma 1 * Real.Gamma (3 / 2)) =
      2 ^ ((2 : ℝ) - n) * Real.Gamma n ∧
    2 ^ ((2 : ℝ) - n) * Real.Gamma n = 2 ^ ((2 : ℝ) - n) * ((n - 1) ! : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n + 1) / 2)).ne'
  have hB := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n / 2)).ne'
  have h32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((1 : ℝ) + n) / 2 = (n + 1) / 2 by ring, show ((1 : ℝ) + n + 1 - n) / 2 = 1 by ring,
      show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num, show ((1 : ℝ) + n + 1 - 2) / 2 = n / 2 by ring,
      h32, Real.Gamma_one]
    push_cast
    have hI : Complex.I ^ 1 ≠ 0 := by simp
    have hB' : (Real.Gamma (n / 2) : ℂ) ≠ 0 := by exact_mod_cast hB
    have hpi' : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    field_simp
  · have hd := Real.Gamma_mul_Gamma_add_half ((n : ℝ) / 2)
    rw [show (n : ℝ) / 2 + 1 / 2 = (n + 1) / 2 by ring, show 2 * ((n : ℝ) / 2) = n by ring] at hd
    rw [h32, Real.Gamma_one, mul_comm (Real.Gamma ((n + 1) / 2)), hd,
      show (2 : ℝ) - n = 1 + (1 - n) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    field_simp
  · congr 1
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

private theorem euclideanSpace_single_facts :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      inner ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace.single 0 1) = 1 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 1 + 2 := by
  have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  refine ⟨he, ?_, ?_, by simp⟩
  · rw [← norm_ne_zero_iff, he]; norm_num
  · rw [real_inner_self_eq_norm_sq, he]; norm_num

/-- **The printed [ADW21, Theorem 5.1, (5.2), p. 20] is false**: the constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` fails at `n = 3`, `k = 1`, `x = y = e₀`: the left side is
`−4⟨x, y⟩ = −4`, the printed right side `2! · i² · ¼ · Z_1^1(e₀, e₀) = −2`. -/
theorem not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin 4)), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y)) x : ℝ) :
          ℂ) =
        (((3 - 1) ! : ℕ) : ℂ) * Complex.I ^ (3 - 1) * ((k : ℂ) / (2 * k + 3 - 1)) *
          (solidZonal ((3 - 1) / 2 : ℝ) k x y : ℂ) := by
  intro h
  obtain ⟨he, he0, hee, hN⟩ := euclideanSpace_single_facts
  have h1 := h _ _ he0 he0 1 one_pos
  rw [realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal one_pos hN he0 he0
    one_pos] at h1
  have hZ : solidZonal (1 : ℝ) 1 (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 0 1) = 4 := by
    simp [solidZonal, solidGegenbauer, he]
    norm_num
  norm_num [hZ] at h1

/-- **The printed [ADW21, (5.1), p. 19] is false**: the constant `(n − 2)! i^{n−1}` fails at
`n = 3`, `k = 1`, `x = y = e₀`: the left side is `2 (K⟨y, ∇ₓ⟩K)[1](e₀) = −4`, the printed right
side `1! · i² · (−1)/0! · (K⟨y, ∇ₓ⟩K)[1](e₀) = −2`. -/
theorem not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin 4)), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] (fun z => solidChebyshevInv k z y)) x : ℝ) : ℂ) =
        ((1 / ‖y‖ ^ (2 * k) : ℝ) : ℂ) * (((3 - 2) ! : ℕ) : ℂ) * Complex.I ^ (3 - 1) *
          (((-1) ^ k / ((k - 1) ! : ℝ) : ℝ) : ℂ) *
            ((kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x : ℂ) := by
  intro h
  obtain ⟨he, he0, hee, hN⟩ := euclideanSpace_single_facts
  have h1 := h _ _ he0 he0 1 one_pos
  rw [realKelvin_laplacian_iterate_solidChebyshevInv one_pos hN he0 he0 one_pos,
    Function.iterate_one, kelvinLadder_one he0, hee, hN, he] at h1
  norm_num at h1

end ClassicalAnalysis
