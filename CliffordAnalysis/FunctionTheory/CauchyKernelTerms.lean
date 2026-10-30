/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.OuterTermFlux
public import CliffordAnalysis.FunctionTheory.CauchyKernelFueterExpansion
public import CliffordAnalysis.CKSmooth.CKDerivative
public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.CKSmooth.PlaneWaveSeries

/-!
# The terms of the expansion of the Cauchy kernel

[BDS82, 11.4.3, p. 79]: the functions `K_{k,m+1,y}(x)` of (11.8) are left and right inner
spherical monogenics of order `k` in `x` with the bounds

`|K_{0,m+1,y}(x)|₀ = 2^{n/2}/(m − 1)`,  `|K_{k,m+1,y}(x)|₀ ≤ C_m (1 + k²) |x|ᵏ`   (11.12)

the derivatives `W_{l₁…l_k}` of the Cauchy kernel are left and right monogenic in `ℝ^{m+1} ∖ {0}`,
vanish at infinity and are homogeneous of order `−(m + k)`, and so are the terms
`ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x) = ∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y)
= ∑_l W_{l₁…l_k}(y) V_{l₁…l_k}(x)` as functions of `y`.

## Main results

In the model `ℝ^{n+1}` with `Cl_{0,n+1}` of `FunctionTheory/OuterTermFlux.lean`, `m = n ≥ 2`:

* `cauchyKernelK` — **the source's `K_{k,m+1,y}(x)`**, defined from the `k`-th term `outerKernel`
  of (11.8) by `K = ω_{m+1} C(k+m−1, k+1)⁻¹ |y|^{m+k} · term`, so that
  `outerKernel_eq_cauchyKernelK` and `hasSum_cauchyKernelK` are **the expansion (11.8)** in the
  source's form.
* `cauchyKernelK_zero` — `K_{0,m+1,y}(x) = −|y|ⁿ/(n − 1) · y/|y|^{n+1}`, the source's
  `ȳ/((m − 1)|y|)`.
* `exists_cauchyKernelK_eq_realize` — `K_{k,m+1,y}` is a left and right inner spherical monogenic
  of order `k`.
* `exists_norm_cauchyKernelK_le` — **the bound (11.12)**: `|K_{k,m+1,y}(x)| ≤ C (1 + k²) |x|ᵏ`,
  `C` depending only on `n`.

In the model `ℝ × ℝⁿ` with `∂₀ + D` of `FunctionTheory/CauchyKernelFueterExpansion.lean`, `n ≥ 1`:

* `SmoothCKMonogenicOnNhd.ckIteratedDeriv` — iterated derivatives of monogenic functions are
  monogenic.
* `smoothCKMonogenicOnNhd_smul_ckCauchyKernel`, `smoothCKRightDirac_smul_ckCauchyKernel`,
  `tendsto_smul_ckCauchyKernel` — **the Cauchy kernel `E = c x̄/|x|^{n+1}` is left and right
  monogenic in `ℝ^{n+1} ∖ {0}` and vanishes at infinity** [BDS82, 8.8 (i), pp. 50–51].
* `smoothCKMonogenicOnNhd_ckCauchyKernelDeriv`, `smoothCKRightDirac_ckCauchyKernelDeriv`,
  `ckCauchyKernelDeriv_smul`, `tendsto_ckCauchyKernelDeriv` — **`W_{l₁…l_k}` is left and right
  monogenic in `ℝ^{n+1} ∖ {0}`, homogeneous of order `−(n + k)` and vanishes at infinity**.
* `cauchyKernelFueterTerm` — `T_k(x, y) = ∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y)`, the `k`-th Taylor
  term of `u ↦ E(y − u)` at `0` (`cauchyKernelFueterTerm_eq_ckTaylorTerm`);
  `smoothCKMonogenicOnNhd_cauchyKernelFueterTerm`, `smoothCKRightDirac_cauchyKernelFueterTerm`,
  `cauchyKernelFueterTerm_smul_right`, `tendsto_cauchyKernelFueterTerm` — **in `y` it is left and
  right monogenic in `ℝ^{n+1} ∖ {0}`, homogeneous of order `−(n + k)`, with limit `0` at `∞`**;
  `smoothCKMonogenicOnNhd_cauchyKernelFueterTerm_left`,
  `smoothCKRightDirac_cauchyKernelFueterTerm_left`, `cauchyKernelFueterTerm_smul_left` — in `x`
  it is a left and right inner spherical monogenic of order `k`.

## The argument

(11.12) is the bound `|qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n}` of the Laurent kernels
(`exists_norm_laurentKernel_le_uniform`) with `bₖ ≤ (2n − 1)(k + 1)ⁿ` (`gegenbauerBound_le_pow`)
and `(k + 1)ⁿ ≤ 2 (n − 2)! C(k+n−1, k+1)(1 + k²)` (`pow_le_two_mul_factorial_mul_choose`): the
factor `|y|^{n+k}` in `K` cancels the decay of the term. For `W`, `∂ᵥ` preserves monogenicity
(`SmoothCKMonogenicOnNhd.ckDirDeriv`), so by induction does the iterated derivative; `W` takes
reversion-fixed values, and for such functions the right operator `∂₀ + D_r` is the reversion of
`∂₀ + D` (`smoothCKRightDirac_eq_reverse_smoothCKDirac`); `E(t y) = t^{−n} E(y)` gives the
homogeneity by the chain rule, and a function homogeneous of negative order and continuous on the
unit sphere vanishes at infinity (`tendsto_ckCoordinates_cocompact_of_homogeneous`). For
`T_k(·, y)`, the reversion of `∑_l V_l(x) W_l(y)` is `∑_l W_l(y) V_l(x)`, left monogenic in `y` as
a sum of right multiples of the `W_l`; the two sums agree off the origin
(`sum_fueter_mul_ckCauchyKernelDeriv_comm`), which gives both sides of the monogenicity.

## Deviations

The source's `K_{k,m+1,y}(x) = (m − 1)⁻¹ D̄_x(|x|^{k+1} L_{k+1,m+1}(⟨x/|x|, y/|y|⟩))` [BDS82,
p. 78], built from the Legendre polynomials, is not constructed: `cauchyKernelK` is defined from
the `k`-th term of (11.8) by the relation (11.8) itself, so that (11.8) holds by construction
and the statements of 11.4.3 are proved for this `K`. The model is `ℝ^{n+1}` with `Cl_{0,n+1}`
and the vector variable, `m = n`; the kernel is `E(y) = −σ⁻¹ y/|y|^{n+1}`, `σ = ω_{m+1}` the area
of `Sⁿ` (`fundamentalSolution`), which is the source's `ȳ/(ω_{m+1}|y|^{m+1})` read on vectors,
`ȳ = −y`. The norm is that of the coordinates, not the source's `|·|₀`; the equality
`|K_{0,m+1,y}|₀ = 2^{n/2}/(m − 1)` depends on that norm and is replaced by the formula for
`K_{0,m+1,y}` (`cauchyKernelK_zero`). The source states (11.12) for `k ∈ ℕ₀` with a constant
`C_m`; here for every `k` and `y ≠ 0`, with `C` depending only on `n`, `n ≥ 2` (the source's
11.4.2 assumes `m > 1`).

The statements on `W_{l₁…l_k}` and on `∑_l V_l(x) W_l(y)` are proved in the model `ℝ × ℝⁿ` with
`Cl_{0,n}` and `∂₀ + D`, where the Fueter polynomials `V_{l₁…l_k}` live (as in
`FunctionTheory/CauchyKernelFueterExpansion.lean`), with the kernel `x̄/|x|^{n+1}` without the
factor `1/ω_{m+1}`; this model carries no `K_{k,m+1,y}`, and the identification of the source's
`ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)` with `∑_l V_l(x) W_l(y)` is here the statement
that both are the `k`-th term of the expansion of `E(y − x)` in `x`: `outerKernel` in the first
model, the Taylor term `cauchyKernelFueterTerm_eq_ckTaylorTerm` (with the weight `1/k!` of
`hasSum_ckCauchyKernel_sub_fueter`) in the second; `AnalyticFunctional/SphericalKernelFueter.lean`
relates them. Right monogenicity is stated as `(∂₀ + D_r) F = 0` (`smoothCKRightDirac`) at each
point off the origin, and the limit at infinity in coordinates along the cocompact filter.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The kernel `K_{k,m+1,y}` and the bound (11.12) -/

section KernelK

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The source's `K_{k,m+1,y}(x)`** [BDS82, 11.4.2, p. 78], `m = n`: the `k`-th term of the
expansion (11.8) of `E(y − x)` (`outerKernel n k y x`) times `ω_{m+1} C(k+m−1, k+1)⁻¹ |y|^{m+k}`,
`ω_{m+1}` the area of `Sⁿ`. -/
def cauchyKernelK (n k : ℕ) (y x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  ((sphereMeasure (n + 1)).real univ / ((k + n - 1).choose (k + 1) : ℝ) *
    euclideanNorm y ^ (n + k)) • outerKernel n k y x

/-- **The `k`-th term of (11.8)** [BDS82, (11.8), p. 78], `n ≥ 2`, `y ≠ 0`:
`outerKernel n k y x = ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)`. -/
theorem outerKernel_eq_cauchyKernelK (hn : 2 ≤ n) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (k : ℕ) (x : EuclideanPoint (n + 1)) :
    outerKernel n k y x = (((sphereMeasure (n + 1)).real univ)⁻¹ *
      ((k + n - 1).choose (k + 1) : ℝ) * (euclideanNorm y ^ (n + k))⁻¹) •
        cauchyKernelK n k y x := by
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hc : ((k + n - 1).choose (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hy0 : 0 < euclideanNorm y := by
    rw [← norm_euclideanSpaceEquiv_symm]
    exact norm_pos_iff.2 fun h => hy (by simpa using congrArg (𝔢) h)
  have hd : euclideanNorm y ^ (n + k) ≠ 0 := pow_ne_zero _ hy0.ne'
  rw [cauchyKernelK, smul_smul]
  rw [show ((sphereMeasure (n + 1)).real univ)⁻¹ * ((k + n - 1).choose (k + 1) : ℝ) *
      (euclideanNorm y ^ (n + k))⁻¹ * ((sphereMeasure (n + 1)).real univ /
        ((k + n - 1).choose (k + 1) : ℝ) * euclideanNorm y ^ (n + k)) = 1 by field_simp, one_smul]

/-- **The expansion (11.8) of the Cauchy kernel** [BDS82, (11.8), p. 78], `n ≥ 2`: for
`|x| < |y|`, `E(y − x) = ∑ₖ ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)`, in
coordinates. -/
theorem hasSum_cauchyKernelK (hn : 2 ≤ n) {x y : EuclideanPoint (n + 1)}
    (hxy : euclideanNorm x < euclideanNorm y) :
    HasSum (fun k => 𝔈 ((((sphereMeasure (n + 1)).real univ)⁻¹ *
        ((k + n - 1).choose (k + 1) : ℝ) * (euclideanNorm y ^ (n + k))⁻¹) •
          cauchyKernelK n k y x))
      (𝔈 (fundamentalSolution (n + 1) (y - x))) := by
  have hy : y ≠ 0 := by
    rintro rfl
    have h0 : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
      rw [← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero]
    rw [h0] at hxy
    exact (euclideanNorm_nonneg x).not_gt hxy
  have h := hasSum_outerKernel (n := n) (by omega) (x := y) (y := x) hxy
  simp_rw [outerKernel_eq_cauchyKernelK hn hy] at h
  exact h

/-- **`K_{0,m+1,y}(x) = ȳ/((m − 1)|y|)`** [BDS82, 11.4.2, p. 78], `n ≥ 2`, `y ≠ 0`: here
`−|y|ⁿ/(n − 1) · y/|y|^{n+1}`, `y/|y|^{n+1}` the kernel `cauchyKernel`. -/
theorem cauchyKernelK_zero (hn : 2 ≤ n) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (x : EuclideanPoint (n + 1)) :
    cauchyKernelK n 0 y x =
      (-(euclideanNorm y ^ n / ((n : ℝ) - 1))) • cauchyKernel (n + 1) y := by
  have hY : (𝔢).symm y ≠ 0 := fun h => hy (by simpa using congrArg (𝔢) h)
  have h0 := laurentKernel_smul (n := n + 1) (by omega) hY 0 0 ((𝔢).symm x)
  rw [zero_smul, pow_zero, one_smul, laurentKernel_zero_zero (by omega) hY] at h0
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hch : (((0 + n - 1).choose (0 + 1) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [zero_add, zero_add, Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]
  apply (𝔈).injective
  rw [cauchyKernelK, map_smul, euclideanCliffordCoordinateEquiv_outerKernel, ← h0, hch,
    smul_smul, map_smul]
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply, add_zero]
  congr 1
  field_simp

/-- **`K_{k,m+1,y}` is a left and right inner spherical monogenic of order `k`** [BDS82, 11.4.3,
p. 79], `n ≥ 2`, `y ≠ 0`: `K_{k,m+1,y} = c Q` with `Q` homogeneous monogenic of degree `k`, left
and right monogenic in `ℝ^{n+1}`, `c = −|y|^{n+k}/C(k+n−1, k+1)`. -/
theorem exists_cauchyKernelK_eq_realize (hn : 2 ≤ n) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule (n + 1) k,
      cauchyKernelK n k y = (fun x => (-(euclideanNorm y ^ (n + k) /
        ((k + n - 1).choose (k + 1) : ℝ))) • cliffordPolynomialRealize (n + 1) Q x) ∧
      SmoothMonogenic (cliffordPolynomialRealize (n + 1) Q) ∧
      SmoothRightMonogenicOnNhd (cliffordPolynomialRealize (n + 1) Q) univ := by
  obtain ⟨Q, hQ, hQe, hm, hr⟩ := exists_outerKernel_eq_realize (by omega) hy k
  refine ⟨Q, hQ, ?_, hm, hr⟩
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  funext x
  simp only [cauchyKernelK, hQe, smul_smul]
  congr 1
  field_simp

/-- **The bound (11.12)** [BDS82, 11.4.3, (11.12), p. 79], `n ≥ 2`, `m = n`: there is `C ≥ 0`
depending only on `n` such that `|K_{k,m+1,y}(x)| ≤ C (1 + k²) |x|ᵏ` for every `k`, `y ≠ 0` and
`x`, in coordinates. -/
theorem exists_norm_cauchyKernelK_le (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (y x : EuclideanPoint (n + 1)), y ≠ 0 →
      ‖𝔈 (cauchyKernelK n k y x)‖ ≤ C * (1 + (k : ℝ) ^ 2) * euclideanNorm x ^ k := by
  obtain ⟨C₀, hC₀, hq⟩ := exists_norm_laurentKernel_le_uniform (n := n + 1) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨C₀ * (2 * (m : ℝ) + 3) * (2 * m.factorial), by positivity, fun k y x hy => ?_⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (m + 2 + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (by omega)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((k + (m + 2) - 1).choose (k + 1) : ℝ) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨d, hd⟩ : ∃ d, d = euclideanNorm y := ⟨_, rfl⟩
  have hY : (euclideanSpaceEquiv (m + 2 + 1)).symm y ≠ 0 := fun h =>
    hy (by simpa using congrArg (euclideanSpaceEquiv (m + 2 + 1)) h)
  have hd0 : 0 < d := by rw [hd, ← norm_euclideanSpaceEquiv_symm]; exact norm_pos_iff.2 hY
  have hb := gegenbauerBound_le_pow (n := m + 2 + 1) (by omega) k
  rw [Nat.add_sub_cancel, show (2 * ((m + 2 + 1 : ℕ) : ℝ) - 3) = 2 * (m : ℝ) + 3 by
    push_cast; ring] at hb
  have hcomb := pow_le_two_mul_factorial_mul_choose m k
  rw [← hcdef] at hcomb
  have hpow : ‖(euclideanSpaceEquiv (m + 2 + 1)).symm y‖ ^
      (-((k : ℝ) + ((m + 2 + 1 : ℕ) : ℝ) - 1)) = (d ^ (m + 2 + k))⁻¹ := by
    rw [norm_euclideanSpaceEquiv_symm, ← hd,
      show -((k : ℝ) + ((m + 2 + 1 : ℕ) : ℝ) - 1) = -((m + 2 + k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hd0.le, Real.rpow_natCast]
  have hX : ‖(euclideanSpaceEquiv (m + 2 + 1)).symm x‖ = euclideanNorm x :=
    norm_euclideanSpaceEquiv_symm x
  have hL := hq k ((euclideanSpaceEquiv (m + 2 + 1)).symm x) _ hY
  rw [hpow, hX] at hL
  obtain ⟨L, hLdef⟩ : ∃ L, L = ‖laurentKernel (m + 2 + 1) k
      ((euclideanSpaceEquiv (m + 2 + 1)).symm x) ((euclideanSpaceEquiv (m + 2 + 1)).symm y)‖ :=
    ⟨_, rfl⟩
  rw [← hLdef] at hL
  have hpos : 0 ≤ σ / c * d ^ (m + 2 + k) :=
    mul_nonneg (div_nonneg hσ.le hc.le) (pow_nonneg hd0.le _)
  have hK : ‖euclideanCliffordCoordinateEquiv (m + 2 + 1) (cauchyKernelK (m + 2) k y x)‖ =
      σ / c * d ^ (m + 2 + k) * (σ⁻¹ * L) := by
    rw [cauchyKernelK, map_smul, norm_smul, euclideanCliffordCoordinateEquiv_outerKernel,
      norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, ← hσdef, ← hcdef, ← hd,
      abs_of_pos (inv_pos.2 hσ), abs_of_nonneg hpos, ← hLdef]
  have hx0 : 0 ≤ euclideanNorm x ^ k := pow_nonneg (euclideanNorm_nonneg x) k
  have h1 : L ≤ C₀ * ((2 * (m : ℝ) + 3) * ((k : ℝ) + 1) ^ (m + 2)) *
      (euclideanNorm x ^ k * (d ^ (m + 2 + k))⁻¹) :=
    hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC₀)
      (mul_nonneg hx0 (inv_nonneg.2 (pow_nonneg hd0.le _))))
  have h2 : ((k : ℝ) + 1) ^ (m + 2) * euclideanNorm x ^ k ≤
      2 * m.factorial * c * (1 + (k : ℝ) ^ 2) * euclideanNorm x ^ k :=
    mul_le_mul_of_nonneg_right hcomb hx0
  rw [hK]
  calc σ / c * d ^ (m + 2 + k) * (σ⁻¹ * L)
      ≤ σ / c * d ^ (m + 2 + k) * (σ⁻¹ * (C₀ * ((2 * (m : ℝ) + 3) * ((k : ℝ) + 1) ^ (m + 2)) *
          (euclideanNorm x ^ k * (d ^ (m + 2 + k))⁻¹))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ.le)) hpos
    _ = C₀ * (2 * (m : ℝ) + 3) / c * (((k : ℝ) + 1) ^ (m + 2) * euclideanNorm x ^ k) := by
        field_simp
    _ ≤ C₀ * (2 * (m : ℝ) + 3) / c *
          (2 * m.factorial * c * (1 + (k : ℝ) ^ 2) * euclideanNorm x ^ k) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (by positivity) hc.le)
    _ = C₀ * (2 * (m : ℝ) + 3) * (2 * m.factorial) * (1 + (k : ℝ) ^ 2) * euclideanNorm x ^ k := by
        field_simp

end KernelK

/-! ## Iterated derivatives of monogenic functions in `ℝ × ℝⁿ` -/

section CK

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The iterated derivative `∂_{v₁} ⋯ ∂_{v_k} F(y)` of a function of `(x₀, x)`, read through the
coordinates. -/
def ckIteratedDeriv (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) {k : ℕ}
    (v : Fin k → ℝ × EuclideanPoint n) (y : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (iteratedFDeriv ℝ k (ckCoordinates F) y v)

theorem ckCoordinates_ckIteratedDeriv (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    {k : ℕ} (v : Fin k → ℝ × EuclideanPoint n) :
    ckCoordinates (ckIteratedDeriv F v) = fun y => iteratedFDeriv ℝ k (ckCoordinates F) y v := by
  funext y
  simp [ckCoordinates, ckIteratedDeriv]

/-- **Iterated derivatives of monogenic functions are monogenic**: by induction from
`SmoothCKMonogenicOnNhd.ckDirDeriv`, `∂_{v₀} ⋯ ∂_{v_k} F = ∂_{v₀}(∂_{v₁} ⋯ ∂_{v_k} F)`. -/
theorem SmoothCKMonogenicOnNhd.ckIteratedDeriv
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {k : ℕ}
    (v : Fin k → ℝ × EuclideanPoint n) :
    SmoothCKMonogenicOnNhd (CliffordAnalysis.ckIteratedDeriv F v) Ω := by
  induction k with
  | zero =>
    have h : CliffordAnalysis.ckIteratedDeriv F v = F := by
      funext y
      simp [CliffordAnalysis.ckIteratedDeriv, ckCoordinates]
    rw [h]
    exact hF
  | succ k ih =>
    have h := (ih (Fin.tail v)).ckDirDeriv hΩ (v 0)
    intro p hp
    refine (h p hp).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hp] with q hq
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (ckCoordinates F)) q :=
      (hF q hq).1.differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
    simp only [CliffordAnalysis.ckDirDeriv, CliffordAnalysis.ckIteratedDeriv]
    rw [ckCoordinates_ckIteratedDeriv, fderiv_continuousMultilinear_apply_const_apply hd,
      iteratedFDeriv_succ_apply_left]

/-- **The right operator through the reversion**: `(∂₀ + D_r) F = ((∂₀ + D) F^†)^†` at a point
where the slice of `F` is differentiable. -/
theorem smoothCKRightDirac_eq_reverse_smoothCKDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2) :
    smoothCKRightDirac F p =
      CliffordAlgebra.reverse (smoothCKDirac (fun q => CliffordAlgebra.reverse (F q)) p) := by
  rw [smoothCKRightDirac, smoothRightDirac_apply_eq_reverse hd, smoothCKDirac, map_add,
    smoothCKTimeDerivative_reverse, CliffordAlgebra.reverse_reverse]
  rfl

/-- `F` is right monogenic at `p` when it is smooth at `p` and its reversion is monogenic
there. -/
theorem smoothCKRightDirac_eq_zero_of_reverse
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : ContDiffAt ℝ ∞ (ckCoordinates F) p)
    (hR : SmoothCKMonogenicAt (fun q => CliffordAlgebra.reverse (F q)) p) :
    smoothCKRightDirac F p = 0 := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2 := by
    have h1 : DifferentiableAt ℝ (ckCoordinates F) (p.1, p.2) := hF.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun x : EuclideanPoint n => (p.1, x)) p.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact h1.comp p.2 h2
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hd, hR.2, map_zero]

/-- **A function homogeneous of negative order vanishes at infinity**: if `G` is continuous off
the origin and `G(t p) = t^{−s} G(p)`, `s > 0`, then `G → 0` at infinity, in coordinates. -/
theorem tendsto_ckCoordinates_cocompact_of_homogeneous
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ContinuousOn (ckCoordinates G) {p | p ≠ 0}) {s : ℝ} (hs : 0 < s)
    (hhom : ∀ t : ℝ, 0 < t → ∀ p : ℝ × EuclideanPoint n, p ≠ 0 → G (t • p) = t ^ (-s) • G p) :
    Tendsto (ckCoordinates G) (cocompact _) (𝓝 0) := by
  set φ := ckSpaceEquiv n
  have hcont : ContinuousOn (ckCoordinates G ∘ φ) (sphere 0 1) := by
    refine hG.comp φ.continuous.continuousOn fun y hy => ?_
    have : y ≠ 0 := ne_of_mem_sphere hy one_ne_zero
    show φ y ≠ 0
    simpa using this
  obtain ⟨M, hM⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).exists_bound_of_continuousOn hcont
  have hb : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 →
      ‖ckCoordinates G (φ y)‖ ≤ M * ‖y‖ ^ (-s) := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hu : ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have hu0 : φ (‖y‖⁻¹ • y) ≠ 0 := by
      have : ‖y‖⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hy
      simpa using this
    have hy' : φ y = ‖y‖ • φ (‖y‖⁻¹ • y) := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hy', ckCoordinates, hhom _ hr _ hu0, map_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hu) (Real.rpow_nonneg hr.le _)
  have hpow : Tendsto (fun y : EuclideanSpace ℝ (Fin (n + 1)) => M * ‖y‖ ^ (-s))
      (cocompact _) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs).comp tendsto_norm_cocompact_atTop).const_mul M
  have h1 : Tendsto (ckCoordinates G ∘ φ) (cocompact _) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [(isCompact_singleton
      (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))).compl_mem_cocompact] with y hy
    exact hb y hy
  rw [← φ.toHomeomorph.map_cocompact, tendsto_map'_iff]
  exact h1

/-! ## The derivatives `W_{l₁…l_k}` of the Cauchy kernel -/

/-- The open set `{p ≠ 0}`. -/
theorem isOpen_ne_zero_ck : IsOpen {p : ℝ × EuclideanPoint n | p ≠ 0} := isOpen_ne

/-- The Cauchy kernel is monogenic off the origin. -/
theorem smoothCKMonogenicOnNhd_ckCauchyKernel_ne_zero :
    SmoothCKMonogenicOnNhd (ckCauchyKernel n) {p | p ≠ 0} :=
  smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun _ hp => mem_ckKernelDomain hp

/-- **The Cauchy kernel of [BDS82, 8.8 (i), pp. 50–51] is left monogenic off the origin**:
`c x̄/|x|^{n+1}` for every real `c`, the book's `E` being `c = ω_{n+1}⁻¹`. -/
theorem smoothCKMonogenicOnNhd_smul_ckCauchyKernel (c : ℝ) :
    SmoothCKMonogenicOnNhd (fun p => c • ckCauchyKernel n p) {p | p ≠ 0} :=
  smoothCKMonogenicOnNhd_ckCauchyKernel_ne_zero.const_smul isOpen_ne_zero_ck c

/-- **The Cauchy kernel of [BDS82, 8.8 (i), pp. 50–51] is right monogenic off the origin**:
`(c x̄/|x|^{n+1}) (∂₀ + D_r) = 0`, the kernel taking reversion-fixed values. -/
theorem smoothCKRightDirac_smul_ckCauchyKernel (c : ℝ) {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    smoothCKRightDirac (fun q => c • ckCauchyKernel n q) p = 0 := by
  have h := smoothCKMonogenicOnNhd_smul_ckCauchyKernel (n := n) c p hp
  refine smoothCKRightDirac_eq_zero_of_reverse h.1 ?_
  simpa only [map_smul, reverse_ckCauchyKernel] using h

/-- **The Cauchy kernel of [BDS82, 8.8 (i), pp. 50–51] vanishes at infinity**, `n ≥ 1`, in
coordinates: `c x̄/|x|^{n+1}` is homogeneous of order `−n`. -/
theorem tendsto_smul_ckCauchyKernel (hn : 1 ≤ n) (c : ℝ) :
    Tendsto (ckCoordinates fun p => c • ckCauchyKernel n p) (cocompact _) (𝓝 0) := by
  refine tendsto_ckCoordinates_cocompact_of_homogeneous (s := n) (fun p hp =>
    ((smoothCKMonogenicOnNhd_smul_ckCauchyKernel c p hp).1.continuousAt).continuousWithinAt)
    (by exact_mod_cast hn) fun t ht p _ => ?_
  rw [ckCauchyKernel_smul ht, smul_comm]

/-- **`∂_{v₁} ⋯ ∂_{v_k} E(t y) = t^{−(n+k)} ∂_{v₁} ⋯ ∂_{v_k} E(y)`**, `t > 0`, `y ≠ 0`: from
`E(t y) = t^{−n} E(y)` and the chain rule for `y ↦ t y`. -/
theorem ckIteratedDeriv_ckCauchyKernel_smul {k : ℕ} (v : Fin k → ℝ × EuclideanPoint n) {t : ℝ}
    (ht : 0 < t) {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    ckIteratedDeriv (ckCauchyKernel n) v (t • y) =
      t ^ (-((n : ℝ) + k)) • ckIteratedDeriv (ckCauchyKernel n) v y := by
  set G := ckCoordinates (ckCauchyKernel n)
  have hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G {p | p ≠ 0} := fun p hp =>
    (smoothCKMonogenicOnNhd_ckCauchyKernel_ne_zero p hp).1.contDiffWithinAt
  have hfeq : G ∘ (t • ContinuousLinearMap.id ℝ (ℝ × EuclideanPoint n)) =
      t ^ (-(n : ℝ)) • G := by
    funext w
    show 𝔈 (ckCauchyKernel n (t • w)) = t ^ (-(n : ℝ)) • 𝔈 (ckCauchyKernel n w)
    rw [ckCauchyKernel_smul ht, map_smul]
  have h1 := iteratedFDeriv_comp_continuousLinearMap_of_isOpen
    (t • ContinuousLinearMap.id ℝ (ℝ × EuclideanPoint n)) isOpen_ne_zero_ck hG (x := y)
    (by simpa [ht.ne'] using hy) k
  have h2 : iteratedFDeriv ℝ k (t ^ (-(n : ℝ)) • G) y =
      t ^ (-(n : ℝ)) • iteratedFDeriv ℝ k G y :=
    iteratedFDeriv_const_smul_apply ((hG.contDiffAt (isOpen_ne_zero_ck.mem_nhds hy)).of_le
      (by exact_mod_cast (ENat.natCast_lt_top k).le))
  rw [hfeq, h2] at h1
  have h3 := congrArg (fun L => L v) h1
  change t ^ (-(n : ℝ)) • iteratedFDeriv ℝ k G y v =
    iteratedFDeriv ℝ k G (t • y) (fun j => t • v j) at h3
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h3
  have htk : (t ^ k : ℝ) ≠ 0 := pow_ne_zero _ ht.ne'
  simp only [ckIteratedDeriv]
  rw [← map_smul]
  congr 1
  rw [show t ^ (-((n : ℝ) + k)) = (t ^ k)⁻¹ * t ^ (-(n : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring,
    mul_smul, h3, smul_smul, inv_mul_cancel₀ htk, one_smul]

/-- `W_{l₁…l_k}(y) = (−1)ᵏ ∂_{y_{l₁}} ⋯ ∂_{y_{l_k}} E(y)` as an iterated derivative. -/
theorem ckCauchyKernelDeriv_eq_ckIteratedDeriv (y : ℝ × EuclideanPoint n) {k : ℕ}
    (l : Fin k → Fin n) :
    ckCauchyKernelDeriv y l = (-1 : ℝ) ^ k •
      ckIteratedDeriv (ckCauchyKernel n) (fun j => ckSpatialDirection (l j)) y :=
  ckCauchyKernelDeriv_eq y l

/-- `W_{l₁…l_k}` takes values fixed by the reversion. -/
theorem reverse_ckCauchyKernelDeriv (y : ℝ × EuclideanPoint n) {k : ℕ} (l : Fin k → Fin n) :
    CliffordAlgebra.reverse (ckCauchyKernelDeriv y l) = ckCauchyKernelDeriv y l :=
  reverse_iteratedFDeriv_ckCoordinates (reverse_ckCauchyKernel_sub y) 0 _

/-- **`W_{l₁…l_k}` is left monogenic in `ℝ^{n+1} ∖ {0}`** [BDS82, 11.4.3, p. 79]. -/
theorem smoothCKMonogenicOnNhd_ckCauchyKernelDeriv {k : ℕ} (l : Fin k → Fin n) :
    SmoothCKMonogenicOnNhd (fun y => ckCauchyKernelDeriv y l) {p | p ≠ 0} := by
  have h := (smoothCKMonogenicOnNhd_ckCauchyKernel_ne_zero (n := n).ckIteratedDeriv
    isOpen_ne_zero_ck (fun j => ckSpatialDirection (l j))).const_smul isOpen_ne_zero_ck
      ((-1 : ℝ) ^ k)
  simpa only [← ckCauchyKernelDeriv_eq_ckIteratedDeriv] using h

/-- **`W_{l₁…l_k}` is right monogenic in `ℝ^{n+1} ∖ {0}`** [BDS82, 11.4.3, p. 79]:
`(∂₀ + D_r) W = 0` off the origin, `W` taking reversion-fixed values. -/
theorem smoothCKRightDirac_ckCauchyKernelDeriv {k : ℕ} (l : Fin k → Fin n)
    {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    smoothCKRightDirac (fun q => ckCauchyKernelDeriv q l) y = 0 := by
  have h := smoothCKMonogenicOnNhd_ckCauchyKernelDeriv l y hy
  refine smoothCKRightDirac_eq_zero_of_reverse h.1 ?_
  simpa only [reverse_ckCauchyKernelDeriv] using h

/-- **`W_{l₁…l_k}` is homogeneous of order `−(n + k)`** [BDS82, 11.4.3, p. 79]:
`W(t y) = t^{−(n+k)} W(y)`, `t > 0`, `y ≠ 0`. -/
theorem ckCauchyKernelDeriv_smul {k : ℕ} (l : Fin k → Fin n) {t : ℝ} (ht : 0 < t)
    {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    ckCauchyKernelDeriv (t • y) l = t ^ (-((n : ℝ) + k)) • ckCauchyKernelDeriv y l := by
  rw [ckCauchyKernelDeriv_eq_ckIteratedDeriv, ckCauchyKernelDeriv_eq_ckIteratedDeriv,
    ckIteratedDeriv_ckCauchyKernel_smul _ ht hy, smul_comm]

/-- **`lim_{y → ∞} W_{l₁…l_k}(y) = 0`** [BDS82, 11.4.3, p. 79], `n ≥ 1`, in coordinates. -/
theorem tendsto_ckCauchyKernelDeriv (hn : 1 ≤ n) {k : ℕ} (l : Fin k → Fin n) :
    Tendsto (ckCoordinates fun y => ckCauchyKernelDeriv y l) (cocompact _) (𝓝 0) := by
  refine tendsto_ckCoordinates_cocompact_of_homogeneous (s := (n : ℝ) + k)
    (fun p hp => ((smoothCKMonogenicOnNhd_ckCauchyKernelDeriv l p hp).1.continuousAt
      ).continuousWithinAt) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                positivity)
    fun t ht p hp => ckCauchyKernelDeriv_smul l ht hp

/-! ## The terms `∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y)` -/

/-- **The `k`-th term `∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y)` of (11.10)** [BDS82, 11.4.2, (11.10),
p. 78], without the weight `1/k!` of `hasSum_ckCauchyKernel_sub_fueter`. -/
def cauchyKernelFueterTerm (n k : ℕ) (x y : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ l : Fin k → Fin n, ckRealize n (ckFueterSymmetrized (List.ofFn l)) x * ckCauchyKernelDeriv y l

/-- **The term is the `k`-th Taylor term of `u ↦ E(y − u)` at `0`** [BDS82, 11.4.3, p. 79],
`n ≥ 1`, `y ≠ 0`: the homogeneous part of degree `k` in `x` of the expansion of `E(y − x)`. -/
theorem cauchyKernelFueterTerm_eq_ckTaylorTerm (hn : 1 ≤ n) {y : ℝ × EuclideanPoint n}
    (hy : y ≠ 0) (k : ℕ) (x : ℝ × EuclideanPoint n) :
    cauchyKernelFueterTerm n k x y = ckTaylorTerm (fun u => ckCauchyKernel n (y - u)) 0 k x :=
  (ckTaylorTerm_ckCauchyKernel_sub hn hy k x).symm

/-- The reversion of `∑_l V_l(x) W_l(y)` is `∑_l W_l(y) V_l(x)`. -/
theorem reverse_cauchyKernelFueterTerm (k : ℕ) (x y : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (cauchyKernelFueterTerm n k x y) = ∑ l : Fin k → Fin n,
      ckCauchyKernelDeriv y l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x := by
  rw [cauchyKernelFueterTerm, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [CliffordAlgebra.reverse.map_mul, reverse_ckCauchyKernelDeriv,
    reverse_ckRealize_ckFueterSymmetrized]

/-- `y ↦ ∑_l W_l(y) V_l(x)` is left monogenic off the origin: a sum of right multiples of the
`W_l`. -/
theorem smoothCKMonogenicOnNhd_sum_ckCauchyKernelDeriv_mul (k : ℕ) (x : ℝ × EuclideanPoint n) :
    SmoothCKMonogenicOnNhd (fun y => ∑ l : Fin k → Fin n,
      ckCauchyKernelDeriv y l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x)
      {p | p ≠ 0} := by
  classical
  have key : ∀ s : Finset (Fin k → Fin n), SmoothCKMonogenicOnNhd (fun y => ∑ l ∈ s,
      ckCauchyKernelDeriv y l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x)
      {p | p ≠ 0} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (smoothCKMonogenicOnNhd_zero (n := n) (Ω := {p | p ≠ 0}))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact SmoothCKMonogenicOnNhd.add isOpen_ne_zero_ck
        (fun p hp => (smoothCKMonogenicOnNhd_ckCauchyKernelDeriv i p hp).mul_const _) ih
  exact key Finset.univ

/-- **The term is left monogenic in `y ∈ ℝ^{n+1} ∖ {0}`** [BDS82, 11.4.3, p. 79], `n ≥ 1`: off the
origin it agrees with `∑_l W_l(y) V_l(x)` (`sum_fueter_mul_ckCauchyKernelDeriv_comm`). -/
theorem smoothCKMonogenicOnNhd_cauchyKernelFueterTerm (hn : 1 ≤ n) (k : ℕ)
    (x : ℝ × EuclideanPoint n) :
    SmoothCKMonogenicOnNhd (fun y => cauchyKernelFueterTerm n k x y) {p | p ≠ 0} := by
  intro p hp
  refine (smoothCKMonogenicOnNhd_sum_ckCauchyKernelDeriv_mul k x p hp).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne_zero_ck.mem_nhds hp] with q hq
  exact (sum_fueter_mul_ckCauchyKernelDeriv_comm hn hq k x).symm

/-- **The term is right monogenic in `y ∈ ℝ^{n+1} ∖ {0}`** [BDS82, 11.4.3, p. 79], `n ≥ 1`: its
reversion `∑_l W_l(y) V_l(x)` is left monogenic. -/
theorem smoothCKRightDirac_cauchyKernelFueterTerm (hn : 1 ≤ n) (k : ℕ)
    (x : ℝ × EuclideanPoint n) {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    smoothCKRightDirac (fun q => cauchyKernelFueterTerm n k x q) y = 0 := by
  refine smoothCKRightDirac_eq_zero_of_reverse
    (smoothCKMonogenicOnNhd_cauchyKernelFueterTerm hn k x y hy).1 ?_
  simpa only [reverse_cauchyKernelFueterTerm] using
    smoothCKMonogenicOnNhd_sum_ckCauchyKernelDeriv_mul k x y hy

/-- **The term is homogeneous of order `−(n + k)` in `y`** [BDS82, 11.4.3, p. 79]:
`T_k(x, t y) = t^{−(n+k)} T_k(x, y)`, `t > 0`, `y ≠ 0`. -/
theorem cauchyKernelFueterTerm_smul_right (k : ℕ) (x : ℝ × EuclideanPoint n) {t : ℝ}
    (ht : 0 < t) {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    cauchyKernelFueterTerm n k x (t • y) =
      t ^ (-((n : ℝ) + k)) • cauchyKernelFueterTerm n k x y := by
  simp only [cauchyKernelFueterTerm, ckCauchyKernelDeriv_smul _ ht hy, mul_smul_comm,
    Finset.smul_sum]

/-- **The term has limit `0` at infinity in `y`** [BDS82, 11.4.3, p. 79], `n ≥ 1`, in
coordinates. -/
theorem tendsto_cauchyKernelFueterTerm (hn : 1 ≤ n) (k : ℕ) (x : ℝ × EuclideanPoint n) :
    Tendsto (ckCoordinates fun y => cauchyKernelFueterTerm n k x y) (cocompact _) (𝓝 0) := by
  refine tendsto_ckCoordinates_cocompact_of_homogeneous (s := (n : ℝ) + k)
    (fun p hp => ((smoothCKMonogenicOnNhd_cauchyKernelFueterTerm hn k x p hp).1.continuousAt
      ).continuousWithinAt) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                positivity)
    fun t ht p hp => cauchyKernelFueterTerm_smul_right k x ht hp

/-- **The term is left monogenic in `x`** [BDS82, 11.4.3, p. 79], `n ≥ 1`, `y ≠ 0`: a Taylor term
of a monogenic function. -/
theorem smoothCKMonogenicOnNhd_cauchyKernelFueterTerm_left (hn : 1 ≤ n) (k : ℕ)
    {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) :
    SmoothCKMonogenicOnNhd (fun x => cauchyKernelFueterTerm n k x y) univ := by
  have h0 : (0 : ℝ × EuclideanPoint n) ∈
      (fun u => y - u) ⁻¹' axialDomain n ckKernelDomain := by
    show y - 0 ∈ axialDomain n ckKernelDomain
    rw [sub_zero]
    exact mem_ckKernelDomain hy
  have h := smoothCKMonogenicOnNhd_ckTaylorTerm hn (isOpen_ckCauchyKernelSubDomain y)
    (smoothCKMonogenicOnNhd_ckCauchyKernel_sub y) h0 k
  have he : (fun x => cauchyKernelFueterTerm n k x y) =
      ckTaylorTerm (fun u => ckCauchyKernel n (y - u)) 0 k :=
    funext fun x => cauchyKernelFueterTerm_eq_ckTaylorTerm hn hy k x
  rw [he]
  exact h

/-- **The term is right monogenic in `x`** [BDS82, 11.4.3, p. 79], `n ≥ 1`, `y ≠ 0`: it is fixed
by the reversion. -/
theorem smoothCKRightDirac_cauchyKernelFueterTerm_left (hn : 1 ≤ n) (k : ℕ)
    {y : ℝ × EuclideanPoint n} (hy : y ≠ 0) (x : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (fun q => cauchyKernelFueterTerm n k q y) x = 0 := by
  have h := smoothCKMonogenicOnNhd_cauchyKernelFueterTerm_left hn k hy
  refine smoothCKRightDirac_eq_zero_of_reverse (h x (mem_univ x)).1 ?_
  have hr : (fun q => CliffordAlgebra.reverse (cauchyKernelFueterTerm n k q y)) =
      fun q => cauchyKernelFueterTerm n k q y := by
    funext q
    rw [reverse_cauchyKernelFueterTerm, cauchyKernelFueterTerm,
      sum_fueter_mul_ckCauchyKernelDeriv_comm hn hy]
  rw [hr]
  exact h x (mem_univ x)

/-- **The term is homogeneous of degree `k` in `x`** [BDS82, 11.4.3, p. 79], `n ≥ 1`, `y ≠ 0`. -/
theorem cauchyKernelFueterTerm_smul_left (hn : 1 ≤ n) (k : ℕ) {y : ℝ × EuclideanPoint n}
    (hy : y ≠ 0) (t : ℝ) (x : ℝ × EuclideanPoint n) :
    cauchyKernelFueterTerm n k (t • x) y = t ^ k • cauchyKernelFueterTerm n k x y := by
  rw [cauchyKernelFueterTerm_eq_ckTaylorTerm hn hy, cauchyKernelFueterTerm_eq_ckTaylorTerm hn hy,
    ckTaylorTerm_smul]

end CK

end CliffordAnalysis
