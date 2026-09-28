/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Distribution.RightDirac
import CliffordAnalysis.Smooth.Inversion
import CliffordAnalysis.Spherical.RadialIntegrability

/-!
# `D E = E D = δ`: the Cauchy kernel is a fundamental solution

[DSS92, II.0.2.2, p. 146]: the Cauchy kernel `E(x) = x̄ / (A_{m+1} |x|^{m+1})` on `ℝ^{m+1}` is
locally integrable, property (3), and, as a left and as a right distribution, satisfies
`∂ₓE = E∂ₓ = δ`, property (4).  [BDS82, 8.8 (ii), pp. 50–51] states the same for its operator on
`ℝ^{m+1}` with `e₀ = 1`, which is not this library's; [DSS92]'s Dirac operator is.  With
`m + 1 = n`, the library's `ℝⁿ`, `x̄ = −x` for a vector and `A_n = σ(S^{n−1})`:

`fundamentalSolution n x = −x / (σ(S^{n−1}) |x|ⁿ) = −σ(S^{n−1})⁻¹ · cauchyKernel n x`,

where `cauchyKernel n x = x/|x|ⁿ` is the unnormalized kernel of `Smooth/CauchyKernel.lean` and
`σ(S^{n−1}) = 2π^{n/2}/Γ(n/2)` is `(sphereMeasure n).real univ` (`Spherical/Polar.lean`).

## Main results

* `locallyIntegrable_cliffordCoordinates_cauchyKernel` — the kernel is locally integrable on
  `ℝⁿ`, for every `n` (property (3)); its size is `|x|^{1−n}`
  (`Spherical/RadialIntegrability.lean`).
* `distributionalDirac_cliffordOfFun_cauchyKernel` — `D (x/|x|ⁿ) = −σ(S^{n−1}) δ`, for every
  `n` (at `n = 0` both sides are `0`), and `distributionalRightDirac_cliffordOfFun_cauchyKernel`,
  `(x/|x|ⁿ) D = −σ(S^{n−1}) δ`.
* `distributionalDirac_cliffordOfFun_fundamentalSolution`,
  `distributionalRightDirac_cliffordOfFun_fundamentalSolution` — **`D E = δ` and `E D = δ`** for
  `n ≥ 1` (property (4)); `..._apply`: `⟨D E, φ⟩ = φ(0) · 1` on every test function.

Here `δ` is `cliffordDelta n`, mathlib's `Distribution.delta 0` times the unit `1` of the
Clifford algebra, and distributions pair with real test functions as everywhere in the
distribution layer (`Distribution/Basic.lean`).  The case `n = 1` is included: there `E` is
`−sign(x) e₁ / 2`, a step function, and the theorem is `e₁ ∂ₓ(−sign(x) e₁ / 2) = −e₁² δ = δ`.

## The proof: regularization, not a divergence theorem

The classical proof cuts out a ball `|x| < ε`, integrates by parts on the rest and evaluates a
sphere term.  Here no domain is cut out.  The regularized kernel

`E_ε(x) = x / (|x|² + ε²)^{n/2}`

is smooth on all of `ℝⁿ`, so the distribution layer's `distributionalDirac_cliffordOfFun`
computes its distributional derivative classically; the Jacobian of its coefficients is
symmetric, so `D E_ε` is the trace, the scalar

`D E_ε = −n ε² (|x|² + ε²)^{−n/2−1}` (`smoothDirac_regularizedCauchyKernel`).

This is an approximate identity: after `x = εy` it is `ε^{−n}` times the fixed profile
`n (|y|² + 1)^{−n/2−1}` (`cauchyMollifier`), whose integral is `σ(S^{n−1})` because in polar
coordinates its radial part `n r^{n−1} (r² + 1)^{−n/2−1}` is the derivative of
`r^n (r² + 1)^{−n/2}`, which rises from `0` to `1` (`integral_cauchyMollifier`).  So
`⟨D E_ε, φ⟩ → −σ(S^{n−1}) φ(0)` by dominated convergence (`tendsto_integral_regularizedDirac`).
On the other side `E_ε = λ_ε E` with `0 ≤ λ_ε ≤ 1` and `λ_ε → 1` off the origin, so
`⟨E_ε, ψ⟩ → ⟨E, ψ⟩` for every test function `ψ`, again by dominated convergence, with the local
integrability of `E` as the dominating bound (`tendsto_cliffordOfFun_regularizedCauchyKernel`);
and `⟨D T, φ⟩` depends only on finitely many values `T(∂ᵢφ)`
(`tendsto_distributionalDirac_apply`).  The two limits agree.  The right-handed statement is the
same argument: reversion fixes `E_ε`, so `E_ε D = D E_ε`.

## What is not here

No Cauchy integral formula and no Cauchy theorem on domains: those need a divergence theorem on
domains (`docs/decisions.md`, D3), which this proof avoids.
-/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The kernel as a scalar multiple of the position vector -/

/-- `x / |x|ⁿ = |x|⁻ⁿ · x`, with `x` read in the Clifford algebra through `ι`. -/
theorem cauchyKernel_eq_smul (x : EuclideanPoint n) :
    cauchyKernel n x = euclideanNormSq x ^ (-(n : ℝ) / 2) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [cauchyKernel, ι_eq_sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cauchyKernelCoeff, smul_smul, mul_comm]

/-! ## Local integrability of the kernel -/

/-- The coordinates of the position vector grow at most linearly in `|x|`. -/
theorem exists_norm_coordinates_ι_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : EuclideanPoint n,
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x)‖ ≤
        C * euclideanNorm x := by
  set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ
        (euclideanSpaceEquiv n).toLinearEquiv.toLinearMap
  refine ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun x => ?_⟩
  have h := (LinearMap.toContinuousLinearMap L).le_opNorm ((euclideanSpaceEquiv n).symm x)
  rw [norm_euclideanSpaceEquiv_symm] at h
  convert h using 2
  simp [L]

/-- The coordinates of the Cauchy kernel are bounded by a multiple of `|x|^{1−n}`. -/
theorem exists_norm_cliffordCoordinates_cauchyKernel_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : EuclideanPoint n,
      ‖cliffordCoordinates (cauchyKernel n) x‖ ≤ C * euclideanNorm x ^ (1 - (n : ℝ)) := by
  obtain ⟨C, hC, hle⟩ := exists_norm_coordinates_ι_le n
  refine ⟨C, hC, fun x => ?_⟩
  rw [cliffordCoordinates_apply, cauchyKernel_eq_smul, map_smul, norm_smul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, norm_zero, mul_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (euclideanNorm_nonneg 0) _)
  have hr : 0 < euclideanNorm x := Real.sqrt_pos.2
    (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (euclideanNormSq_ne_zero hx).symm)
  have hρ : euclideanNormSq x ^ (-(n : ℝ) / 2) = euclideanNorm x ^ (-(n : ℝ)) := by
    rw [← sq_euclideanNorm, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [hρ, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc euclideanNorm x ^ (-(n : ℝ)) * ‖euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x)‖
      ≤ euclideanNorm x ^ (-(n : ℝ)) * (C * euclideanNorm x) :=
        mul_le_mul_of_nonneg_left (hle x) (Real.rpow_pos_of_pos hr _).le
    _ = C * euclideanNorm x ^ (1 - (n : ℝ)) := by
        rw [sub_eq_neg_add, Real.rpow_add_one hr.ne']
        ring

theorem measurable_cliffordCoordinates_cauchyKernel :
    Measurable (cliffordCoordinates (cauchyKernel n)) := by
  have h : cliffordCoordinates (cauchyKernel n) = fun x =>
      euclideanNormSq x ^ (-(n : ℝ) / 2) • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x) := by
    funext x
    rw [cliffordCoordinates_apply, cauchyKernel_eq_smul, map_smul]
  have hρ : Continuous (euclideanNormSq (n := n)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hι : Continuous fun x : EuclideanPoint n => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) x) :=
    (((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n)).continuous_of_finiteDimensional)
  rw [h]
  exact (hρ.measurable.pow_const _).smul hι.measurable

/-- **The Cauchy kernel is locally integrable on `ℝⁿ`** ([DSS92, II.0.2.2, (3), p. 146];
[BDS82, 8.8 (ii), p. 50]), for every `n`: its size is `|x|^{1−n}`, locally integrable for
`n ≥ 1` (`locallyIntegrable_euclideanNorm_rpow_one_sub`), and for `n = 0` the kernel is `0`. -/
theorem locallyIntegrable_cliffordCoordinates_cauchyKernel :
    LocallyIntegrable (cliffordCoordinates (cauchyKernel n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cauchyKernel 0 = 0 := funext fun x => by simp [cauchyKernel]
    rw [h0, cliffordCoordinates_zero]
    exact locallyIntegrable_zero
  obtain ⟨C, hC, hle⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
  refine ((locallyIntegrable_euclideanNorm_rpow_one_sub hn).smul C).mono
    measurable_cliffordCoordinates_cauchyKernel.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine (hle x).trans (le_of_eq ?_)
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC
    (Real.rpow_nonneg (euclideanNorm_nonneg x) _))]

/-! ## The regularized kernel

`E_ε(x) = x / (|x|² + ε²)^{n/2}` is smooth on all of `ℝⁿ` for `ε ≠ 0`, and its Dirac derivative is
the explicit scalar `−n ε² (|x|² + ε²)^{−n/2−1}`: the Jacobian of its coefficients is symmetric,
as for `E` itself, but its trace no longer vanishes. -/

/-- The coefficient `xⱼ (|x|² + ε²)^{−n/2}` of the regularized kernel. -/
def regularizedCauchyKernelCoeff (n : ℕ) (ε : ℝ) (j : Fin n) (x : EuclideanPoint n) : ℝ :=
  x j * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2)

/-- The regularized Cauchy kernel `x / (|x|² + ε²)^{n/2} = ∑ⱼ xⱼ (|x|² + ε²)^{−n/2} eⱼ`. -/
def regularizedCauchyKernel (n : ℕ) (ε : ℝ) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ j, regularizedCauchyKernelCoeff n ε j x • CliffordAlgebra.ι (euclideanQuadraticForm n)
    (standardBasisVector j)

theorem regularizedCauchyKernel_eq_smul (ε : ℝ) (x : EuclideanPoint n) :
    regularizedCauchyKernel n ε x = (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [regularizedCauchyKernel, ι_eq_sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [regularizedCauchyKernelCoeff, smul_smul, mul_comm]

theorem euclideanNormSq_add_sq_pos {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint n) :
    0 < euclideanNormSq x + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (euclideanNormSq_nonneg x) (pow_pos (abs_pos.2 hε) 2 |>.trans_eq
    (sq_abs ε))

/-- `∂ᵢ φⱼ = δᵢⱼ ρ_ε^a + 2a xᵢ xⱼ ρ_ε^(a−1)` along the coordinate line, `ρ_ε = |x|² + ε²`. -/
theorem hasDerivAt_regularizedCauchyKernelCoeff_update {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanPoint n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => regularizedCauchyKernelCoeff n ε j (Function.update x i t))
      (standardBasisVector i j * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) +
        x j * (2 * x i * (-(n : ℝ) / 2) *
          (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))) (x i) := by
  have hρ := ((hasDerivAt_euclideanNormSq_update x i).add_const (ε ^ 2)).rpow_const
    (p := -(n : ℝ) / 2)
    (Or.inl (by rw [Function.update_eq_self]; exact (euclideanNormSq_add_sq_pos hε x).ne'))
  have h := (hasDerivAt_update_apply x i j).mul hρ
  simp only [Function.update_eq_self] at h
  exact h

/-- The trace of the regularized Jacobian: `∑ᵢ ∂ᵢ φᵢ = n ε² ρ_ε^(a−1)`. -/
private theorem regularized_jacobian_trace {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint n) :
    ∑ i, (standardBasisVector i i * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) +
        x i * (2 * x i * (-(n : ℝ) / 2) * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))) =
      n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1) := by
  have hR := (euclideanNormSq_add_sq_pos hε x).ne'
  set P := (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1) with hP
  have hsum : ∑ i, x i * (2 * x i * (-(n : ℝ) / 2) * P) =
      -(n : ℝ) * euclideanNormSq x * P := by
    rw [euclideanNormSq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpow : (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) =
      P * (euclideanNormSq x + ε ^ 2) := by
    rw [hP, Real.rpow_sub_one hR]
    field_simp
  rw [Finset.sum_add_distrib, hsum, hpow]
  simp only [standardBasisVector, Pi.single_eq_same, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Dirac derivative of the regularized kernel** is the scalar
`D E_ε = −n ε² (|x|² + ε²)^{−n/2−1}`. -/
theorem smoothDirac_regularizedCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint n) :
    smoothDirac (regularizedCauchyKernel n ε) x =
      -algebraMap ℝ (EuclideanCliffordAlgebra n)
        (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) := by
  set J : Fin n → Fin n → ℝ := fun i j =>
    standardBasisVector i j * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) +
      x j * (2 * x i * (-(n : ℝ) / 2) * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))
    with hJ
  set e : Fin n → EuclideanCliffordAlgebra n := fun j =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) with he
  have hp : ∀ i, smoothPartial i (regularizedCauchyKernel n ε) x = ∑ j, J i j • e j := fun i =>
    smoothPartial_sum_smul_apply i x (regularizedCauchyKernelCoeff n ε) (J i) e
      (fun j => hasDerivAt_regularizedCauchyKernelCoeff_update hε x i j)
  have hsymm : ∀ i j, J i j = J j i := fun i j => by
    simp only [hJ]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [standardBasisVector, Pi.single_apply, hij, Ne.symm hij, ite_false]
      ring
  have key := (standardCliffordFrame n).sum_smul_mul_of_symm J hsymm
  change ∑ i, e i • smoothPartial i (regularizedCauchyKernel n ε) x = _
  simp_rw [hp]
  calc ∑ i, e i • ∑ j, J i j • e j
      = ∑ i, ∑ j, J i j • (e i * e j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_smul_comm]
    _ = -algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ i, J i i) := key
    _ = _ := by rw [hJ, regularized_jacobian_trace hε x]

/-- The regularized kernel is smooth on all of `ℝⁿ`. -/
theorem cliffordSmooth_regularizedCauchyKernel {ε : ℝ} (hε : ε ≠ 0) :
    CliffordSmooth (regularizedCauchyKernel n ε) := by
  have hρ : ContDiff ℝ ∞ (fun x : EuclideanPoint n => euclideanNormSq x + ε ^ 2) :=
    (ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).pow 2).add contDiff_const
  have hcoeff : ∀ j, ContDiff ℝ ∞ (regularizedCauchyKernelCoeff n ε j) := fun j =>
    (contDiff_apply ℝ ℝ j).mul
      (hρ.rpow_const_of_ne fun x => (euclideanNormSq_add_sq_pos hε x).ne')
  have hcoord : (fun x => euclideanCliffordCoordinateEquiv n (regularizedCauchyKernel n ε x)) =
      fun y => ∑ j, regularizedCauchyKernelCoeff n ε j y • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
    funext y
    simp only [regularizedCauchyKernel, map_sum, map_smul]
  rw [CliffordSmooth, hcoord]
  exact ContDiff.sum fun j _ => (hcoeff j).smul contDiff_const

/-- The distributional Dirac derivative of the regularized kernel, on a test function. -/
theorem distributionalDirac_cliffordOfFun_regularizedCauchyKernel_apply {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓(euclideanOpens n, ℝ)) :
    distributionalDirac n (cliffordOfFun (regularizedCauchyKernel n ε)) φ =
      -(∫ x, φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))) •
        euclideanCliffordCoordinateEquiv n 1 := by
  have hf := cliffordSmooth_regularizedCauchyKernel (n := n) hε
  have hDf : CliffordSmooth (smoothDirac (regularizedCauchyKernel n ε)) :=
    CliffordSmooth.sum Finset.univ fun i _ => (hf.smoothPartial i).clifford_smul _
  rw [distributionalDirac_cliffordOfFun hf, cliffordOfFun_apply hDf]
  have h : ∀ x, φ x • cliffordCoordinates (smoothDirac (regularizedCauchyKernel n ε)) x =
      (-(φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)))) •
        euclideanCliffordCoordinateEquiv n 1 := fun x => by
    rw [cliffordCoordinates_apply, smoothDirac_regularizedCauchyKernel hε,
      Algebra.algebraMap_eq_smul_one, map_neg, map_smul, smul_neg, smul_smul, neg_smul]
  simp_rw [h]
  rw [integral_smul_const, integral_neg]

/-! ## The approximate identity

`n ε² (|x|² + ε²)^{−n/2−1}` is `ε^{−n}` times the fixed profile `n (|y|² + 1)^{−n/2−1}` at
`y = x/ε`, and that profile has integral `σ(S^{n−1})`: in polar coordinates its radial part
`n r^{n−1} (r² + 1)^{−n/2−1}` is the derivative of `r^n (r² + 1)^{−n/2}`, which rises from `0`
to `1`. -/

/-- The radial primitive `r^n (r² + 1)^{−n/2}` has derivative `n r^{n−1} (r² + 1)^{−n/2−1}`. -/
theorem hasDerivAt_radialPrimitive (hn : 0 < n) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2))
      (r ^ (n - 1) * (n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1))) r := by
  have hQ : r ^ 2 + 1 ≠ 0 := by positivity
  have h1 := hasDerivAt_pow n r
  have h2 := ((hasDerivAt_pow 2 r).add_const 1).rpow_const (p := -(n : ℝ) / 2) (Or.inl hQ)
  convert h1.mul h2 using 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hpow : (r ^ 2 + 1) ^ (-((m + 1 : ℕ) : ℝ) / 2) =
      (r ^ 2 + 1) ^ (-((m + 1 : ℕ) : ℝ) / 2 - 1) * (r ^ 2 + 1) := by
    rw [Real.rpow_sub_one hQ]
    field_simp
  rw [hpow]
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- The radial primitive tends to `1` at infinity. -/
theorem tendsto_radialPrimitive :
    Tendsto (fun r : ℝ => r ^ n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => (r ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop two_ne_zero))
  have h1 : Tendsto (fun r : ℝ => r ^ 2 / (r ^ 2 + 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at this
    refine this.congr fun r => ?_
    have hQ : r ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 := h1.rpow_const (p := (n : ℝ) / 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hQ : 0 < r ^ 2 + 1 := by positivity
  rw [Real.div_rpow (sq_nonneg r) hQ.le, div_eq_mul_inv, ← Real.rpow_neg hQ.le, neg_div]
  congr 1
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r n]
  congr 1
  push_cast
  ring

/-- The one-variable integral behind the constant: `∫₀^∞ n r^{n−1} (r² + 1)^{−n/2−1} dr = 1`. -/
theorem integral_Ioi_radialProfile (hn : 0 < n) :
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_radialPrimitive hn 0).continuousAt.continuousWithinAt)
    (fun r _ => hasDerivAt_radialPrimitive hn r) (fun r hr => by
      have : (0 : ℝ) < r := hr
      positivity) tendsto_radialPrimitive]
  simp [zero_pow hn.ne']

theorem integrableOn_Ioi_radialProfile (hn : 0 < n) :
    IntegrableOn (fun r : ℝ => r ^ (n - 1) * (n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    ((hasDerivAt_radialPrimitive hn 0).continuousAt.continuousWithinAt)
    (fun r _ => hasDerivAt_radialPrimitive hn r) (fun r hr => by
      have : (0 : ℝ) < r := hr
      positivity) tendsto_radialPrimitive

/-- The profile `n (|y|² + 1)^{−n/2−1}` of the approximate identity. -/
def cauchyMollifier (n : ℕ) (y : EuclideanPoint n) : ℝ :=
  n * (euclideanNormSq y + 1) ^ (-(n : ℝ) / 2 - 1)

/-- The radial profile `n (r² + 1)^{−n/2−1}` of `cauchyMollifier`. -/
def radialCauchyMollifier (n : ℕ) (r : ℝ) : ℝ :=
  n * (r ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)

theorem cauchyMollifier_eq_radial (y : EuclideanPoint n) :
    cauchyMollifier n y = radialCauchyMollifier n (euclideanNorm y) := by
  simp only [cauchyMollifier, radialCauchyMollifier, sq_euclideanNorm]

theorem cauchyMollifier_nonneg (y : EuclideanPoint n) : 0 ≤ cauchyMollifier n y := by
  have := euclideanNormSq_nonneg y
  unfold cauchyMollifier
  positivity

theorem continuous_cauchyMollifier : Continuous (cauchyMollifier n) := by
  have hρ : Continuous fun y : EuclideanPoint n => euclideanNormSq y + 1 :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).add continuous_const
  exact continuous_const.mul (hρ.rpow_const fun y => Or.inl (by
    have := euclideanNormSq_nonneg y
    positivity))

theorem integrable_cauchyMollifier (hn : 0 < n) : Integrable (cauchyMollifier n) := by
  have h := (integrable_radial_iff hn (g := radialCauchyMollifier n)).2
    (by simpa only [smul_eq_mul, radialCauchyMollifier] using integrableOn_Ioi_radialProfile hn)
  exact h.congr (Eventually.of_forall fun y => (cauchyMollifier_eq_radial y).symm)

/-- **The mass of the approximate identity is the area of the sphere**:
`∫ n (|y|² + 1)^{−n/2−1} dy = σ(S^{n−1})`. -/
theorem integral_cauchyMollifier (hn : 0 < n) :
    ∫ y, cauchyMollifier n y = (sphereMeasure n).real univ := by
  calc ∫ y, cauchyMollifier n y
      = ∫ y, radialCauchyMollifier n (euclideanNorm y) :=
        integral_congr_ae (Eventually.of_forall cauchyMollifier_eq_radial)
    _ = (sphereMeasure n).real univ • ∫ r in Ioi (0 : ℝ),
          r ^ (n - 1) • radialCauchyMollifier n r := integral_radial hn _
    _ = (sphereMeasure n).real univ := by
        simp only [smul_eq_mul, radialCauchyMollifier]
        rw [integral_Ioi_radialProfile hn, mul_one]

/-- The rescaling `x = ε y`: `∫ φ(x) n ε² (|x|² + ε²)^{−n/2−1} dx = ∫ φ(εy) n (|y|² + 1)^{−n/2−1} dy`
for `ε > 0`. -/
theorem integral_regularizedDirac_eq (φ : EuclideanPoint n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) =
      ∫ y, φ (ε • y) * cauchyMollifier n y := by
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanPoint n))
    (fun x => φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))) ε
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at h
  have hεn : ε ^ n ≠ 0 := by positivity
  rw [← mul_inv_cancel_left₀ hεn (∫ x, _), ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [euclideanNormSq_smul, show ε ^ 2 * euclideanNormSq y + ε ^ 2 =
    ε ^ 2 * (euclideanNormSq y + 1) by ring,
    Real.mul_rpow (by positivity) (by have := euclideanNormSq_nonneg y; positivity)]
  have hscale : ε ^ n * (ε ^ 2 * (ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) = 1 := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε n,
      ← Real.rpow_add hε, ← Real.rpow_add hε]
    rw [show (n : ℝ) + ((2 : ℕ) + (2 : ℕ) * (-(n : ℝ) / 2 - 1)) = 0 by push_cast; ring,
      Real.rpow_zero]
  rw [cauchyMollifier]
  linear_combination (φ (ε • y) * n * (euclideanNormSq y + 1) ^ (-(n : ℝ) / 2 - 1)) * hscale

/-- **The approximate identity converges to `σ(S^{n−1}) δ`** on test functions (only continuity
and compact support are used), as `ε → 0⁺`. -/
theorem tendsto_integral_regularizedDirac (hn : 0 < n) (φ : 𝓓(euclideanOpens n, ℝ)) :
    Tendsto (fun ε : ℝ => ∫ x, φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)))
      (𝓝[>] 0) (𝓝 ((sphereMeasure n).real univ * φ 0)) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hlim : Tendsto (fun ε : ℝ => ∫ y, φ (ε • y) * cauchyMollifier n y) (𝓝[>] 0)
      (𝓝 (∫ y, φ 0 * cauchyMollifier n y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C * cauchyMollifier n y)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_)
      ((integrable_cauchyMollifier hn).const_mul C) (Eventually.of_forall fun y => ?_)
    · exact ((φ.continuous.comp (continuous_const_smul ε)).mul
        continuous_cauchyMollifier).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs (cauchyMollifier n y),
        abs_of_nonneg (cauchyMollifier_nonneg y)]
      exact mul_le_mul_of_nonneg_right (hC _) (cauchyMollifier_nonneg y)
    · have h0 : Tendsto (fun ε : ℝ => ε • y) (𝓝[>] 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const y
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ((φ.continuous.tendsto 0).comp h0).mul_const _
  rw [integral_const_mul, integral_cauchyMollifier hn, mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_regularizedDirac_eq φ hε).symm

/-! ## The regularized kernels converge to the kernel as distributions -/

/-- **`E_ε → E` in `𝓓'`** as `ε → 0⁺`: for every test function `ψ`,
`∫ ψ E_ε → ∫ ψ E`.  Dominated convergence, since `E_ε(x) = λ_ε(x) E(x)` with
`0 ≤ λ_ε = (|x|² / (|x|² + ε²))^{n/2} ≤ 1`, and `ψ E` is integrable because `E` is locally
integrable. -/
theorem tendsto_cliffordOfFun_regularizedCauchyKernel (ψ : 𝓓(euclideanOpens n, ℝ)) :
    Tendsto (fun ε : ℝ => cliffordOfFun (regularizedCauchyKernel n ε) ψ) (𝓝[>] 0)
      (𝓝 (cliffordOfFun (cauchyKernel n) ψ)) := by
  have hK := (locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n)).locallyIntegrableOn
    (euclideanOpens n : Set (EuclideanPoint n))
  set v : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
    euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x) with hv
  have hKv : ∀ x, cliffordCoordinates (cauchyKernel n) x =
      euclideanNormSq x ^ (-(n : ℝ) / 2) • v x := fun x => by
    rw [cliffordCoordinates_apply, cauchyKernel_eq_smul, map_smul]
  have hKεv : ∀ ε x, cliffordCoordinates (regularizedCauchyKernel n ε) x =
      (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2) • v x := fun ε x => by
    rw [cliffordCoordinates_apply, regularizedCauchyKernel_eq_smul, map_smul]
  have hv0 : v 0 = 0 := by simp [hv]
  rw [cliffordOfFun, Distribution.ofFun_apply hK]
  have hlim : Tendsto (fun ε : ℝ => ∫ x, ψ x • cliffordCoordinates (regularizedCauchyKernel n ε) x)
      (𝓝[>] 0) (𝓝 (∫ x, ψ x • cliffordCoordinates (cauchyKernel n) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖ψ x • cliffordCoordinates (cauchyKernel n) x‖) ?_ ?_
      (ψ.integrable_smul hK).norm (Eventually.of_forall fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (ψ.continuous.smul (cliffordSmooth_regularizedCauchyKernel
        (ne_of_gt hε)).continuous_cliffordCoordinates).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp [cauchyKernel_eq_smul, regularizedCauchyKernel_eq_smul]
      have hρ : 0 < euclideanNormSq x :=
        lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
      rw [hKεv, hKv, norm_smul, norm_smul, norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
        (by positivity) _), abs_of_pos (Real.rpow_pos_of_pos hρ _)]
      exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_right (sq_nonneg ε))
        (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
    · rcases eq_or_ne x 0 with rfl | hx
      · simp [cauchyKernel_eq_smul, regularizedCauchyKernel_eq_smul]
      have hρ : 0 < euclideanNormSq x :=
        lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
      have h1 : Tendsto (fun ε : ℝ => euclideanNormSq x + ε ^ 2) (𝓝 0)
          (𝓝 (euclideanNormSq x)) := by
        have := ((continuous_pow 2).tendsto (0 : ℝ)).const_add (euclideanNormSq x)
        simpa using this
      have h2 := (h1.rpow_const (p := -(n : ℝ) / 2) (Or.inl hρ.ne')).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [hKεv, hKv]
      exact (h2.smul_const (v x)).const_smul (ψ x)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cliffordOfFun_apply (cliffordSmooth_regularizedCauchyKernel (ne_of_gt hε)) ψ).symm

/-! ## The Dirac delta and the theorem -/

/-- The Clifford-valued Dirac delta at the origin, `φ ↦ φ(0) · 1`: mathlib's real
`Distribution.delta 0` times the unit of the Clifford algebra, in coordinates. -/
def cliffordDelta (n : ℕ) : CliffordDistribution n :=
  Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (euclideanCliffordCoordinateEquiv n 1))
    (Distribution.delta 0)

@[simp]
theorem cliffordDelta_apply (φ : 𝓓(euclideanOpens n, ℝ)) :
    cliffordDelta n φ = φ 0 • euclideanCliffordCoordinateEquiv n 1 := by
  simp [cliffordDelta]

/-- The value `(D T)(φ)` depends continuously on the values of `T` at test functions: if
`T_ε(ψ) → T(ψ)` for every `ψ`, then `(D T_ε)(φ) → (D T)(φ)`.  This is all the continuity of
`distributionalDirac` the limit argument needs. -/
theorem tendsto_distributionalDirac_apply {ι : Type*} {l : Filter ι}
    {T : ι → CliffordDistribution n} {S : CliffordDistribution n}
    (h : ∀ ψ, Tendsto (fun k => T k ψ) l (𝓝 (S ψ))) (φ : 𝓓(euclideanOpens n, ℝ)) :
    Tendsto (fun k => distributionalDirac n (T k) φ) l (𝓝 (distributionalDirac n S φ)) := by
  simp only [distributionalDirac_apply, sum_apply,
    Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]
  exact tendsto_finsetSum _ fun i _ =>
    ((cliffordGeneratorCoordinateMap n i).continuous.tendsto _).comp (h _).neg

/-- **`D (x/|x|ⁿ) = −σ(S^{n−1}) δ`, on a test function.**  For every `n` and every test function
`φ`, the distributional Dirac derivative of the kernel `x/|x|ⁿ` sends `φ` to
`−σ(S^{n−1}) φ(0) · 1`.  At `n = 0` both sides vanish. -/
theorem distributionalDirac_cliffordOfFun_cauchyKernel_apply (φ : 𝓓(euclideanOpens n, ℝ)) :
    distributionalDirac n (cliffordOfFun (cauchyKernel n)) φ =
      -((sphereMeasure n).real univ * φ 0) • euclideanCliffordCoordinateEquiv n 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cauchyKernel 0 = 0 := funext fun x => by simp [cauchyKernel]
    simp [h0, sphereMeasure_real_univ]
  have hT := tendsto_distributionalDirac_apply
    (tendsto_cliffordOfFun_regularizedCauchyKernel (n := n)) φ
  have hE : Tendsto (fun ε : ℝ => distributionalDirac n (cliffordOfFun
      (regularizedCauchyKernel n ε)) φ) (𝓝[>] 0)
      (𝓝 (-((sphereMeasure n).real univ * φ 0) • euclideanCliffordCoordinateEquiv n 1)) := by
    refine ((tendsto_integral_regularizedDirac hn φ).neg.smul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (distributionalDirac_cliffordOfFun_regularizedCauchyKernel_apply (ne_of_gt hε) φ).symm
  exact tendsto_nhds_unique hT hE

/-- **`D (x/|x|ⁿ) = −σ(S^{n−1}) δ`** as distributions, for every `n`. -/
theorem distributionalDirac_cliffordOfFun_cauchyKernel :
    distributionalDirac n (cliffordOfFun (cauchyKernel n)) =
      -(sphereMeasure n).real univ • cliffordDelta n := by
  ext φ : 1
  rw [distributionalDirac_cliffordOfFun_cauchyKernel_apply, smul_apply,
    cliffordDelta_apply, smul_smul, neg_mul]

/-! ## The fundamental solution -/

/-- **The fundamental solution of `D`**, `E(x) = −x / (σ(S^{n−1}) |x|ⁿ) = x̄ / (A_n |x|ⁿ)`: the
Cauchy kernel of [DSS92, II.0.2.2, p. 146] with its normalizing constant, the area
`A_n = σ(S^{n−1}) = 2π^{n/2}/Γ(n/2)` (`sphereMeasure_real_univ_eq_two_mul`). -/
def fundamentalSolution (n : ℕ) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  -((sphereMeasure n).real univ)⁻¹ • cauchyKernel n x

/-- The embedding commutes with a real multiple of the (locally integrable) kernel. -/
theorem cliffordOfFun_const_smul_cauchyKernel (c : ℝ) :
    cliffordOfFun (fun x => c • cauchyKernel n x) = c • cliffordOfFun (cauchyKernel n) := by
  have hK := locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n)
  have hcoord : cliffordCoordinates (fun x => c • cauchyKernel n x) =
      c • cliffordCoordinates (cauchyKernel n) := by
    funext x
    simp [cliffordCoordinates_apply, map_smul]
  have hcK : LocallyIntegrable (cliffordCoordinates (fun x => c • cauchyKernel n x)) := by
    rw [hcoord]
    exact hK.smul c
  ext φ : 1
  rw [smul_apply, cliffordOfFun, cliffordOfFun,
    Distribution.ofFun_apply (hcK.locallyIntegrableOn _),
    Distribution.ofFun_apply (hK.locallyIntegrableOn _), hcoord, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply]
  rw [smul_comm]

theorem sphereMeasure_real_univ_pos (hn : 0 < n) : 0 < (sphereMeasure n).real univ := by
  rw [sphereMeasure_real_univ_eq_two_mul]
  have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  positivity

/-- **`D E = δ`** ([DSS92, II.0.2.2, (4), p. 146]; the analogue of [BDS82, 8.8 (ii),
pp. 50–51] for this library's Dirac operator): for `n ≥ 1` the normalized Cauchy kernel
`E(x) = −x / (σ(S^{n−1}) |x|ⁿ)` is a fundamental solution of the distributional Dirac operator. -/
theorem distributionalDirac_cliffordOfFun_fundamentalSolution (hn : 0 < n) :
    distributionalDirac n (cliffordOfFun (fundamentalSolution n)) = cliffordDelta n := by
  have hσ := (sphereMeasure_real_univ_pos hn).ne'
  change distributionalDirac n (cliffordOfFun
    (fun x => -((sphereMeasure n).real univ)⁻¹ • cauchyKernel n x)) = _
  rw [cliffordOfFun_const_smul_cauchyKernel, map_smul,
    distributionalDirac_cliffordOfFun_cauchyKernel, smul_smul]
  field_simp
  simp

/-- `D E = δ` on a test function: `⟨D E, φ⟩ = φ(0) · 1`. -/
theorem distributionalDirac_cliffordOfFun_fundamentalSolution_apply (hn : 0 < n)
    (φ : 𝓓(euclideanOpens n, ℝ)) :
    distributionalDirac n (cliffordOfFun (fundamentalSolution n)) φ =
      φ 0 • euclideanCliffordCoordinateEquiv n 1 := by
  rw [distributionalDirac_cliffordOfFun_fundamentalSolution hn, cliffordDelta_apply]

/-! ## The right-handed statement: `E D = δ` -/

/-- Reversion fixes the regularized kernel, as it fixes the kernel. -/
@[simp]
theorem smoothReverse_regularizedCauchyKernel (ε : ℝ) :
    smoothReverse (regularizedCauchyKernel n ε) = regularizedCauchyKernel n ε := by
  funext x
  change CliffordAlgebra.reverse (regularizedCauchyKernel n ε x) = regularizedCauchyKernel n ε x
  rw [regularizedCauchyKernel, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, CliffordAlgebra.reverse_ι]

/-- The right Dirac derivative of the regularized kernel is the same scalar as the left one. -/
theorem smoothRightDirac_regularizedCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint n) :
    smoothRightDirac (regularizedCauchyKernel n ε) x =
      -algebraMap ℝ (EuclideanCliffordAlgebra n)
        (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) := by
  rw [smoothRightDirac_apply_eq_reverse
    ((cliffordSmooth_regularizedCauchyKernel hε).differentiable_cliffordCoordinates x),
    smoothReverse_regularizedCauchyKernel, smoothDirac_regularizedCauchyKernel hε, map_neg,
    CliffordAlgebra.reverse.commutes]

/-- The distributional right Dirac derivative of the regularized kernel, on a test function. -/
theorem distributionalRightDirac_cliffordOfFun_regularizedCauchyKernel_apply {ε : ℝ}
    (hε : ε ≠ 0) (φ : 𝓓(euclideanOpens n, ℝ)) :
    distributionalRightDirac n (cliffordOfFun (regularizedCauchyKernel n ε)) φ =
      -(∫ x, φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1))) •
        euclideanCliffordCoordinateEquiv n 1 := by
  have hf := cliffordSmooth_regularizedCauchyKernel (n := n) hε
  have hDf : CliffordSmooth (smoothRightDirac (regularizedCauchyKernel n ε)) :=
    CliffordSmooth.sum Finset.univ fun i _ =>
      (hf.smoothPartial i).comp_linearMap (LinearMap.mulRight ℝ _)
  rw [distributionalRightDirac_cliffordOfFun hf, cliffordOfFun_apply hDf]
  have h : ∀ x, φ x • cliffordCoordinates (smoothRightDirac (regularizedCauchyKernel n ε)) x =
      (-(φ x * (n * ε ^ 2 * (euclideanNormSq x + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)))) •
        euclideanCliffordCoordinateEquiv n 1 := fun x => by
    rw [cliffordCoordinates_apply, smoothRightDirac_regularizedCauchyKernel hε,
      Algebra.algebraMap_eq_smul_one, map_neg, map_smul, smul_neg, smul_smul, neg_smul]
  simp_rw [h]
  rw [integral_smul_const, integral_neg]

/-- The right-handed counterpart of `tendsto_distributionalDirac_apply`. -/
theorem tendsto_distributionalRightDirac_apply {ι : Type*} {l : Filter ι}
    {T : ι → CliffordDistribution n} {S : CliffordDistribution n}
    (h : ∀ ψ, Tendsto (fun k => T k ψ) l (𝓝 (S ψ))) (φ : 𝓓(euclideanOpens n, ℝ)) :
    Tendsto (fun k => distributionalRightDirac n (T k) φ) l
      (𝓝 (distributionalRightDirac n S φ)) := by
  simp only [distributionalRightDirac_apply, sum_apply,
    Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]
  exact tendsto_finsetSum _ fun i _ =>
    ((cliffordGeneratorRightCoordinateMap n i).continuous.tendsto _).comp (h _).neg

/-- **`(x/|x|ⁿ) D = −σ(S^{n−1}) δ`, on a test function**, for every `n`. -/
theorem distributionalRightDirac_cliffordOfFun_cauchyKernel_apply
    (φ : 𝓓(euclideanOpens n, ℝ)) :
    distributionalRightDirac n (cliffordOfFun (cauchyKernel n)) φ =
      -((sphereMeasure n).real univ * φ 0) • euclideanCliffordCoordinateEquiv n 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cauchyKernel 0 = 0 := funext fun x => by simp [cauchyKernel]
    simp [h0, sphereMeasure_real_univ]
  have hT := tendsto_distributionalRightDirac_apply
    (tendsto_cliffordOfFun_regularizedCauchyKernel (n := n)) φ
  have hE : Tendsto (fun ε : ℝ => distributionalRightDirac n (cliffordOfFun
      (regularizedCauchyKernel n ε)) φ) (𝓝[>] 0)
      (𝓝 (-((sphereMeasure n).real univ * φ 0) • euclideanCliffordCoordinateEquiv n 1)) := by
    refine ((tendsto_integral_regularizedDirac hn φ).neg.smul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (distributionalRightDirac_cliffordOfFun_regularizedCauchyKernel_apply
      (ne_of_gt hε) φ).symm
  exact tendsto_nhds_unique hT hE

/-- **`(x/|x|ⁿ) D = −σ(S^{n−1}) δ`** as distributions, for every `n`. -/
theorem distributionalRightDirac_cliffordOfFun_cauchyKernel :
    distributionalRightDirac n (cliffordOfFun (cauchyKernel n)) =
      -(sphereMeasure n).real univ • cliffordDelta n := by
  ext φ : 1
  rw [distributionalRightDirac_cliffordOfFun_cauchyKernel_apply, smul_apply,
    cliffordDelta_apply, smul_smul, neg_mul]

/-- **`E D = δ`** ([DSS92, II.0.2.2, (4), p. 146]; [BDS82, 8.8 (ii), pp. 50–51] for its
operator): for `n ≥ 1` the normalized Cauchy kernel is also a right fundamental solution. -/
theorem distributionalRightDirac_cliffordOfFun_fundamentalSolution (hn : 0 < n) :
    distributionalRightDirac n (cliffordOfFun (fundamentalSolution n)) = cliffordDelta n := by
  have hσ := (sphereMeasure_real_univ_pos hn).ne'
  change distributionalRightDirac n (cliffordOfFun
    (fun x => -((sphereMeasure n).real univ)⁻¹ • cauchyKernel n x)) = _
  rw [cliffordOfFun_const_smul_cauchyKernel, map_smul,
    distributionalRightDirac_cliffordOfFun_cauchyKernel, smul_smul]
  field_simp
  simp

end CliffordAnalysis
