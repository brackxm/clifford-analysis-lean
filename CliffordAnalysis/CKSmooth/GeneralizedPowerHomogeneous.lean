/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedPower

/-!
# The generalized powers are homogeneous

[DSS92, III.2.3, Remarks 2.3.2 (2), p. 322]: the axially monogenic generalized powers are
homogeneous. On `{|x₀| < |x|}`, for `t > 0`,

`CK(|x|^γ Pₖ)(t x) = t^{γ+k} CK(|x|^γ Pₖ)(x)`   (`innerGeneralizedPower_smul`),
`CK(x |x|^γ Pₖ)(t x) = t^{γ+k+1} CK(x |x|^γ Pₖ)(x)`   (`outerGeneralizedPower_smul`),

since their coefficients `s^{α/2} R(x₀²/s)`, `x₀ s^{α/2−1} R'(x₀²/s)` (and the outer ones) scale
with `(x₀, s) ↦ (t x₀, t² s)` and `Pₖ` is homogeneous of degree `k`. In the source's normalization
`Pₖ(ξ)`, `ξ = x/|x|`, the degree is the exponent itself.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- `(t² s)^{c/2} = t^c s^{c/2}` for `t, s > 0`. -/
theorem sq_mul_rpow_half {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : ℝ) :
    (t ^ 2 * s) ^ (c / 2) = t ^ c * s ^ (c / 2) := by
  rw [Real.mul_rpow (by positivity) hs.le, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
  congr 2; push_cast; ring

theorem euclideanSqNorm_smul (t : ℝ) (x : EuclideanPoint n) :
    euclideanSqNorm (t • x) = t ^ 2 * euclideanSqNorm x := by
  simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]

/-- **The inner generalized powers are homogeneous** [DSS92, III.2.3, Remarks 2.3.2 (2), p. 322]:
`CK(|x|^γ Pₖ)(t x) = t^{γ+k} CK(|x|^γ Pₖ)(x)` for `t > 0` on `{|x₀| < |x|}`. -/
theorem innerGeneralizedPower_smul (γ : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {t : ℝ} (ht : 0 < t) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n generalizedPowerDomain) :
    innerGeneralizedPower γ k P (t • p) = (t ^ γ * t ^ k) • innerGeneralizedPower γ k P p := by
  have hs : 0 < euclideanSqNorm p.2 := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  simp only [innerGeneralizedPower, smoothAxialMul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    euclideanSqNorm_smul, generalizedPowerA, generalizedPowerB, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP]
  have hq : (t * p.1) ^ 2 / (t ^ 2 * euclideanSqNorm p.2) = p.1 ^ 2 / euclideanSqNorm p.2 := by
    field_simp
  rw [hq, sq_mul_rpow_half ht hs, show γ / 2 - 1 = (γ - 2) / 2 by ring, sq_mul_rpow_half ht hs,
    show (γ - 2) / 2 = γ / 2 - 1 by ring]
  have h2 : t ^ (γ - 2) * t * t = t ^ γ := by
    rw [mul_assoc, ← pow_two, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num
  rw [smul_mul_smul_comm]
  linear_combination (norm := module) h2 • ((p.1 * euclideanSqNorm p.2 ^ (γ / 2 - 1) *
    realPowerSeries (generalizedPowerCoeffB γ ((n : ℝ) + 2 * k)) (p.1 ^ 2 / euclideanSqNorm p.2) *
        t ^ k) •
      (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * cliffordPolynomialRealize n P p.2))

/-- **The outer generalized powers are homogeneous** [DSS92, III.2.3, Remarks 2.3.2 (2), p. 322]:
`CK(x |x|^γ Pₖ)(t x) = t^{γ+k+1} CK(x |x|^γ Pₖ)(x)` for `t > 0` on `{|x₀| < |x|}`. -/
theorem outerGeneralizedPower_smul (γ : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {t : ℝ} (ht : 0 < t) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n generalizedPowerDomain) :
    outerGeneralizedPower γ k P (t • p) = (t ^ γ * t * t ^ k) • outerGeneralizedPower γ k P p := by
  have hs : 0 < euclideanSqNorm p.2 := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  simp only [outerGeneralizedPower, smoothAxialMul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    euclideanSqNorm_smul, generalizedPowerOuterA, generalizedPowerA, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP]
  have hq : (t * p.1) ^ 2 / (t ^ 2 * euclideanSqNorm p.2) = p.1 ^ 2 / euclideanSqNorm p.2 := by
    field_simp
  rw [hq, sq_mul_rpow_half ht hs, smul_mul_smul_comm]
  module

end CliffordAnalysis
