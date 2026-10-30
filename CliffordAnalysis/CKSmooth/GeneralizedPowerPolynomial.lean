/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedPower
public import CliffordAnalysis.Smooth.Rodrigues
public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension

/-!
# The generalized powers at even integers are polynomial

[DSS92, III.2.3, Remarks 2.3.2 (5), p. 324]: for `α = 2l` the generalized powers are the CK
extensions of polynomials, the inner spherical monogenics of [DSS92, III.2.2]. Since
`x^{2l} = (−|x|²)ˡ`,

`CK(|x|^{2l} Pₖ) = (−1)ˡ CK(x^{2l} Pₖ)`   (`eqOn_innerGeneralizedPower_two_mul`),
`CK(x |x|^{2l} Pₖ) = (−1)ˡ CK(x^{2l+1} Pₖ)`   (`eqOn_outerGeneralizedPower_two_mul`)

on `{|x₀| < |x|}`, `n ≥ 2`, the right sides the realized polynomial CK extensions of `CK/`, by the
uniqueness of the CK extension from `x₀ = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `x^{2l} = (−|x|²)ˡ`. -/
theorem ι_pow_two_mul (x : EuclideanPoint n) (l : ℕ) :
    ιₙ x ^ (2 * l) = ((-1 : ℝ) ^ l * euclideanSqNorm x ^ l) • (1 : EuclideanCliffordAlgebra n) := by
  rw [pow_mul, sq, ι_mul_ι_self, smul_pow, one_pow, neg_pow, mul_comm]

/-- A real multiple of the realized CK extension of a polynomial is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension (c : ℝ) (f : CliffordPolynomial n) :
    SmoothCKMonogenicOnNhd (fun p => c • ckRealize n (ckExtension f) p) univ := by
  intro p _
  have h := ((smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
    (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension f)) p (mem_univ _)).mul_const
      (algebraMap ℝ (EuclideanCliffordAlgebra n) c)
  have hfun :
      (fun q => ckRealize n (ckExtension f) q * algebraMap ℝ (EuclideanCliffordAlgebra n) c) =
      fun q => c • ckRealize n (ckExtension f) q := by
    funext q
    rw [← Algebra.commutes, Algebra.smul_def]
  rwa [hfun] at h

theorem generalizedPowerDomain_point_mem (hn : 1 ≤ n) :
    (((0 : ℝ), (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈
      axialDomain n generalizedPowerDomain := by
  have he : euclideanSqNorm (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n) = 1 := by
    simp only [euclideanSqNorm, euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [mem_axialDomain_generalizedPowerDomain, he]; norm_num

/-- **The inner generalized power at `α = 2l` is polynomial**:
`CK(|x|^{2l} Pₖ) = (−1)ˡ CK(x^{2l} Pₖ)` on `{|x₀| < |x|}`, `n ≥ 2`
[DSS92, III.2.3, Remarks 2.3.2 (5), p. 324]. -/
theorem eqOn_innerGeneralizedPower_two_mul (hn : 2 ≤ n) (l : ℕ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (innerGeneralizedPower (2 * l) k P)
      (fun p => ((-1 : ℝ) ^ l) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * l) P)) p)
      (axialDomain n generalizedPowerDomain) := by
  have hΩ := isOpen_axialDomain (n := n) isOpen_generalizedPowerDomain
  have hG : SmoothCKMonogenicOnNhd (fun p => ((-1 : ℝ) ^ l) •
      ckRealize n (ckExtension (polynomialPositionPower (2 * l) P)) p)
      (axialDomain n generalizedPowerDomain) :=
    (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension _ _).mono (subset_univ _)
  refine fun p hp => (eqOn_innerGeneralizedPower (by omega) _ hP hΩ
    (isPreconnected_axialDomain_generalizedPowerDomain hn) subset_rfl hG
        (generalizedPowerDomain_point_mem (by omega))
    rfl ?_ hp).symm
  rintro ⟨t, x⟩ - ht
  simp only at ht
  subst ht
  simp only
  rw [ckRealize_zero_fst, ckBoundaryEval_ckExtension,
    cliffordPolynomialRealize_polynomialPositionPower,
    ι_pow_two_mul, smul_mul_assoc, one_mul, smul_smul, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul, show (2 * (l : ℝ)) / 2 = (l : ℝ) by ring,
    Real.rpow_natCast]

/-- **The outer generalized power at `β = 2l` is polynomial**:
`CK(x |x|^{2l} Pₖ) = (−1)ˡ CK(x^{2l+1} Pₖ)` on `{|x₀| < |x|}`, `n ≥ 2`. -/
theorem eqOn_outerGeneralizedPower_two_mul (hn : 2 ≤ n) (l : ℕ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (outerGeneralizedPower (2 * l) k P)
      (fun p => ((-1 : ℝ) ^ l) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * l + 1) P)) p)
      (axialDomain n generalizedPowerDomain) := by
  have hΩ := isOpen_axialDomain (n := n) isOpen_generalizedPowerDomain
  have hG : SmoothCKMonogenicOnNhd (fun p => ((-1 : ℝ) ^ l) •
      ckRealize n (ckExtension (polynomialPositionPower (2 * l + 1) P)) p)
      (axialDomain n generalizedPowerDomain) :=
    (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension _ _).mono (subset_univ _)
  refine fun p hp => (eqOn_outerGeneralizedPower (by omega) _ hP hΩ
    (isPreconnected_axialDomain_generalizedPowerDomain hn) subset_rfl hG
        (generalizedPowerDomain_point_mem (by omega))
    rfl ?_ hp).symm
  rintro ⟨t, x⟩ - ht
  simp only at ht
  subst ht
  simp only
  rw [ckRealize_zero_fst, ckBoundaryEval_ckExtension,
    cliffordPolynomialRealize_polynomialPositionPower,
    pow_succ', mul_assoc, ι_pow_two_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [show (2 * (l : ℝ)) / 2 = (l : ℝ) by ring, Real.rpow_natCast]

end CliffordAnalysis
