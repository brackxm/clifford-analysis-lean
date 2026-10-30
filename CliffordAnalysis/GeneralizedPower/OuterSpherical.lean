/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Continuation
public import CliffordAnalysis.CKSmooth.GeneralizedPowerPolynomial

/-!
# The generalized powers of degree `−n − s` off the origin

[DSS92, III.2.3, Remarks 2.3.2 (5), p. 324]: at `s = 2l + k` and `s = 2l + 1 + k` the inner and
outer powers are the polynomials `(−1)ˡ CK(x^{2l} Pₖ)` and `(−1)ˡ CK(x^{2l+1} Pₖ)`
(`CKSmooth/GeneralizedPowerPolynomial.lean`), "consequently, by inversion", the powers of degree `−n
− s` are monogenic off the origin. With `J f(x) = x̄/|x|^{n+1} f(−x̄/|x|²)` and (2.11), for `n ≥ 2`,

`CK(x |x|^{−n−1−2l−2k} Pₖ) = −J[(−1)ˡ CK(x^{2l} Pₖ)]`   (`eqOn_outerGeneralizedPower_neg_two_mul`),
`CK(|x|^{−n−1−2l−2k} Pₖ) = J[(−1)ˡ CK(x^{2l+1} Pₖ)]`   (`eqOn_innerGeneralizedPower_neg_two_mul`)

on `{|x₀| < |x|}`, the right sides monogenic on `ℝ^{n+1} ∖ {0}`, the axis included. In the
library's normalization `Pₖ(x)` these are of degree `−n − 2l − k` and `−n − 2l − 1 − k`, the
source's `q_{−m−s,k,m} Pₖ(ξ)`, `s = 2l + k`, and `p_{−m−s,k,m} Pₖ(ξ)`, `s = 2l + 1 + k`. That
they generate `M⁻(m + 1; s)` is `FunctionTheory/OuterMonogenicCK.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- The inversion of a function monogenic on `ℝ^{n+1}` is monogenic off the origin. -/
theorem smoothCKMonogenicOnNhd_ckReflectedInversion_of_univ
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : SmoothCKMonogenicOnNhd F univ) :
    SmoothCKMonogenicOnNhd (ckInversion fun q => F (-q)) {p | p ≠ 0} := fun _ hp =>
  SmoothCKMonogenicAt.ckInversion hp (SmoothCKMonogenicAt.comp_neg (hF _ (mem_univ _)))

/-- **The outer powers of degree `−n − s`, `s = 2l + k`, off the origin** [DSS92, III.2.3,
Remarks 2.3.2 (5), p. 324], `n ≥ 2`: `CK(x |x|^{−n−1−2l−2k} Pₖ)` is the restriction to
`{|x₀| < |x|}` of `−J[(−1)ˡ CK(x^{2l} Pₖ)]`, monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem eqOn_outerGeneralizedPower_neg_two_mul (hn : 2 ≤ n) (l : ℕ) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (fun p => -ckInversion (fun q => ((-1 : ℝ) ^ l) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * l) P)) (-q)) p) {p | p ≠ 0} ∧
      EqOn (fun p => -ckInversion (fun q => ((-1 : ℝ) ^ l) •
          ckRealize n (ckExtension (polynomialPositionPower (2 * l) P)) (-q)) p)
        (outerGeneralizedPower (-((n : ℝ) + 1) - 2 * l - 2 * k) k P)
            (axialDomain n generalizedPowerDomain) := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p ≠ 0} := isOpen_ne
  refine ⟨?_, fun p hp => ?_⟩
  · simpa using (smoothCKMonogenicOnNhd_ckReflectedInversion_of_univ
      (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension ((-1 : ℝ) ^ l) _)).const_smul hO (-1)
  · have h := eqOn_ckReflectedInversion_of_eqOn (eqOn_innerGeneralizedPower_two_mul hn l hP).symm hp
    simp only at h ⊢
    rw [h, eqOn_ckReflectedInversion_innerGeneralizedPower hn _ hP hp, neg_neg]

/-- **The inner powers of degree `−n − s`, `s = 2l + 1 + k`, off the origin** [DSS92, III.2.3,
Remarks 2.3.2 (5), p. 324], `n ≥ 2`: `CK(|x|^{−n−1−2l−2k} Pₖ)` is the restriction to
`{|x₀| < |x|}` of `J[(−1)ˡ CK(x^{2l+1} Pₖ)]`, monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem eqOn_innerGeneralizedPower_neg_two_mul (hn : 2 ≤ n) (l : ℕ) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (ckInversion fun q => ((-1 : ℝ) ^ l) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * l + 1) P)) (-q)) {p | p ≠ 0} ∧
      EqOn (ckInversion fun q => ((-1 : ℝ) ^ l) •
          ckRealize n (ckExtension (polynomialPositionPower (2 * l + 1) P)) (-q))
        (innerGeneralizedPower (-((n : ℝ) + 1) - 2 * l - 2 * k) k P)
            (axialDomain n generalizedPowerDomain) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h := smoothCKMonogenicOnNhd_ckReflectedInversion_of_univ
      (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension ((-1 : ℝ) ^ l)
        (polynomialPositionPower (2 * l + 1) P))
    exact h
  have h := eqOn_ckReflectedInversion_of_eqOn (eqOn_outerGeneralizedPower_two_mul hn l hP).symm hp
  rw [h, eqOn_ckReflectedInversion_outerGeneralizedPower hn _ hP hp]

end CliffordAnalysis
