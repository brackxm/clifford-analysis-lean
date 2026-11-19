/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.FischerOrthogonal

/-!
# The Laplacian is onto on real polynomials

For `n ≥ 1` every real polynomial in `n` variables is the Laplacian of a polynomial
(`scalarLaplacian_surjective`).  This is the polynomial case of the surjectivity of `Δ` on
`C^∞(Ω̃)` that [BDS02, proof of Theorem 1, p. 1559] quotes from Trèves, and it is what the
construction of conjugate harmonics in `CK/ConjugatePotential.lean` consumes.

## The argument

It is the scalar Fischer decomposition read backwards.  A homogeneous `p` of degree `d` is
`∑ⱼ |x|^{2j} Hⱼ` with `Hⱼ` harmonic of degree `d − 2j` (`exists_scalarHarmonicFischer_decomposition`),
and the radial Laplacian identity

`Δ(|x|^{2(j+1)} H) = 2(j+1)(2k+n+2j) · |x|^{2j} H`   (`scalarLaplacian_scalarRadiusSq_pow_succ_mul`)

has a nonzero constant once `n ≥ 1`, so each piece is `Δ` of a multiple of `|x|^{2(j+1)} Hⱼ`.
A general polynomial is the sum of its homogeneous components.

For `n = 0` the Laplacian is the zero map on the constants, and the statement fails.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- `|x|^{2m} H` is a Laplacian for `H` harmonic, once `n ≥ 1`. -/
theorem scalarRadiusSq_pow_mul_mem_range_scalarLaplacian
    {n k : ℕ} (hn : 0 < n) (m : ℕ) {H : MvPolynomial (Fin n) ℝ}
    (hH : H ∈ scalarHarmonicSubmodule n k) :
    scalarRadiusSq n ^ m * H ∈ LinearMap.range (scalarLaplacian (n := n)) := by
  have hc : ((2 * (m + 1) * (2 * k + n + 2 * m) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * (m + 1) * (2 * k + n + 2 * m) ≠ 0)
  refine ⟨((2 * (m + 1) * (2 * k + n + 2 * m) : ℕ) : ℝ)⁻¹ •
    (scalarRadiusSq n ^ (m + 1) * H), ?_⟩
  rw [map_smul, scalarLaplacian_scalarRadiusSq_pow_succ_mul m hH,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]

@[deprecated (since := "2026-11-18")]
alias scalarRadiusSquared_pow_mul_mem_range_scalarLaplacian :=
  scalarRadiusSq_pow_mul_mem_range_scalarLaplacian

/-- A homogeneous polynomial is a Laplacian, once `n ≥ 1`. -/
theorem mem_range_scalarLaplacian_of_isHomogeneous
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    p ∈ LinearMap.range (scalarLaplacian (n := n)) := by
  obtain ⟨H, hH, rfl⟩ := exists_scalarHarmonicFischer_decomposition hn hp
  refine Submodule.sum_mem _ fun j hj => ?_
  exact scalarRadiusSq_pow_mul_mem_range_scalarLaplacian hn j
    ((mem_scalarHarmonicSubmodule _).mpr (hH j hj))

/-- **The Laplacian is onto on real polynomials in `n ≥ 1` variables.** -/
theorem scalarLaplacian_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (scalarLaplacian (n := n)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro p _
  rw [← MvPolynomial.sum_homogeneousComponent p]
  exact Submodule.sum_mem _ fun d _ =>
    mem_range_scalarLaplacian_of_isHomogeneous hn
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)

/-- **For `n = 0` the Laplacian is not onto**: it is the zero map on the constants. -/
theorem not_scalarLaplacian_surjective_zero :
    ¬ Function.Surjective (scalarLaplacian (n := 0)) := by
  intro h
  obtain ⟨q, hq⟩ := h 1
  rw [scalarLaplacian_apply, Finset.univ_eq_empty, Finset.sum_empty] at hq
  exact zero_ne_one hq

end CliffordAnalysis
