/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.RealizationIntertwining

/-!
# Fueter–Sce and Sommen on polynomials, from the smooth theorems

A second proof of the polynomial Fueter–Sce theorem (`ckDirac_ckLaplacian_iterate_ckPosition_pow`,
`CK/FueterSce.lean`) and of Sommen's theorem
(`ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`, `CK/Sommen.lean`), independent of
Sce's recursion on coefficient arrays: `(x₀ + x)ᵏ` realizes to the axial function of the
holomorphic `zᵏ` (`ckRealize_ckPosition_pow`), the smooth theorems of `Axial/FueterSce.lean` and
`Axial/Sommen.lean` apply to it, and the realization is injective and intertwines the operators
(`ckRealize_injective`, `smoothCKDirac_ckRealize`, `smoothCKLaplacian_iterate_ckRealize`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- **The Fueter–Sce theorem on polynomials, from the smooth one**, for odd `n = 2m + 1`:
`Δ_{n+1}^{(n−1)/2} (x₀ + x)ᵏ` is monogenic.  The statement of
`ckDirac_ckLaplacian_iterate_ckPosition_pow`, proved by realizing and applying
`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth (m k : ℕ) :
    ckDirac (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k)) = 0 := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann k
  apply ckRealize_injective
  rw [map_zero, ← smoothCKDirac_ckRealize, ← smoothCKLaplacian_iterate_ckRealize,
    ckRealize_ckPosition_pow]
  exact smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial m ha hb h₀ h₁

/-- **Sommen's theorem on polynomials, from the smooth one**, for odd `n = 2m + 1` and `Pₖ`
homogeneous monogenic of degree `k`: `Δ_{n+1}^{k+(n−1)/2} [(x₀ + x)ʲ Pₖ]` is monogenic.  The
statement of `ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`, proved by realizing
and applying `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckDirac (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) = 0 := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann j
  apply ckRealize_injective
  rw [map_zero, ← smoothCKDirac_ckRealize, ← smoothCKLaplacian_iterate_ckRealize,
    ckRealize_ckPosition_pow_mul_boundaryLift]
  exact smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial m ha hb h₀ h₁ hP hmono

end CliffordAnalysis
