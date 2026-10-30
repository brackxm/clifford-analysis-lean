/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Examples.NonVanishing

/-!
# The two `Γ`-eigenvalues differ for `n = 2` and coincide for `n = 1`

`Polynomial/Angular.lean` proves `Γ(X^s M) = −k · X^s M` for `s` even and `(k + n − 1) · X^s M`
for `s` odd.  An eigenvalue statement about `X M` says nothing if `X M = 0`, so the witness here
is the smallest honest one: `M = 1`, of degree `0`, and `X · 1`, which is nonzero because
`D(X · 1) = −n ≠ 0` (`polynomialPosition_one_ne_zero`).

* For `n = 2`, `Γ 1 = 0` and `Γ(X · 1) = X · 1 ≠ 0`: the even and odd eigenvalues `0` and `1`
  are both attained, and differ (`polynomialAngular_eigenvalues_differ_two`).
* For `n = 1`, `Γ 1 = 0` and `Γ(X · 1) = 0`: the even and odd eigenvalues coincide at `k = 0`
  (`polynomialAngular_eigenvalues_coincide_one`).  This does not obstruct the converse,
  [DSS92, II.1.12.1, Proposition 4, p. 220] (a joint eigenvector of `E` and `Γ` is a single
  `X^s M` with `s` unique): `1` and `X · 1` have different degrees, and within one degree `d`
  the eigenvalues of the pieces `X^s M_{d−s}` are pairwise distinct for every `n ≥ 1`, since an
  even and an odd one agree only if `−(d − s) = (d − t) + n − 1`, forcing `s = t = d`
  (`angularEigenvalue_injOn`; the converse is `Polynomial/AngularSpectrum.lean`).
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- The constant `1` as a Clifford polynomial. -/
abbrev polynomialOne (n : ℕ) : CliffordPolynomial n :=
  CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)

theorem polynomialOne_mem_degree_zero (n : ℕ) :
    polynomialOne n ∈ homogeneousCliffordSubmodule n 0 :=
  CliffordPolynomial.ofClifford_mem_degree_zero 1

theorem polynomialMonogenic_one (n : ℕ) : PolynomialMonogenic (polynomialOne n) :=
  polynomialDirac_ofClifford 1

/-- `X · 1 ≠ 0` in positive dimension: its Dirac derivative is `−n · 1 ≠ 0`. -/
theorem polynomialPosition_one_ne_zero {n : ℕ} (hn : 0 < n) :
    polynomialPosition (polynomialOne n) ≠ 0 := by
  intro h
  have hD := polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    (polynomialOne_mem_degree_zero n) (polynomialMonogenic_one n)
  have hzero : polynomialDirac (0 : CliffordPolynomial n) = 0 := by
    rw [← polynomialDiracLinearMap_apply, map_zero]
  rw [h, hzero, eq_comm, neg_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hD
  rcases hD with hD | hD
  · norm_cast at hD
    omega
  · exact CliffordPolynomial.ofClifford_ne_zero one_ne_zero hD

/-- `Γ 1 = 0`, in every dimension. -/
theorem polynomialAngular_one (n : ℕ) : polynomialAngular (polynomialOne n) = 0 := by
  rw [polynomialAngular_of_homogeneous_monogenic (polynomialOne_mem_degree_zero n)
    (polynomialMonogenic_one n)]
  simp

/-- `Γ(X · 1) = (n − 1) · X · 1`. -/
theorem polynomialAngular_position_one (n : ℕ) :
    polynomialAngular (polynomialPosition (polynomialOne n)) =
      ((n : ℝ) - 1) • polynomialPosition (polynomialOne n) := by
  have h := polynomialAngular_polynomialPositionPower_odd
    (polynomialOne_mem_degree_zero n) (polynomialMonogenic_one n) 0
  simpa using h

/-- **For `n = 2` the even and odd eigenvalues differ**: `Γ 1 = 0 · 1`, while `X · 1` is a
nonzero eigenvector with eigenvalue `1`. -/
theorem polynomialAngular_eigenvalues_differ_two :
    polynomialAngular (polynomialOne 2) = (0 : ℝ) • polynomialOne 2 ∧
      polynomialAngular (polynomialPosition (polynomialOne 2)) =
        (1 : ℝ) • polynomialPosition (polynomialOne 2) ∧
      polynomialPosition (polynomialOne 2) ≠ 0 := by
  refine ⟨by rw [polynomialAngular_one, zero_smul], ?_, polynomialPosition_one_ne_zero two_pos⟩
  rw [polynomialAngular_position_one]
  norm_num

/-- **For `n = 1` the even and odd eigenvalues coincide at `k = 0`**: `Γ` kills both `1` and
the nonzero `X · 1`. -/
theorem polynomialAngular_eigenvalues_coincide_one :
    polynomialAngular (polynomialOne 1) = 0 ∧
      polynomialAngular (polynomialPosition (polynomialOne 1)) = 0 ∧
      polynomialPosition (polynomialOne 1) ≠ 0 := by
  refine ⟨polynomialAngular_one 1, ?_, polynomialPosition_one_ne_zero one_pos⟩
  rw [polynomialAngular_position_one]
  norm_num

end Examples

end CliffordAnalysis
