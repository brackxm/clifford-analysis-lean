/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.AngularSpectrum
public import CliffordAnalysis.Polynomial.OperatorRelations
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The Laplace–Beltrami operator on polynomials

In polar coordinates `x = rξ` the Laplacian of `ℝⁿ` splits as

`Δ = ∂_r² + ((n − 1)/r) ∂_r + r⁻² Δ_S`

([DSS92, II.0.1.4, eq. (0.15), p. 139], with `m + 1 = n`), where `Δ_S` acts in the angular
variables only: it is the Laplace–Beltrami operator of `S^{n−1}`.  On polynomials `r∂_r` is the
Euler operator `E`, and `r²∂_r² = E(E − 1)`, so multiplying by `r²` gives the polynomial form

`|x|² Δ = E(E + n − 2) + Δ_S`,

which this file takes as the definition: `Δ_S := |x|² Δ − E(E + n − 2)`, on Clifford-valued
polynomials (`polynomialLaplaceBeltrami`) and on real ones (`scalarLaplaceBeltrami`).  The two
agree along `p ↦ 1 ⊗ p` (`ofMvPolynomial_scalarLaplaceBeltrami`).

## Main results

* `polynomialLaplaceBeltrami_eq_angular` — **the factorization through `Γ`**:
  `Δ_S = (n − 2) Γ − Γ²`, i.e. `Δ_S = ((n − 2) − Γ) Γ`, on all Clifford-valued polynomials, for
  the angular operator `Γ = −X D − E` of `Polynomial/Angular.lean`.  This is
  [DSS92, II.0.1.4, eq. (0.16), p. 140], `Δ_ξ = ((m − 1) − Γ_ξ) Γ_ξ` with `m + 1 = n`.  It is
  proved as an operator identity, from `D X + X D = −2E − n`, `[E, X] = X` and `[E, D] = −D`
  alone (`laplaceBeltrami_identity_of_relations`), not by checking eigenvectors.
* `polynomialAngular_polynomialRadiusSq`, `polynomialAngular_polynomialEuler` — `Γ`
  commutes with `|x|²` and with `E`; hence so does `Δ_S`
  (`polynomialLaplaceBeltrami_polynomialRadiusSq`,
  `polynomialLaplaceBeltrami_polynomialEuler`),
  and `Δ_S` preserves each homogeneous degree (`polynomialLaplaceBeltrami_mem_homogeneous`).
* `polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule` — **the spectrum**: for `h`
  homogeneous harmonic of degree `k`, `Δ_S h = −k(k + n − 2) h`, and the same eigenvalue on
  `|x|^{2j} h` (`polynomialLaplaceBeltrami_polynomialRadiusPower_of_harmonic`).  On the monogenic
  Fischer pieces: `Δ_S (X^{2j} M) = −k(k + n − 2) X^{2j} M` and
  `Δ_S (X^{2j+1} M) = −(k + 1)(k + n − 1) X^{2j+1} M` for `M ∈ M_k`
  (`polynomialLaplaceBeltrami_polynomialPositionPower_even`, `…_odd`): the two `Γ`-eigenvalues
  `−k` and `k + n − 2` of the harmonic piece `M_k ⊕ X M_{k−1}` of degree `k` are exchanged by
  `γ ↦ (n − 2) − γ`, and `Δ_S` does not separate them.
* The real-valued operator: `scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule`
  (`Δ_S h = −k(k + n − 2) h` on `H_k`), `scalarLaplaceBeltrami_scalarRadiusSq_mul`
  (`Δ_S` commutes with `|x|²`), `scalarLaplaceBeltrami_mem_homogeneousSubmodule`, and
  `scalarLaplaceBeltrami_scalarFischerAssembly` — **`Δ_S` is diagonal in the scalar Fischer
  decomposition**, with eigenvalue `−(d − 2j)(d − 2j + n − 2)` on `|x|^{2j} H_{d−2j}`.
* `scalarLaplaceBeltrami_scalarOrthogonalAction` — `Δ_S` commutes with the action of `O(n)`;
  the Euler operator commutes with every linear change of variables
  (`scalarEuler_scalarLinearSubst`) and `|x|²` is `O(n)`-invariant
  (`scalarLinearSubst_scalarRadiusSq`).
* `scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic` — **the spherical harmonics are
  eigenfunctions**: the restriction to `S^{n−1}` of `Δ_S h` is `−k(k + n − 2)` times the
  restriction of `h`, for `h ∈ H_k`; stated for a spherical harmonic `F` and any harmonic
  representative in `scalarSphereRestrict_scalarLaplaceBeltrami_of_mem_sphericalHarmonicSubmodule`.
  Multiplying by `|x|²` does not change the restriction of `Δ_S p`
  (`scalarSphereRestrict_scalarLaplaceBeltrami_scalarRadiusSq_mul`).

## Scope

`Δ_S` here is an operator on polynomials in `ℝⁿ`; the sphere enters only through restriction.
No statement carries a hypothesis on `n`; the eigenvalues are stated over `ℝ`, so `k + n − 2`
needs no truncation.

## References

[DSS92, II.0.1.4, eqs. (0.15)–(0.16), pp. 139–140]; for the eigenvalues,
`((m − 1)/2)² − Δ_ξ = (k + (m − 1)/2)²` on `M⁺(k)` and `M⁻(k − 1)` [DSS92, II.1.11.4, p. 213],
and `Δ*_{m+1} S_k = (−k)(k + m − 1) S_k` for the spherical harmonics and the inner spherical
monogenics [BDS82, 11.1.3 and 11.2.1, p. 67]; all verified on the page images with `m + 1 = n`.
Two misprints, neither affecting a stated result: the last line of the computation before
(0.16), p. 139, has `2/r²` for `1/r²` (the line above it and `(1 + ξΓ_ξξ)Γ_ξ = −Δ_ξ` on p. 140
both have `1/r²`), and the prose of [BDS82, 11.1.3] gives the eigenvalue as `(−k)(k + m + 1)`,
against the displayed `(−k)(k + m − 1)`.  See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ## The operator identity, abstractly -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **`Δ_S = ((c − 2) − Γ) Γ` from the operator relations alone.**  If real-linear maps `X`, `D`,
`E` satisfy `D X + X D = −2E − c`, `[E, D] = −D` and `[E, X] = X`, then, with `Γ = −X D − E`,

`X² D² = E(E + c − 2) + (c − 2) Γ − Γ²`.

In the polynomial model `X² D² = |x|² Δ` (both signs from `X² = −|x|²` and `D² = −Δ`) and
`c = n`. -/
theorem laplaceBeltrami_identity_of_relations (X D E : V →ₗ[ℝ] V) (c : ℝ)
    (hA : ∀ g, D (X g) = -((2 : ℝ) • E g) - c • g - X (D g))
    (hDE : ∀ g, D (E g) = E (D g) + D g) (hEX : ∀ g, E (X g) = X (E g) + X g) (f : V) :
    X (X (D (D f))) =
      E (E f + (c - 2) • f) + ((c - 2) • (-X (D f) - E f) -
        (-X (D (-X (D f) - E f)) - E (-X (D f) - E f))) := by
  simp only [map_sub, map_neg, map_add, map_smul, hA, hDE, hEX]
  module

/-- `Γ = −X D − E` commutes with `E`, from `[E, X] = X` and `[E, D] = −D`. -/
theorem angular_euler_comm_of_relations (X D E : V →ₗ[ℝ] V)
    (hDE : ∀ g, D (E g) = E (D g) + D g) (hEX : ∀ g, E (X g) = X (E g) + X g) (f : V) :
    E (-X (D f) - E f) = -X (D (E f)) - E (E f) := by
  simp only [map_sub, map_neg, hDE, hEX, map_add]

/-- `Γ = −X D − E` commutes with `X²`, from the three relations. -/
theorem angular_position_sq_comm_of_relations (X D E : V →ₗ[ℝ] V) (c : ℝ)
    (hA : ∀ g, D (X g) = -((2 : ℝ) • E g) - c • g - X (D g))
    (hEX : ∀ g, E (X g) = X (E g) + X g) (f : V) :
    -X (D (X (X f))) - E (X (X f)) = X (X (-X (D f) - E f)) := by
  simp only [map_sub, map_neg, map_add, map_smul, hA, hEX]
  module

end Abstract

/-! ## The Clifford-valued operator -/

section Clifford

variable {n : ℕ}

/-- The three polynomial operator relations in the shape the abstract identities use. -/
private theorem dirac_position_relation (g : CliffordPolynomial n) :
    polynomialDiracLinearMap (polynomialPositionLinearMap g) =
      -((2 : ℝ) • (polynomialEulerLinearMap.restrictScalars ℝ) g) - (n : ℝ) • g -
        polynomialPositionLinearMap (polynomialDiracLinearMap g) := by
  have h := polynomialDirac_polynomialPosition_anticomm g
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  simp only [polynomialDiracLinearMap_apply, LinearMap.restrictScalars_apply]
  change polynomialDirac (polynomialPosition g) =
    -((2 : ℝ) • polynomialEuler g) - (n : ℝ) • g - polynomialPosition (polynomialDirac g)
  rw [eq_sub_of_add_eq h]
  push_cast
  abel

private theorem dirac_euler_relation (g : CliffordPolynomial n) :
    polynomialDiracLinearMap ((polynomialEulerLinearMap.restrictScalars ℝ) g) =
      (polynomialEulerLinearMap.restrictScalars ℝ) (polynomialDiracLinearMap g) +
        polynomialDiracLinearMap g := by
  simp only [polynomialDiracLinearMap_apply, LinearMap.restrictScalars_apply]
  change polynomialDirac (polynomialEuler g) = polynomialEuler (polynomialDirac g) + _
  rw [polynomialEuler_dirac]
  abel

private theorem euler_position_relation (g : CliffordPolynomial n) :
    (polynomialEulerLinearMap.restrictScalars ℝ) (polynomialPositionLinearMap g) =
      polynomialPositionLinearMap ((polynomialEulerLinearMap.restrictScalars ℝ) g) +
        polynomialPositionLinearMap g :=
  polynomialEuler_polynomialPosition g

/-- `Γ` in terms of the bundled maps. -/
private theorem polynomialAngular_eq_linearMaps (f : CliffordPolynomial n) :
    polynomialAngular f =
      -polynomialPositionLinearMap (polynomialDiracLinearMap f) -
        (polynomialEulerLinearMap.restrictScalars ℝ) f := by
  rw [polynomialDiracLinearMap_apply]
  rfl

/-- **The Laplace–Beltrami operator** on Clifford-valued polynomials,
`Δ_S f = |x|² Δ f − E(E + n − 2) f`: the angular part of the Laplacian
([DSS92, II.0.1.4, eq. (0.15), p. 139], with `r∂_r = E`). -/
def polynomialLaplaceBeltrami (f : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialRadiusSq (polynomialLaplacian f) -
    polynomialEuler (polynomialEuler f + ((n : ℝ) - 2) • f)

/-- **The polar splitting of the Laplacian on polynomials**, `|x|² Δ = E(E + n − 2) + Δ_S`
([DSS92, II.0.1.4, eq. (0.15), p. 139], multiplied by `r²`).  True by the definition of `Δ_S`. -/
theorem polynomialRadiusSq_polynomialLaplacian (f : CliffordPolynomial n) :
    polynomialRadiusSq (polynomialLaplacian f) =
      polynomialEuler (polynomialEuler f + ((n : ℝ) - 2) • f) + polynomialLaplaceBeltrami f := by
  rw [polynomialLaplaceBeltrami]
  abel

@[deprecated (since := "2026-11-18")]
alias polynomialRadiusSquared_polynomialLaplacian := polynomialRadiusSq_polynomialLaplacian

/-- **`Δ_S = ((n − 2) − Γ) Γ`** on all Clifford-valued polynomials
([DSS92, II.0.1.4, eq. (0.16), p. 140], `Δ_ξ = ((m − 1) − Γ_ξ) Γ_ξ` with `m + 1 = n`). -/
theorem polynomialLaplaceBeltrami_eq_angular (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami f =
      ((n : ℝ) - 2) • polynomialAngular f - polynomialAngular (polynomialAngular f) := by
  have h := laplaceBeltrami_identity_of_relations polynomialPositionLinearMap
    polynomialDiracLinearMap (polynomialEulerLinearMap.restrictScalars ℝ) (n : ℝ)
    dirac_position_relation dirac_euler_relation euler_position_relation f
  have hlhs : polynomialPositionLinearMap (polynomialPositionLinearMap
      (polynomialDiracLinearMap (polynomialDiracLinearMap f))) =
      polynomialRadiusSq (polynomialLaplacian f) := by
    rw [polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, polynomialDirac_sq,
      polynomialRadiusSq_apply, map_neg]
    change polynomialPosition (-polynomialPosition (polynomialLaplacian f)) = _
    rw [show polynomialPosition (-polynomialPosition (polynomialLaplacian f)) =
      polynomialPositionLinearMap (-polynomialPosition (polynomialLaplacian f)) from rfl, map_neg]
    rfl
  have hE : ∀ g : CliffordPolynomial n,
      polynomialEuler g = (polynomialEulerLinearMap.restrictScalars ℝ) g := fun _ => rfl
  rw [hlhs] at h
  rw [polynomialLaplaceBeltrami, h, polynomialAngular_eq_linearMaps,
    polynomialAngular_eq_linearMaps, hE, hE]
  abel

/-- `Γ` commutes with the Euler operator. -/
theorem polynomialAngular_polynomialEuler (f : CliffordPolynomial n) :
    polynomialAngular (polynomialEuler f) = polynomialEuler (polynomialAngular f) := by
  have h := angular_euler_comm_of_relations polynomialPositionLinearMap
    polynomialDiracLinearMap (polynomialEulerLinearMap.restrictScalars ℝ)
    dirac_euler_relation euler_position_relation f
  rw [polynomialAngular_eq_linearMaps, polynomialAngular_eq_linearMaps]
  exact h.symm

/-- `Γ` commutes with multiplication by `|x|²`. -/
theorem polynomialAngular_polynomialRadiusSq (f : CliffordPolynomial n) :
    polynomialAngular (polynomialRadiusSq f) =
      polynomialRadiusSq (polynomialAngular f) := by
  have h := angular_position_sq_comm_of_relations polynomialPositionLinearMap
    polynomialDiracLinearMap (polynomialEulerLinearMap.restrictScalars ℝ) (n : ℝ)
    dirac_position_relation euler_position_relation f
  have hΓ : ∀ g : CliffordPolynomial n, polynomialAngular (-g) = -polynomialAngular g := fun g => by
    rw [← polynomialAngularLinearMap_apply, ← polynomialAngularLinearMap_apply, map_neg]
  rw [polynomialRadiusSq_apply, polynomialRadiusSq_apply, hΓ,
    polynomialAngular_eq_linearMaps, polynomialAngular_eq_linearMaps]
  exact congrArg Neg.neg h

@[deprecated (since := "2026-11-18")]
alias polynomialAngular_polynomialRadiusSquared := polynomialAngular_polynomialRadiusSq

private theorem polynomialAngular_smul (c : ℝ) (f : CliffordPolynomial n) :
    polynomialAngular (c • f) = c • polynomialAngular f := by
  rw [← polynomialAngularLinearMap_apply, ← polynomialAngularLinearMap_apply, map_smul]

private theorem polynomialEuler_smul (c : ℝ) (f : CliffordPolynomial n) :
    polynomialEuler (c • f) = c • polynomialEuler f :=
  LinearMap.map_smul_of_tower polynomialEulerLinearMap c f

private theorem polynomialEuler_sub (f g : CliffordPolynomial n) :
    polynomialEuler (f - g) = polynomialEuler f - polynomialEuler g :=
  map_sub polynomialEulerLinearMap f g

private theorem polynomialRadiusSq_smul (c : ℝ) (f : CliffordPolynomial n) :
    polynomialRadiusSq (c • f) = c • polynomialRadiusSq f :=
  map_smul polynomialRadiusSqLinearMap c f

private theorem polynomialRadiusSq_sub (f g : CliffordPolynomial n) :
    polynomialRadiusSq (f - g) = polynomialRadiusSq f - polynomialRadiusSq g :=
  map_sub polynomialRadiusSqLinearMap f g

/-- **`Δ_S` commutes with `|x|²`**: `Δ_S (|x|² f) = |x|² Δ_S f`. -/
theorem polynomialLaplaceBeltrami_polynomialRadiusSq (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami (polynomialRadiusSq f) =
      polynomialRadiusSq (polynomialLaplaceBeltrami f) := by
  rw [polynomialLaplaceBeltrami_eq_angular, polynomialLaplaceBeltrami_eq_angular,
    polynomialAngular_polynomialRadiusSq, polynomialAngular_polynomialRadiusSq,
    polynomialRadiusSq_sub, polynomialRadiusSq_smul]

@[deprecated (since := "2026-11-18")]
alias polynomialLaplaceBeltrami_polynomialRadiusSquared :=
  polynomialLaplaceBeltrami_polynomialRadiusSq

/-- `Δ_S` commutes with `|x|^{2j}`. -/
theorem polynomialLaplaceBeltrami_polynomialRadiusPower (j : ℕ) (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami (polynomialRadiusPower j f) =
      polynomialRadiusPower j (polynomialLaplaceBeltrami f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ,
        polynomialLaplaceBeltrami_polynomialRadiusSq, ih]

/-- **`Δ_S` commutes with the Euler operator.** -/
theorem polynomialLaplaceBeltrami_polynomialEuler (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami (polynomialEuler f) =
      polynomialEuler (polynomialLaplaceBeltrami f) := by
  rw [polynomialLaplaceBeltrami_eq_angular, polynomialLaplaceBeltrami_eq_angular,
    polynomialAngular_polynomialEuler, polynomialAngular_polynomialEuler, polynomialEuler_sub,
    polynomialEuler_smul]

/-- **`Δ_S` preserves each homogeneous degree.** -/
theorem polynomialLaplaceBeltrami_mem_homogeneous {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialLaplaceBeltrami f ∈ homogeneousCliffordSubmodule n k := by
  by_cases h0 : polynomialLaplaceBeltrami f = 0
  · rw [h0]
    exact zero_mem _
  have hE : polynomialEuler (polynomialLaplaceBeltrami f) =
      (k : ℝ) • polynomialLaplaceBeltrami f := by
    rw [← polynomialLaplaceBeltrami_polynomialEuler,
      polynomialEuler_eq_nsmul_of_mem_homogeneous hf, ← Nat.cast_smul_eq_nsmul ℝ,
      polynomialLaplaceBeltrami_eq_angular, polynomialLaplaceBeltrami_eq_angular,
      polynomialAngular_smul, polynomialAngular_smul]
    module
  obtain ⟨l, hl, hmem⟩ := exists_mem_homogeneous_of_polynomialEuler_eq_smul h0 hE
  rwa [show l = k by exact_mod_cast hl] at hmem

/-- **The spectrum on the harmonics**: for `h` homogeneous harmonic of degree `k`,
`Δ_S h = −k(k + n − 2) h` ([DSS92, II.1.11.4, p. 213], [BDS82, 11.1.3, p. 67]). -/
theorem polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n k) :
    polynomialLaplaceBeltrami h = -((k : ℝ) * (k + n - 2)) • h := by
  obtain ⟨hk, hΔ⟩ := (mem_homogeneousHarmonicSubmodule h).mp hh
  have hΔ' : polynomialLaplacian h = 0 := hΔ
  have hE : polynomialEuler h = (k : ℝ) • h := by
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hk, Nat.cast_smul_eq_nsmul]
  rw [polynomialLaplaceBeltrami, hΔ', polynomialRadiusSq,
    map_zero, hE, ← add_smul, polynomialEuler_smul, hE]
  module

/-- The same eigenvalue on `|x|^{2j} h`: `Δ_S (|x|^{2j} h) = −k(k + n − 2) |x|^{2j} h` for `h`
homogeneous harmonic of degree `k`. -/
theorem polynomialLaplaceBeltrami_polynomialRadiusPower_of_harmonic {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n k) (j : ℕ) :
    polynomialLaplaceBeltrami (polynomialRadiusPower j h) =
      -((k : ℝ) * (k + n - 2)) • polynomialRadiusPower j h := by
  rw [polynomialLaplaceBeltrami_polynomialRadiusPower,
    polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule hh,
    ← polynomialRadiusPowerLinearMap_apply, ← polynomialRadiusPowerLinearMap_apply, map_smul]

/-- `Δ_S` on a `Γ`-eigenvector: `Γ f = γ f` gives `Δ_S f = γ((n − 2) − γ) f`. -/
theorem polynomialLaplaceBeltrami_of_polynomialAngular_eq_smul {f : CliffordPolynomial n}
    {γ : ℝ} (hγ : polynomialAngular f = γ • f) :
    polynomialLaplaceBeltrami f = (γ * ((n : ℝ) - 2 - γ)) • f := by
  rw [polynomialLaplaceBeltrami_eq_angular, hγ, polynomialAngular_smul, hγ]
  module

/-- **The even monogenic Fischer pieces**: `Δ_S (X^{2j} M) = −k(k + n − 2) X^{2j} M` for `M`
homogeneous monogenic of degree `k` (`j = 0`: [BDS82, 11.2.1, p. 67]). -/
theorem polynomialLaplaceBeltrami_polynomialPositionPower_even {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (j : ℕ) :
    polynomialLaplaceBeltrami (polynomialPositionPower (2 * j) M) =
      -((k : ℝ) * (k + n - 2)) • polynomialPositionPower (2 * j) M := by
  rw [polynomialLaplaceBeltrami_of_polynomialAngular_eq_smul
    (polynomialAngular_polynomialPositionPower_even hM hmono j)]
  congr 1
  ring

/-- **The odd monogenic Fischer pieces**: `Δ_S (X^{2j+1} M) = −(k + 1)(k + n − 1) X^{2j+1} M`
for `M` homogeneous monogenic of degree `k` — the eigenvalue `−k'(k' + n − 2)` of the harmonic
degree `k' = k + 1` of `X M`. -/
theorem polynomialLaplaceBeltrami_polynomialPositionPower_odd {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (j : ℕ) :
    polynomialLaplaceBeltrami (polynomialPositionPower (2 * j + 1) M) =
      -(((k : ℝ) + 1) * (k + n - 1)) • polynomialPositionPower (2 * j + 1) M := by
  rw [polynomialLaplaceBeltrami_of_polynomialAngular_eq_smul
    (polynomialAngular_polynomialPositionPower_odd hM hmono j)]
  congr 1
  ring

end Clifford

/-! ## The real-valued operator -/

section Scalar

variable {n : ℕ}

/-- The Euler operator `E = ∑ i, xᵢ ∂ᵢ` on real polynomials. -/
def scalarEuler (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n,
    (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap

/-- The real Euler operator unfolds to the coordinate sum; the definition read back. -/
theorem scalarEuler_apply (p : MvPolynomial (Fin n) ℝ) :
    scalarEuler n p = ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i p := by
  simp [scalarEuler, LinearMap.sum_apply]

/-- Euler's identity for a homogeneous real polynomial (mathlib's
`MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`). -/
theorem scalarEuler_of_isHomogeneous {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) : scalarEuler n p = (k : ℝ) • p := by
  rw [scalarEuler_apply, hp.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

/-- The embedding `p ↦ 1 ⊗ p` intertwines the real and the Clifford Euler operators. -/
theorem ofMvPolynomial_scalarEuler (p : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial.ofMvPolynomial (scalarEuler n p) =
      polynomialEuler (CliffordPolynomial.ofMvPolynomial p) := by
  rw [polynomialEuler_eq_sum, scalarEuler_apply, ofMvPolynomial_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_ofMvPolynomial, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.ofMvPolynomial, polynomialCoordinateMultiplication_tmul]

/-- **The Laplace–Beltrami operator** on real polynomials,
`Δ_S p = |x|² Δ p − E(E + n − 2) p` ([DSS92, II.0.1.4, eq. (0.15), p. 139]). -/
def scalarLaplaceBeltrami (n : ℕ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  scalarRadiusSq n * scalarLaplacian p - scalarEuler n (scalarEuler n p + ((n : ℝ) - 2) • p)

/-- **The polar splitting of the Laplacian on real polynomials**,
`|x|² Δ = E(E + n − 2) + Δ_S`.  True by the definition of `Δ_S`. -/
theorem scalarRadiusSq_mul_scalarLaplacian (p : MvPolynomial (Fin n) ℝ) :
    scalarRadiusSq n * scalarLaplacian p =
      scalarEuler n (scalarEuler n p + ((n : ℝ) - 2) • p) + scalarLaplaceBeltrami n p := by
  rw [scalarLaplaceBeltrami]
  abel

@[deprecated (since := "2026-11-18")]
alias scalarRadiusSquared_mul_scalarLaplacian := scalarRadiusSq_mul_scalarLaplacian

/-- The embedding `p ↦ 1 ⊗ p` intertwines the real and the Clifford Laplace–Beltrami
operators. -/
theorem ofMvPolynomial_scalarLaplaceBeltrami (p : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial.ofMvPolynomial (scalarLaplaceBeltrami n p) =
      polynomialLaplaceBeltrami (CliffordPolynomial.ofMvPolynomial p) := by
  have h1 : CliffordPolynomial.ofMvPolynomial (scalarEuler n p + ((n : ℝ) - 2) • p) =
      polynomialEuler (CliffordPolynomial.ofMvPolynomial p) +
        ((n : ℝ) - 2) • CliffordPolynomial.ofMvPolynomial p := by
    show ofMvPolynomialLinearMap n (_ + _) = _
    rw [map_add, map_smul, ofMvPolynomialLinearMap_apply, ofMvPolynomialLinearMap_apply,
      ofMvPolynomial_scalarEuler]
  show ofMvPolynomialLinearMap n (_ - _) = _
  rw [map_sub, ofMvPolynomialLinearMap_apply, ofMvPolynomialLinearMap_apply,
    ofMvPolynomial_scalarEuler, h1, ← polynomialRadiusSq_ofMvPolynomial,
    ← polynomialLaplacian_ofMvPolynomial, polynomialLaplaceBeltrami]

/-- **The spectrum on the spherical harmonics**: for `h` homogeneous harmonic of degree `k`,
`Δ_S h = −k(k + n − 2) h`. -/
theorem scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) :
    scalarLaplaceBeltrami n h = -((k : ℝ) * (k + n - 2)) • h := by
  obtain ⟨hk, hΔ⟩ := (mem_scalarHarmonicSubmodule h).mp hh
  have hΔ' : scalarLaplacian h = 0 := hΔ
  rw [scalarLaplaceBeltrami, hΔ', mul_zero, scalarEuler_of_isHomogeneous hk,
    ← add_smul, map_smul, scalarEuler_of_isHomogeneous hk]
  module

/-- **`Δ_S` commutes with `|x|²`** on real polynomials. -/
theorem scalarLaplaceBeltrami_scalarRadiusSq_mul (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplaceBeltrami n (scalarRadiusSq n * p) =
      scalarRadiusSq n * scalarLaplaceBeltrami n p := by
  apply ofMvPolynomial_injective n
  rw [ofMvPolynomial_scalarLaplaceBeltrami, ← polynomialRadiusSq_ofMvPolynomial,
    ← polynomialRadiusSq_ofMvPolynomial, polynomialLaplaceBeltrami_polynomialRadiusSq,
    ofMvPolynomial_scalarLaplaceBeltrami]

@[deprecated (since := "2026-11-18")]
alias scalarLaplaceBeltrami_scalarRadiusSquared_mul := scalarLaplaceBeltrami_scalarRadiusSq_mul

/-- `Δ_S` commutes with `|x|^{2j}` on real polynomials. -/
theorem scalarLaplaceBeltrami_scalarRadiusSq_pow_mul (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplaceBeltrami n (scalarRadiusSq n ^ j * p) =
      scalarRadiusSq n ^ j * scalarLaplaceBeltrami n p := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_assoc, scalarLaplaceBeltrami_scalarRadiusSq_mul, ih, mul_assoc]

@[deprecated (since := "2026-11-18")]
alias scalarLaplaceBeltrami_scalarRadiusSquared_pow_mul :=
  scalarLaplaceBeltrami_scalarRadiusSq_pow_mul

/-- **`Δ_S` preserves each homogeneous degree** of real polynomials. -/
theorem scalarLaplaceBeltrami_mem_homogeneousSubmodule {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :
    scalarLaplaceBeltrami n p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
  have h := polynomialScalarPart_mem_homogeneousSubmodule
    (polynomialLaplaceBeltrami_mem_homogeneous
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous
        ((MvPolynomial.mem_homogeneousSubmodule k p).mp hp)))
  rwa [← ofMvPolynomial_scalarLaplaceBeltrami, polynomialScalarPart_ofMvPolynomial] at h

/-- The same eigenvalue on `|x|^{2j} h`: `Δ_S (|x|^{2j} h) = −k(k + n − 2) |x|^{2j} h` for
`h ∈ H_k`. -/
theorem scalarLaplaceBeltrami_scalarRadiusSq_pow_mul_of_harmonic {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) (j : ℕ) :
    scalarLaplaceBeltrami n (scalarRadiusSq n ^ j * h) =
      -((k : ℝ) * (k + n - 2)) • (scalarRadiusSq n ^ j * h) := by
  rw [scalarLaplaceBeltrami_scalarRadiusSq_pow_mul,
    scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule hh, mul_smul_comm]

@[deprecated (since := "2026-11-18")]
alias scalarLaplaceBeltrami_scalarRadiusSquared_pow_mul_of_harmonic :=
  scalarLaplaceBeltrami_scalarRadiusSq_pow_mul_of_harmonic

/-- **`Δ_S` is diagonal in the scalar Fischer decomposition**: on
`∑_j |x|^{2j} H_{d−2j}` it multiplies the `j`-th piece by `−(d − 2j)(d − 2j + n − 2)`. -/
theorem scalarLaplaceBeltrami_scalarFischerAssembly {d : ℕ} (H : ScalarHarmonicTuple n d) :
    scalarLaplaceBeltrami n (scalarFischerAssembly n d H).1 =
      (scalarFischerAssembly n d
        (fun j => -(((d - 2 * (j : ℕ) : ℕ) : ℝ) * ((d - 2 * (j : ℕ) : ℕ) + n - 2)) • H j)).1 := by
  have hlin : ∀ q r : MvPolynomial (Fin n) ℝ,
      scalarLaplaceBeltrami n (q + r) = scalarLaplaceBeltrami n q + scalarLaplaceBeltrami n r := by
    intro q r
    simp only [scalarLaplaceBeltrami, map_add, mul_add, smul_add]
    abel
  have hsum : ∀ (s : Finset (Fin (d / 2 + 1))) (g : Fin (d / 2 + 1) → MvPolynomial (Fin n) ℝ),
      scalarLaplaceBeltrami n (∑ j ∈ s, g j) = ∑ j ∈ s, scalarLaplaceBeltrami n (g j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [scalarLaplaceBeltrami]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
  rw [scalarFischerAssembly_apply, scalarFischerAssembly_apply, hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scalarLaplaceBeltrami_scalarRadiusSq_pow_mul_of_harmonic (H j).2, Submodule.coe_smul,
    mul_smul_comm]

/-! ### Invariance under `O(n)` -/

/-- **The Euler operator commutes with every linear change of variables**,
`E (p ∘ A) = (E p) ∘ A`. -/
theorem scalarEuler_scalarLinearSubst (A : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalarEuler n (scalarLinearSubst A p) = scalarLinearSubst A (scalarEuler n p) := by
  rw [scalarEuler_apply, scalarEuler_apply, map_sum]
  simp only [pderiv_scalarLinearSubst, map_mul, scalarLinearSubst_X, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **`|x|²` is invariant under `O(n)`**: `|x|² ∘ A = |x|²`. -/
theorem scalarLinearSubst_scalarRadiusSq (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    scalarLinearSubst (orthogonalMatrix A) (scalarRadiusSq n) = scalarRadiusSq n := by
  apply MvPolynomial.funext
  intro y
  have h := euclideanNormSq_linearSubstMap A y
  rw [eval_scalarLinearSubst]
  simpa [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, euclideanNormSq] using h

@[deprecated (since := "2026-11-18")]
alias scalarLinearSubst_scalarRadiusSquared := scalarLinearSubst_scalarRadiusSq

/-- **`Δ_S` commutes with an orthogonal change of variables**: `Δ_S (p ∘ A) = (Δ_S p) ∘ A` for
`A ∈ O(n)`. -/
theorem scalarLaplaceBeltrami_scalarLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplaceBeltrami n (scalarLinearSubst (orthogonalMatrix A) p) =
      scalarLinearSubst (orthogonalMatrix A) (scalarLaplaceBeltrami n p) := by
  have hA : Matrix.of (orthogonalMatrix A) ∈ Matrix.orthogonalGroup (Fin n) ℝ := A.2
  simp only [scalarLaplaceBeltrami, map_sub, map_mul, map_add, map_smul,
    scalarLinearSubst_scalarRadiusSq A, scalarLaplacian_scalarLinearSubst hA,
    scalarEuler_scalarLinearSubst]

/-- **`Δ_S` commutes with the action of `O(n)`** on real polynomials,
`Δ_S (A · p) = A · Δ_S p`. -/
theorem scalarLaplaceBeltrami_scalarOrthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplaceBeltrami n (scalarOrthogonalAction A p) =
      scalarOrthogonalAction A (scalarLaplaceBeltrami n p) :=
  scalarLaplaceBeltrami_scalarLinearSubst A⁻¹ p

/-! ### On the sphere -/

/-- Multiplying by `|x|²` does not change the restriction to `S^{n−1}`. -/
theorem scalarSphereRestrict_scalarRadiusSq_mul (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarRadiusSq n * p) = scalarSphereRestrict n p := by
  funext u
  simp [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, sum_sq_of_mem_unitSphere u.2]

@[deprecated (since := "2026-11-18")]
alias scalarSphereRestrict_scalarRadiusSquared_mul := scalarSphereRestrict_scalarRadiusSq_mul

/-- The restriction of `Δ_S p` to the sphere does not change when `p` is multiplied by `|x|²`. -/
theorem scalarSphereRestrict_scalarLaplaceBeltrami_scalarRadiusSq_mul
    (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarLaplaceBeltrami n (scalarRadiusSq n * p)) =
      scalarSphereRestrict n (scalarLaplaceBeltrami n p) := by
  rw [scalarLaplaceBeltrami_scalarRadiusSq_mul, scalarSphereRestrict_scalarRadiusSq_mul]

@[deprecated (since := "2026-11-18")]
alias scalarSphereRestrict_scalarLaplaceBeltrami_scalarRadiusSquared_mul :=
  scalarSphereRestrict_scalarLaplaceBeltrami_scalarRadiusSq_mul

/-- **The spherical harmonics are eigenfunctions of the Laplace–Beltrami operator**: for
`h ∈ H_k`, the restriction of `Δ_S h` to `S^{n−1}` is `−k(k + n − 2) · h|_S`
([BDS82, 11.1.3, p. 67]). -/
theorem scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) :
    scalarSphereRestrict n (scalarLaplaceBeltrami n h) =
      -((k : ℝ) * (k + n - 2)) • scalarSphereRestrict n h := by
  rw [scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule hh, map_smul]

/-- The same for a spherical harmonic `F` of degree `k` and any harmonic representative `h` of
it: `(Δ_S h)|_S = −k(k + n − 2) F`.  For `0 < n` the representative is unique
(`sphericalHarmonicEquiv`). -/
theorem scalarSphereRestrict_scalarLaplaceBeltrami_of_mem_sphericalHarmonicSubmodule {k : ℕ}
    {F : unitSphere n → ℝ} {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k)
    (hF : scalarSphereRestrict n h = F) :
    scalarSphereRestrict n (scalarLaplaceBeltrami n h) = -((k : ℝ) * (k + n - 2)) • F := by
  rw [scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic hh, hF]

end Scalar

end CliffordAnalysis
