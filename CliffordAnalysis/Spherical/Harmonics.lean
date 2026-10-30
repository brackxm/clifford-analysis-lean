/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.HarmonicDimension
public import CliffordAnalysis.Spherical.Restriction

/-!
# Spherical harmonics

This file is the scalar companion of `CliffordAnalysis.Spherical.Restriction`: it restricts
real polynomials to the unit sphere `S^{n-1}` and identifies the degree-`k` homogeneous
harmonic polynomials with the classical **spherical harmonics** of degree `k`.

## Main results

* `scalarSphereRestrict` — restriction of a real polynomial to `S^{n-1}`, and
  `scalarSphereRestrict_injOn_homogeneous`, its injectivity on each homogeneous piece.
* `scalarSphereRestrict_scalarRadiusSquared` — `|x|²` and `1` have the same restriction, so
  restriction is not injective on all polynomials (`not_injective_scalarSphereRestrict`) and
  the degreewise formulation is forced.
* `sphericalHarmonicSubmodule`, `sphericalHarmonicEquiv` — the degree-`k` spherical harmonics
  and their linear isomorphism with the homogeneous harmonic polynomials.
* `finrank_sphericalHarmonic_closedForm` — the classical count

  `dim H_k(S^{n-1}) = C(n+k-1, k) - C(n+k-3, k-2)`,

  phrased at `k = d+2` so that no truncated subtraction occurs; the degenerate degrees `0` and
  `1` are separate (`finrank_sphericalHarmonic_degree_zero`,
  `finrank_sphericalHarmonic_degree_one`), and the classical special values `2k+1` on `S²` and
  `2` on `S¹` are checked against the formula.

## What is and is not proved here

Proved: restriction to `S^{n-1}` is injective on the homogeneous harmonic polynomials, so the
spherical harmonics — *defined* here as the image of `scalarHarmonicSubmodule n k` under
restriction — form a real vector space of the classical dimension.

Not proved here: nothing analytic on the sphere.  Measure: `Spherical/Polar.lean`; completeness:
`Spherical/Completeness.lean`; orthogonality of distinct degrees and `L² = ⨁̂ H_k`:
`Spherical/Orthogonality.lean`; nothing here uses them.  The eigenvalue statement is not here
either: the Laplace–Beltrami operator `Δ_S = |x|² Δ − E(E + n − 2)` on polynomials, and
`(Δ_S h)|_S = −k(k + n − 2) h|_S` for `h` of degree `k`, are `Spherical/LaplaceBeltrami.lean`;
there is no Laplace–Beltrami operator on `L²(σ)`, and no Riemannian structure on the sphere.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ## Restriction of scalar polynomials -/

/-- Restrict a real polynomial to the unit sphere. -/
def scalarSphereRestrict (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (unitSphere n → ℝ) where
  toFun p := fun u => MvPolynomial.eval (euclideanSpaceEquiv n u.1) p
  map_add' p q := by
    funext u
    simp
  map_smul' c p := by
    funext u
    simp [MvPolynomial.smul_eval]

/-- Value of the scalar spherical restriction; true by `rfl`. -/
@[simp]
theorem scalarSphereRestrict_apply
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : unitSphere n) :
    scalarSphereRestrict n p u = MvPolynomial.eval (euclideanSpaceEquiv n u.1) p :=
  rfl

/-- Restriction to the unit sphere is injective on the degree-`d` homogeneous polynomials.
This is `mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` applied to a difference. -/
theorem scalarSphereRestrict_injOn_homogeneous {n d : ℕ} (hn : 0 < n) :
    Set.InjOn (scalarSphereRestrict n)
      ↑(MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) := by
  intro p hp q hq hpq
  have hph : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
  have hqh : q.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d q).mp hq
  have hsub : p - q = 0 := by
    refine mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere hn (hph.sub hqh) ?_
    intro u hu
    have h := congrFun hpq ⟨u, hu⟩
    simp only [scalarSphereRestrict_apply] at h
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp hsub

/-! ## Homogeneity is essential here too -/

/-- On the unit sphere, `|x|² = ∑ᵢ xᵢ²` restricts to the constant `1`. -/
theorem scalarSphereRestrict_scalarRadiusSquared {n : ℕ} :
    scalarSphereRestrict n (scalarRadiusSquared n) = scalarSphereRestrict n 1 := by
  funext u
  simp [scalarRadiusSquared, sum_sq_of_mem_unitSphere u.2]

/-- Restriction to the sphere is **not** injective on all real polynomials: `|x|²` and `1`
agree on `S^{n-1}` and differ at the origin. -/
theorem not_injective_scalarSphereRestrict {n : ℕ} :
    ¬ Function.Injective (scalarSphereRestrict n) := by
  intro hinj
  have h := hinj (scalarSphereRestrict_scalarRadiusSquared (n := n))
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℝ))) h
  simp [scalarRadiusSquared] at h0

/-! ## Spherical harmonics -/

/-- The degree-`k` **spherical harmonics** of `S^{n-1}`: the restrictions to the unit sphere of
the degree-`k` homogeneous harmonic polynomials.  This is the classical definition;
`sphericalHarmonicEquiv` says that the restriction loses no information. -/
def sphericalHarmonicSubmodule (n k : ℕ) :
    Submodule ℝ (unitSphere n → ℝ) :=
  (scalarHarmonicSubmodule n k).map (scalarSphereRestrict n)

/-- Membership unfolding, true by `rfl`: `sphericalHarmonicSubmodule` is *defined* as the image of
the homogeneous harmonic polynomials under restriction. -/
theorem mem_sphericalHarmonicSubmodule
    {n k : ℕ} (F : unitSphere n → ℝ) :
    F ∈ sphericalHarmonicSubmodule n k ↔
      ∃ p ∈ scalarHarmonicSubmodule n k, scalarSphereRestrict n p = F :=
  Iff.rfl

/-- Restriction is injective on the degree-`k` homogeneous harmonic polynomials. -/
theorem scalarSphereRestrict_domRestrict_injective {n k : ℕ} (hn : 0 < n) :
    Function.Injective
      ((scalarSphereRestrict n).domRestrict (scalarHarmonicSubmodule n k)) := by
  intro p q hpq
  have hp : p.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    (MvPolynomial.mem_homogeneousSubmodule k p.1).mpr
      ((mem_scalarHarmonicSubmodule p.1).mp p.2).1
  have hq : q.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    (MvPolynomial.mem_homogeneousSubmodule k q.1).mpr
      ((mem_scalarHarmonicSubmodule q.1).mp q.2).1
  exact Subtype.ext (scalarSphereRestrict_injOn_homogeneous hn hp hq hpq)

/-- Degree-`k` homogeneous harmonic polynomials and degree-`k` spherical harmonics are the same
real vector space, via restriction. -/
def sphericalHarmonicEquiv {n k : ℕ} (hn : 0 < n) :
    ↥(scalarHarmonicSubmodule n k) ≃ₗ[ℝ] ↥(sphericalHarmonicSubmodule n k) :=
  (LinearEquiv.ofInjective _ (scalarSphereRestrict_domRestrict_injective (k := k) hn)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))

/-- The spherical harmonics of each degree are finite-dimensional. -/
instance sphericalHarmonicModuleFinite (n k : ℕ) :
    Module.Finite ℝ ↥(sphericalHarmonicSubmodule n k) :=
  Module.Finite.map (scalarHarmonicSubmodule n k) (scalarSphereRestrict n)

/-- **The classical spherical-harmonic dimension formula.**  For `0 < n`, the degree-`(d+2)`
spherical harmonics of `S^{n-1}` form a real vector space of dimension
`C(n+d+1, d+2) - C(n+d-1, d)`.

This is `finrank_scalarHarmonic_closedForm` transported along restriction; the content added
here is that the transport is legitimate, i.e. that restriction is injective. -/
theorem finrank_sphericalHarmonic_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule n (d + 2)) =
      (n + d + 1).choose (d + 2) - (n + d - 1).choose d := by
  rw [← (sphericalHarmonicEquiv (k := d + 2) hn).finrank_eq,
    finrank_scalarHarmonic_closedForm hn]

/-- The classical indexing, for `2 ≤ k`. -/
theorem finrank_sphericalHarmonic_closedForm_of_two_le
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule n k) =
      (n + k - 1).choose k - (n + k - 3).choose (k - 2) := by
  rw [← (sphericalHarmonicEquiv (k := k) hn).finrank_eq,
    finrank_scalarHarmonic_closedForm_of_two_le hn hk]

/-! ### Degenerate degrees and classical special values -/

/-- Degree `0`: the constant functions on the sphere. -/
theorem finrank_sphericalHarmonic_degree_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule n 0) = 1 := by
  rw [← (sphericalHarmonicEquiv (k := 0) hn).finrank_eq, finrank_scalarHarmonic_degree_zero hn]

/-- Degree `1`: the restrictions of the linear forms, of which there are `n`. -/
theorem finrank_sphericalHarmonic_degree_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule n 1) = n := by
  rw [← (sphericalHarmonicEquiv (k := 1) hn).finrank_eq, finrank_scalarHarmonic_degree_one hn]

/-- On the circle `S¹` every degree `k ≥ 2` carries exactly two spherical harmonics, the real
and imaginary parts of `(x₁ + i x₂)^k`. -/
theorem finrank_sphericalHarmonic_circle (d : ℕ) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule 2 (d + 2)) = 2 := by
  rw [← (sphericalHarmonicEquiv (k := d + 2) (by norm_num)).finrank_eq,
    finrank_scalarHarmonic_two_dim d]

/-- On the two-sphere `S²`, degree two gives the classical five spherical harmonics. -/
theorem finrank_sphericalHarmonic_sphere_two :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule 3 2) = 5 := by
  rw [← (sphericalHarmonicEquiv (k := 2) (by norm_num)).finrank_eq,
    finrank_scalarHarmonic_three_two]

/-- On the two-sphere `S²`, degree three gives seven, i.e. `2k+1` at `k = 3`. -/
theorem finrank_sphericalHarmonic_sphere_three :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule 3 3) = 7 := by
  rw [← (sphericalHarmonicEquiv (k := 3) (by norm_num)).finrank_eq,
    finrank_scalarHarmonic_three_three]

end CliffordAnalysis
