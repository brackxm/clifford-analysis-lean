/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension
public import CliffordAnalysis.Smooth.Laplacian

/-!
# Restriction to the unit sphere, and spherical monogenics

This file makes the word *spherical* legitimate in this library.

`CliffordAnalysis.Polynomial.MonogenicDimension` computes the dimension of
`homogeneousMonogenicSubmodule n d`, the degree-`d` homogeneous `Cl_{0,n}`-valued polynomials
on `ℝ^n` annihilated by the Euclidean Dirac operator `D = ∑ᵢ eᵢ ∂ᵢ`.  Classically that space
is presented as the *spherical monogenics* of degree `d`: the restrictions to the unit sphere
`S^{n-1}` of those polynomials.  The two presentations agree because restriction to the sphere
is injective on each homogeneous piece, which is what this file proves.

## Main results

* `mvPolynomial_eval_smul_of_isHomogeneous` — a homogeneous scalar polynomial of degree `d`
  satisfies `p (c • x) = c ^ d * p x`.
* `cliffordPolynomialRealize_smul_of_mem_homogeneous` — the same scaling law for the realized
  Clifford-valued polynomial.
* `mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` — the scalar core: for `0 < n`, a
  homogeneous real polynomial vanishing on `S^{n-1}` is the zero polynomial.
* `eq_zero_of_sphereRestrict_eq_zero` — for `0 < n`, a *homogeneous* Clifford polynomial whose
  realization vanishes on `S^{n-1}` is zero.  Homogeneity is essential, not technical:
  `not_injective_sphereRestrict` exhibits `|x|²` and `1` restricting to the same function.
* `sphereRestrict_injOn_homogeneous` — hence restriction is injective on each homogeneous piece.
* `sphericalMonogenicSubmodule`, `sphericalMonogenicEquiv`,
  `finrank_sphericalMonogenic_closedForm` — the degree-`d` spherical monogenics, their linear
  isomorphism with the polynomial space, and the resulting dimension
  `2 ^ n * (n + d - 2).choose d`.

## The two models of `ℝ^n`, and why both appear

The smooth layer's coordinate model `EuclideanPoint n = Fin n → ℝ` carries the *supremum* norm,
so its metric balls and spheres are cubes, not round spheres.  The sphere must therefore be
taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)`, and the two are identified by
`euclideanSpaceEquiv` — exactly the identification `CliffordAnalysis.Smooth.Laplacian` already
uses to state `D² = -Δ` against `InnerProductSpace.laplacian`.  `sphereRestrict` is realization
followed by that identification, so `unitSphere n` really is the round sphere `S^{n-1}`.

## What is and is not proved here

Proved: restriction to `S^{n-1}` is injective on homogeneous pieces, so the degree-`d` spherical
monogenics — *defined* here as the image of `homogeneousMonogenicSubmodule n d` under
restriction — form a real vector space of dimension `2 ^ n * (n + d - 2).choose d`.

Not proved, and not claimed: nothing about the sphere as a measure space or a manifold here.
The surface measure of `unitSphere n` and polar integration are `Spherical/Polar.lean`, the
`L²(σ)` pairings `Spherical/SphereIntegral.lean`, orthogonality of degrees `Spherical/Orthogonality.lean`.  The spherical harmonics are `Spherical/Harmonics.lean`, defined the same way; the
`Spin` action acts on polynomials and smooth functions (`Polynomial/SpinAction.lean`,
`Smooth/LinearSubstitution.lean`), and on the sphere in `Spherical/Spin/Rotation.lean`.  "Spherical monogenic" here means precisely
"restriction of a homogeneous monogenic polynomial", which is the classical definition, and the
dimension count is transported from the polynomial side rather than computed on the sphere.

The hypothesis `0 < n` is genuine: `S^{-1} = ∅`, and over an empty sphere every polynomial
restricts to the same (unique) function.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ## Homogeneous polynomials under scaling of the point -/

/-- A homogeneous polynomial of degree `d` scales by `c ^ d` under scaling of the evaluation
point.  Proved from the support expansion of `MvPolynomial.eval`: each monomial in the support
of a degree-`d` homogeneous polynomial has exponents summing to `d`. -/
theorem mvPolynomial_eval_smul_of_isHomogeneous
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (c : ℝ) (x : EuclideanPoint n) :
    MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : d = ∑ i ∈ s.support, s i := hp.degree_eq_sum_deg_support hs
  have hprod :
      ∏ i ∈ s.support, (c • x) i ^ s i
        = c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, x i ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hprod, ← hdeg]
  ring

/-- The realization of a degree-`d` homogeneous Clifford polynomial is positively homogeneous of
degree `d`: `f (c • x) = c ^ d • f x`.  The Clifford coefficient is inert, so this is the scalar
statement tensored up. -/
theorem cliffordPolynomialRealize_smul_of_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n d)
    (c : ℝ) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n f (c • x) = c ^ d • cliffordPolynomialRealize n f x := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n d t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, cliffordPolynomialRealize_tmul,
        cliffordPolynomialRealize_tmul, mvPolynomial_eval_smul_of_isHomogeneous p.2 c x,
        mul_smul]
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]

/-! ## The unit sphere -/

/-- The unit sphere `S^{n-1} ⊆ ℝ^n`, taken in mathlib's Euclidean inner-product model.  The
coordinate model `EuclideanPoint n` carries the supremum norm, so its unit sphere is a cube and
is *not* the intended object; see the module docstring. -/
abbrev unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Membership in the unit sphere is the norm condition; true by `rfl` up to mathlib's
`mem_sphere_zero_iff_norm`, which is what `Metric.sphere` unfolds to. -/
theorem mem_unitSphere_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ unitSphere n ↔ ‖u‖ = 1 :=
  mem_sphere_zero_iff_norm

/-- The defining equation of the sphere, read in coordinates: a point of `S^{n-1}` has
coordinate squares summing to one. -/
theorem sum_sq_of_mem_unitSphere
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ unitSphere n) :
    ∑ i : Fin n, u i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [mem_unitSphere_iff.mp hu] at h
  simpa using h.symm

/-- The unit sphere of `ℝ^n` is nonempty exactly because there is a coordinate direction to
point in; this is where `0 < n` enters every statement below. -/
theorem unitSphere_nonempty {n : ℕ} (hn : 0 < n) : (unitSphere n).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
  rw [mem_unitSphere_iff]
  simp

/-- Polar decomposition of a Euclidean point: every point is a nonnegative multiple of a point
of the unit sphere.  The origin is covered by the zero multiple, which is why the sphere has to
be nonempty. -/
theorem exists_smul_mem_unitSphere
    {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ, ∃ u ∈ unitSphere n, y = r • u := by
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨u, hu⟩ := unitSphere_nonempty hn
    exact ⟨0, u, hu, by simp⟩
  · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    refine ⟨‖y‖, ‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
    · rw [smul_smul, mul_inv_cancel₀ hy', one_smul]

/-- **A homogeneous polynomial vanishing on the unit sphere vanishes identically.**  This is
the scalar core of everything below: the sphere meets every ray through the origin, and
homogeneity propagates the value along the ray.  Stated for `0 < n` because `S^{-1} = ∅`. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (h : ∀ u ∈ unitSphere n, MvPolynomial.eval (euclideanSpaceEquiv n u) p = 0) :
    p = 0 := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨r, u, hu, hru⟩ := exists_smul_mem_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  have hx : x = r • euclideanSpaceEquiv n u := by
    have hcongr := congrArg (fun z => euclideanSpaceEquiv n z) hru
    simpa using hcongr
  rw [hx, mvPolynomial_eval_smul_of_isHomogeneous hp, h u hu]
  simp

/-! ## Restriction of polynomials to the sphere -/

/-- Restrict a Clifford-valued polynomial to the unit sphere: realize it as a function on
`ℝ^n` and read that function on `S^{n-1}`. -/
def sphereRestrict (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] (unitSphere n → EuclideanCliffordAlgebra n) where
  toFun f := fun u => cliffordPolynomialRealize n f (euclideanSpaceEquiv n u.1)
  map_add' f g := by
    funext u
    simp
  map_smul' c f := by
    funext u
    simp

/-- Value of the spherical restriction; true by `rfl`, since `sphereRestrict` is *defined* by
this formula. -/
@[simp]
theorem sphereRestrict_apply
    {n : ℕ} (f : CliffordPolynomial n) (u : unitSphere n) :
    sphereRestrict n f u = cliffordPolynomialRealize n f (euclideanSpaceEquiv n u.1) :=
  rfl

/-- **Restriction to the sphere loses nothing on a homogeneous piece.**  A degree-`d`
homogeneous Clifford polynomial vanishing on `S^{n-1}` vanishes identically: every point of
`ℝ^n` is `r • u` with `u` on the sphere, and homogeneity turns the value there into
`r ^ d • 0`. -/
theorem eq_zero_of_sphereRestrict_eq_zero
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (h : sphereRestrict n f = 0) :
    f = 0 := by
  apply cliffordPolynomialRealize_injective n
  rw [map_zero]
  funext x
  obtain ⟨r, u, hu, hru⟩ := exists_smul_mem_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  have hx : x = r • euclideanSpaceEquiv n u := by
    have hcongr := congrArg (fun z => euclideanSpaceEquiv n z) hru
    simpa using hcongr
  have hzero : cliffordPolynomialRealize n f (euclideanSpaceEquiv n u) = 0 := by
    simpa using congrFun h ⟨u, hu⟩
  rw [hx, cliffordPolynomialRealize_smul_of_mem_homogeneous hf, hzero]
  simp

/-- Restriction to the unit sphere is injective on the degree-`d` homogeneous piece. -/
theorem sphereRestrict_injOn_homogeneous {n d : ℕ} (hn : 0 < n) :
    Set.InjOn (sphereRestrict n) ↑(homogeneousCliffordSubmodule n d) := by
  intro f hf g hg hfg
  have hsub : f - g = 0 :=
    eq_zero_of_sphereRestrict_eq_zero hn (Submodule.sub_mem _ hf hg)
      (by rw [map_sub, hfg, sub_self])
  exact sub_eq_zero.mp hsub

/-- Restriction to the unit sphere is injective on degree-`d` homogeneous monogenics. -/
theorem sphereRestrict_domRestrict_injective {n d : ℕ} (hn : 0 < n) :
    Function.Injective
      ((sphereRestrict n).domRestrict (homogeneousMonogenicSubmodule n d)) := by
  intro f g hfg
  have hf : f.1 ∈ homogeneousCliffordSubmodule n d :=
    ((mem_homogeneousMonogenicSubmodule f.1).mp f.2).1
  have hg : g.1 ∈ homogeneousCliffordSubmodule n d :=
    ((mem_homogeneousMonogenicSubmodule g.1).mp g.2).1
  exact Subtype.ext (sphereRestrict_injOn_homogeneous hn hf hg hfg)

/-! ## Homogeneity is essential -/

/-- Reading a Euclidean point through the identification of the two models does not change its
coordinates; `euclideanSpaceEquiv` is the identity on underlying functions. -/
@[simp]
theorem euclideanSpaceEquiv_apply_coord
    {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanSpaceEquiv n u i = u i :=
  rfl

/-- On the unit sphere, `|x|² = ∑ᵢ xᵢ²` restricts to the constant `1`.  This is the defining
equation of the sphere, read through polynomial realization. -/
theorem sphereRestrict_sumSqX
    {n : ℕ} :
    sphereRestrict n
        (CliffordPolynomial.ofMvPolynomial (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2)) =
      sphereRestrict n (CliffordPolynomial.ofMvPolynomial 1) := by
  funext u
  simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
    sum_sq_of_mem_unitSphere u.2]

/-- Restriction to the sphere is **not** injective on all Clifford polynomials: `|x|²` and `1`
have the same restriction, while they differ at the origin.  So the homogeneity hypothesis of
`eq_zero_of_sphereRestrict_eq_zero` is necessary rather than technical, and the spherical
monogenics have to be assembled degree by degree. -/
theorem not_injective_sphereRestrict {n : ℕ} :
    ¬ Function.Injective (sphereRestrict n) := by
  intro hinj
  have h := hinj (sphereRestrict_sumSqX (n := n))
  have h0 := congrFun (congrArg (cliffordPolynomialRealize n) h) (0 : EuclideanPoint n)
  simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul] at h0

/-! ## Spherical monogenics -/

/-- The degree-`d` **spherical monogenics** of `ℝ^n`: the restrictions to `S^{n-1}` of the
degree-`d` homogeneous monogenic `Cl_{0,n}`-valued polynomials.  This is the classical
definition; `sphericalMonogenicEquiv` says the restriction loses no information. -/
def sphericalMonogenicSubmodule (n d : ℕ) :
    Submodule ℝ (unitSphere n → EuclideanCliffordAlgebra n) :=
  (homogeneousMonogenicSubmodule n d).map (sphereRestrict n)

/-- Membership unfolding, true by `rfl`: `sphericalMonogenicSubmodule` is *defined* as the image of
the homogeneous monogenic polynomials under restriction. -/
theorem mem_sphericalMonogenicSubmodule
    {n d : ℕ} (F : unitSphere n → EuclideanCliffordAlgebra n) :
    F ∈ sphericalMonogenicSubmodule n d ↔
      ∃ f ∈ homogeneousMonogenicSubmodule n d, sphereRestrict n f = F :=
  Iff.rfl

/-- Degree-`d` homogeneous monogenic polynomials and degree-`d` spherical monogenics are the
same real vector space, via restriction. -/
def sphericalMonogenicEquiv {n d : ℕ} (hn : 0 < n) :
    HomogeneousMonogenicPolynomial n d ≃ₗ[ℝ] ↥(sphericalMonogenicSubmodule n d) :=
  (LinearEquiv.ofInjective _ (sphereRestrict_domRestrict_injective (d := d) hn)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))

/-- **The classical spherical-monogenic dimension formula.**  For `0 < n` the degree-`d`
spherical monogenics of `ℝ^n` with values in `Cl_{0,n}` form a real vector space of dimension
`2 ^ n * (n + d - 2).choose d`.

This is `finrank_homogeneousMonogenic_closedForm` transported along restriction; the content
added here is that the transport is legitimate, i.e. that restriction is injective. -/
theorem finrank_sphericalMonogenic_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(sphericalMonogenicSubmodule n d) = 2 ^ n * (n + d - 2).choose d := by
  rw [← (sphericalMonogenicEquiv (d := d) hn).finrank_eq,
    finrank_homogeneousMonogenic_closedForm hn]

/-- The spherical monogenics of each degree are finite-dimensional. -/
instance sphericalMonogenicModuleFinite (n d : ℕ) :
    Module.Finite ℝ ↥(sphericalMonogenicSubmodule n d) :=
  Module.Finite.map (homogeneousMonogenicSubmodule n d) (sphereRestrict n)

/-! ### Low-degree sanity checks

The same discipline as in `Polynomial/MonogenicDimension.lean`: a plausible-looking dimension
formula can be the wrong one, so the closed form is evaluated against known values. -/

/-- Degree `0`: every constant is monogenic and restricts to a constant function on the sphere,
so the degree-`0` spherical monogenics have dimension `2 ^ n`. -/
theorem finrank_sphericalMonogenic_degree_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ↥(sphericalMonogenicSubmodule n 0) = 2 ^ n := by
  rw [finrank_sphericalMonogenic_closedForm hn]
  simp

/-- Two variables, degree one: the spherical monogenics of `S^1` in `Cl_{0,2}` have dimension
`4`, matching `finrank_homogeneousMonogenic_two_one`. -/
theorem finrank_sphericalMonogenic_two_one :
    Module.finrank ℝ ↥(sphericalMonogenicSubmodule 2 1) = 4 := by
  rw [finrank_sphericalMonogenic_closedForm Nat.zero_lt_two]
  rfl

/-- Three variables, degree two: `2 ^ 3 * (3).choose 2 = 24` spherical monogenics on `S^2`. -/
theorem finrank_sphericalMonogenic_three_two :
    Module.finrank ℝ ↥(sphericalMonogenicSubmodule 3 2) = 24 := by
  rw [finrank_sphericalMonogenic_closedForm (by norm_num)]
  rfl

end CliffordAnalysis
