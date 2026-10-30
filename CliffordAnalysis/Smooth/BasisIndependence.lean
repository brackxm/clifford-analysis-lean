/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `CliffordSmooth` does not depend on the chosen basis or norm

`CliffordSmooth` is *defined* by one fixed coordinate system: a Clifford-valued map is
smooth when its coordinate representation in `euclideanCliffordBasis n` is `C^∞`.  The
design justification for that definition is that the choice is immaterial, because
`Cl_{0,n}` is a finite-dimensional real vector space.  This file turns that justification
into theorems.

Two forms of independence are proved, both unconditionally.

* **Basis-independence.** For every real basis `b` of `EuclideanCliffordAlgebra n` indexed
  by a finite type, `CliffordSmooth f` holds if and only if the coordinate representation
  of `f` in `b` is `C^∞` (`cliffordSmooth_iff_contDiff_basis`).  Consequently the
  coordinate criteria attached to any two finite bases agree
  (`contDiff_basis_iff_contDiff_basis`).

* **Norm-independence.** For every norm on `EuclideanCliffordAlgebra n` compatible with its
  real vector-space structure, `CliffordSmooth f` holds if and only if `f` is `C^∞` as a map
  into that normed space (`cliffordSmooth_iff_contDiff`).  The norm enters as an
  `AddGroupNorm` on the algebra together with the homogeneity bound, so the algebraic
  structure — and hence the meaning of `CliffordSmooth f` — is literally unchanged by
  installing it.

Both are corollaries of a single transport lemma,
`cliffordSmooth_iff_contDiff_comp_linearEquiv`: composing with *any* real-linear
isomorphism onto *any* real normed space neither creates nor destroys smoothness.  The
usable direction is packaged as `CliffordSmooth.contDiff_comp_linearEquiv`.

So no statement of the smooth layer depends on the coordinates it is phrased in, and
nothing is lost by the Clifford algebra carrying no norm of its own.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- The Euclidean Clifford algebra is a finite-dimensional real vector space: it has the
finite basis `euclideanCliffordBasis n`. -/
instance instFiniteDimensionalEuclideanCliffordAlgebra :
    FiniteDimensional ℝ (EuclideanCliffordAlgebra n) :=
  (euclideanCliffordBasis n).finiteDimensional_of_finite

/-! ## Transport along an arbitrary linear isomorphism -/

/-- **The transport lemma.** Smoothness of a Clifford-valued map is unchanged by reading it
through an arbitrary real-linear isomorphism onto an arbitrary real normed space.

This is the single fact behind every independence statement below: the canonical
coordinate equivalence is one such isomorphism, and any two of them differ by a linear
automorphism of a finite-dimensional space, which is automatically a homeomorphism. -/
theorem cliffordSmooth_iff_contDiff_comp_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : EuclideanCliffordAlgebra n ≃ₗ[ℝ] E)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordSmooth f ↔ ContDiff ℝ ∞ fun x => e (f x) := by
  have : FiniteDimensional ℝ E := e.finiteDimensional
  set φ : E ≃L[ℝ] EuclideanCliffordCoordinates n :=
    (e.symm ≪≫ₗ euclideanCliffordCoordinateEquiv n).toContinuousLinearEquiv with hφ
  have hcomp : (fun x => euclideanCliffordCoordinateEquiv n (f x)) = φ ∘ fun x => e (f x) := by
    funext x
    simp [hφ, Function.comp_apply]
  rw [CliffordSmooth, hcomp, φ.comp_contDiff_iff]

/-- A smooth Clifford-valued map is `C^∞` when read through any real-linear isomorphism
onto any real normed space.  This is the form in which the transport lemma is used: a
statement proved about the canonical coordinates transfers verbatim to any other
analytic model of `Cl_{0,n}`. -/
theorem CliffordSmooth.contDiff_comp_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (e : EuclideanCliffordAlgebra n ≃ₗ[ℝ] E) :
    ContDiff ℝ ∞ fun x => e (f x) :=
  (cliffordSmooth_iff_contDiff_comp_linearEquiv e f).mp hf

/-! ## Independence of the basis -/

/-- **Basis-independence.** For any real basis of the Euclidean Clifford algebra indexed by
a finite type, `CliffordSmooth` is equivalent to smoothness of the coordinate
representation in that basis.  The basis `euclideanCliffordBasis n` used to define
`CliffordSmooth` is therefore an arbitrary choice with no mathematical content. -/
theorem cliffordSmooth_iff_contDiff_basis
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordSmooth f ↔ ContDiff ℝ ∞ fun x => b.equivFun (f x) :=
  cliffordSmooth_iff_contDiff_comp_linearEquiv b.equivFun f

/-- Basis-independence, with the coordinates spelled out one at a time through
`Module.Basis.repr`. -/
theorem cliffordSmooth_iff_contDiff_basis_repr
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordSmooth f ↔ ContDiff ℝ ∞ fun x i => b.repr (f x) i :=
  cliffordSmooth_iff_contDiff_basis b f

/-- The coordinate smoothness criteria attached to any two finite bases of the Euclidean
Clifford algebra agree. -/
theorem contDiff_basis_iff_contDiff_basis
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n))
    (c : Module.Basis κ ℝ (EuclideanCliffordAlgebra n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    (ContDiff ℝ ∞ fun x => b.equivFun (f x)) ↔ ContDiff ℝ ∞ fun x => c.equivFun (f x) :=
  (cliffordSmooth_iff_contDiff_basis b f).symm.trans (cliffordSmooth_iff_contDiff_basis c f)

/-- The canonical coordinate representation is the special case of
`cliffordSmooth_iff_contDiff_basis` for `euclideanCliffordBasis n`. -/
theorem cliffordSmooth_iff_contDiff_euclideanCliffordBasis
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordSmooth f ↔ ContDiff ℝ ∞ fun x => (euclideanCliffordBasis n).equivFun (f x) :=
  cliffordSmooth_iff_contDiff_basis _ f

/-! ## Independence of the norm -/

section Norm

variable (p : AddGroupNorm (EuclideanCliffordAlgebra n))
  (hp : ∀ (c : ℝ) (a : EuclideanCliffordAlgebra n), p (c • a) ≤ |c| * p a)

include hp in
/-- **Norm-independence.** Equip the Euclidean Clifford algebra with an arbitrary norm `p`
compatible with its real vector-space structure — its additive group and its `ℝ`-module
structure are untouched, so `CliffordSmooth f` still means exactly what it meant before.
Then `CliffordSmooth f` is equivalent to `f` being `C^∞` as a map into that normed space.

Imposing a norm on `Cl_{0,n}` would therefore have produced the very same notion of smooth
Clifford-valued function, whichever norm had been chosen. -/
theorem cliffordSmooth_iff_contDiff (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    letI : NormedAddCommGroup (EuclideanCliffordAlgebra n) := p.toNormedAddCommGroup
    letI : NormedSpace ℝ (EuclideanCliffordAlgebra n) := { norm_smul_le := hp }
    CliffordSmooth f ↔ ContDiff ℝ ∞ f := by
  let : NormedAddCommGroup (EuclideanCliffordAlgebra n) := p.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanCliffordAlgebra n) := { norm_smul_le := hp }
  exact cliffordSmooth_iff_contDiff_comp_linearEquiv (LinearEquiv.refl _ _) f

end Norm

/-! ### A norm to which the previous theorem applies

`cliffordSmooth_iff_contDiff` quantifies over norms, so it would be vacuously true if the
Euclidean Clifford algebra admitted none.  It admits at least one: the supremum norm of the
canonical coordinates. -/

/-- The supremum norm of the canonical Clifford coordinates, as a norm on the Euclidean
Clifford algebra itself.  Its only purpose is to witness that the hypotheses of
`cliffordSmooth_iff_contDiff` are satisfiable. -/
def coordinateAddGroupNorm (n : ℕ) : AddGroupNorm (EuclideanCliffordAlgebra n) where
  toFun a := ‖euclideanCliffordCoordinateEquiv n a‖
  map_zero' := by simp
  add_le' a b := by
    simpa using
      norm_add_le (euclideanCliffordCoordinateEquiv n a) (euclideanCliffordCoordinateEquiv n b)
  neg' a := by simp
  eq_zero_of_map_eq_zero' a ha := by
    have : euclideanCliffordCoordinateEquiv n a = 0 := by
      simpa using ha
    simpa using congrArg (euclideanCliffordCoordinateEquiv n).symm this

/-- Value of the coordinate norm; true by `rfl`, since it is *defined* as the supremum norm
of the coordinate representation.  The content of the definition is in its bundled
axioms. -/
@[simp]
theorem coordinateAddGroupNorm_apply (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    coordinateAddGroupNorm n a = ‖euclideanCliffordCoordinateEquiv n a‖ :=
  rfl

/-- The coordinate norm is absolutely homogeneous, so it makes the Euclidean Clifford algebra
a real normed space. -/
theorem coordinateAddGroupNorm_smul_le (c : ℝ) (a : EuclideanCliffordAlgebra n) :
    coordinateAddGroupNorm n (c • a) ≤ |c| * coordinateAddGroupNorm n a := by
  simp [norm_smul]

/-- `CliffordSmooth` agrees with `ContDiff` for the coordinate supremum norm.  Together with
`cliffordSmooth_iff_contDiff` this shows that the norm-independence statement is not
vacuous. -/
theorem cliffordSmooth_iff_contDiff_coordinateAddGroupNorm
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    letI : NormedAddCommGroup (EuclideanCliffordAlgebra n) :=
      (coordinateAddGroupNorm n).toNormedAddCommGroup
    letI : NormedSpace ℝ (EuclideanCliffordAlgebra n) :=
      { norm_smul_le := coordinateAddGroupNorm_smul_le }
    CliffordSmooth f ↔ ContDiff ℝ ∞ f :=
  cliffordSmooth_iff_contDiff _ coordinateAddGroupNorm_smul_le f

end CliffordAnalysis
