/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterExpansion
public import CliffordAnalysis.CK.RightEquivalence

/-!
# The Fueter monomials as a basis over the right Clifford action

`CK/FueterExpansion.lean` proves that a degree-`d` CK-monogenic polynomial is uniquely
`∑_α F_{1,α} a_α`.  That is exactly the statement that the Fueter monomials are a **basis** of
that space over the Clifford numbers acting on the right, and this file packages it as one:

* `homogeneousCliffordRightBasis` — the monomials `x^α` are a basis of the degree-`d` boundary
  space over `Cl_{0,n}ᵐᵒᵖ`;
* `homogeneousCKMonogenicRightBasis` — its image under the CK correspondence, whose basis
  vectors are the Fueter monomials `F_{1,α} = CK(x^α)`.

Both are `Module.Basis` in mathlib's sense, so the usual basis API — coordinates, `repr`,
`Basis.ext` — applies.  The real bases already in the library are indexed by *pairs*
`(Clifford basis element, exponent)`; these are indexed by exponents alone, which is the
classical indexing and the reason the Clifford coefficients have to sit on the right.

## Scope

As in `CK/FueterExpansion.lean`, the basis vectors are `CK(x^α)`; `CK/SymmetrizedGeneral.lean`
proves these equal the classical symmetrized ambient products `V_α`, and `CK/FueterClassical.lean`
restates the basis in those terms.  Nothing here is an
orthogonality statement: the Clifford-valued Fischer form of `Polynomial/FischerInner.lean` lives
on the polynomial side and nothing transports it to the CK side, so "basis" means basis, not
orthogonal basis.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- The degree-`d` monomial `x^α`, as an element of the boundary space viewed as a right
Clifford module. -/
def homogeneousCliffordRightMonomial (n d : ℕ) (α : HomogeneousExponent n d) :
    ↥(homogeneousCliffordRightSubmodule n d) :=
  ⟨CliffordPolynomial.tmul 1 (MvPolynomial.monomial α.1 1),
    CliffordPolynomial.tmul_mem_homogeneous 1 (MvPolynomial.isHomogeneous_monomial _ α.2)⟩

/-- Scaling a monomial on the right puts the Clifford number in the coefficient, which is what
makes the exponent-indexed family a basis. -/
theorem coe_smul_homogeneousCliffordRightMonomial
    {n d : ℕ} (a : (EuclideanCliffordAlgebra n)ᵐᵒᵖ) (α : HomogeneousExponent n d) :
    (a • homogeneousCliffordRightMonomial n d α).1 =
      CliffordPolynomial.tmul a.unop (MvPolynomial.monomial α.1 1) := by
  show polynomialRightMul a.unop
      (CliffordPolynomial.tmul 1 (MvPolynomial.monomial α.1 1)) = _
  rw [polynomialRightMul_tmul, one_mul]

/-- A family of right-scaled monomials assembles to the polynomial the boundary expansion
assembles. -/
theorem coe_sum_smul_homogeneousCliffordRightMonomial
    {n d : ℕ} (a : HomogeneousExponent n d → (EuclideanCliffordAlgebra n)ᵐᵒᵖ) :
    (∑ α : HomogeneousExponent n d, a α • homogeneousCliffordRightMonomial n d α).1 =
      ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (a α).unop (MvPolynomial.monomial α.1 1) := by
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun α _ => coe_smul_homogeneousCliffordRightMonomial (a α) α

/-- The monomials are linearly independent over the right Clifford action: this is uniqueness of
the boundary expansion, `homogeneousCliffordRightAssembly_injective`. -/
theorem linearIndependent_homogeneousCliffordRightMonomial (n d : ℕ) :
    LinearIndependent (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (homogeneousCliffordRightMonomial n d) := by
  classical
  refine Fintype.linearIndependent_iffₛ.mpr fun a b hab α => ?_
  have hcarrier :
      ∑ β : HomogeneousExponent n d,
          CliffordPolynomial.tmul (a β).unop (MvPolynomial.monomial β.1 1) =
        ∑ β : HomogeneousExponent n d,
          CliffordPolynomial.tmul (b β).unop (MvPolynomial.monomial β.1 1) := by
    rw [← coe_sum_smul_homogeneousCliffordRightMonomial,
      ← coe_sum_smul_homogeneousCliffordRightMonomial, hab]
  have hcoeff : (fun β => (a β).unop) = fun β => (b β).unop :=
    homogeneousCliffordRightAssembly_injective n d (Subtype.ext hcarrier)
  exact MulOpposite.unop_injective (congrFun hcoeff α)

/-- The monomials span the boundary space over the right Clifford action: this is existence of
the boundary expansion, `homogeneousClifford_rightExpansion`. -/
theorem span_homogeneousCliffordRightMonomial (n d : ℕ) :
    ⊤ ≤ Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (Set.range (homogeneousCliffordRightMonomial n d)) := by
  classical
  intro f _
  have hexp : f = ∑ α : HomogeneousExponent n d,
      (MulOpposite.op (homogeneousCliffordRightCoeff n d ⟨f.1, f.2⟩ α)) •
        homogeneousCliffordRightMonomial n d α := by
    refine Subtype.ext ?_
    rw [coe_sum_smul_homogeneousCliffordRightMonomial]
    exact homogeneousClifford_rightExpansion ⟨f.1, f.2⟩
  rw [hexp]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨α, rfl⟩

/-- **The monomials are a basis of the boundary space over the right Clifford action**, indexed
by exponent vectors alone — unlike the real monomial basis, which is indexed by pairs
`(Clifford basis element, exponent)`. -/
def homogeneousCliffordRightBasis (n d : ℕ) :
    Module.Basis (HomogeneousExponent n d) (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      ↥(homogeneousCliffordRightSubmodule n d) :=
  Module.Basis.mk (linearIndependent_homogeneousCliffordRightMonomial n d)
    (span_homogeneousCliffordRightMonomial n d)

/-- The basis vectors are the monomials. -/
@[simp]
theorem homogeneousCliffordRightBasis_apply
    {n d : ℕ} (α : HomogeneousExponent n d) :
    homogeneousCliffordRightBasis n d α = homogeneousCliffordRightMonomial n d α :=
  Module.Basis.mk_apply _ _ α

/-- **The Fueter monomials are a basis of the degree-`d` CK-monogenic polynomials over the right
Clifford action.**  It is the monomial basis of the boundary space, transported along the
right-module CK correspondence; the transport is legitimate because `ckExtension` is right
Clifford-linear. -/
def homogeneousCKMonogenicRightBasis (n d : ℕ) :
    Module.Basis (HomogeneousExponent n d) (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      ↥(homogeneousCKMonogenicRightSubmodule n d) :=
  (homogeneousCliffordRightBasis n d).map (homogeneousCKExtensionRightLinearEquiv n d)

/-- The basis vectors are the Fueter monomials `F_{1,α} = CK(x^α)`. -/
@[simp]
theorem homogeneousCKMonogenicRightBasis_apply
    {n d : ℕ} (α : HomogeneousExponent n d) :
    (homogeneousCKMonogenicRightBasis n d α).1 = ckFueterMonomial 1 α.1 := by
  show (homogeneousCKExtensionRightLinearEquiv n d
    (homogeneousCliffordRightBasis n d α)).1 = _
  rw [homogeneousCliffordRightBasis_apply]
  rfl

/-- Both spaces are therefore free right `Cl_{0,n}`-modules, of the same rank: the number of
exponent vectors of degree `d`, which is `C(n+d-1, d)` by stars and bars
(`natCard_homogeneousExponent`). -/
instance homogeneousCliffordRightFree (n d : ℕ) :
    Module.Free (EuclideanCliffordAlgebra n)ᵐᵒᵖ ↥(homogeneousCliffordRightSubmodule n d) :=
  Module.Free.of_basis (homogeneousCliffordRightBasis n d)

/-- The degree-`d` CK-monogenic polynomials are a free right `Cl_{0,n}`-module on the Fueter
monomials. -/
instance homogeneousCKMonogenicRightFree (n d : ℕ) :
    Module.Free (EuclideanCliffordAlgebra n)ᵐᵒᵖ ↥(homogeneousCKMonogenicRightSubmodule n d) :=
  Module.Free.of_basis (homogeneousCKMonogenicRightBasis n d)

end CliffordAnalysis
