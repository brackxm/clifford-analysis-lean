/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Fueter
public import CliffordAnalysis.CK.HomogeneousBasis

/-!
# Higher CK/Fueter monomials

The polynomial CK extension turns each Clifford-valued spatial monomial into a
canonical monogenic polynomial. This file packages those elements and
identifies the explicit homogeneous CK basis with these Fueter monomials. The
boundary Dirac lowering rule that makes the construction recursive is
`polynomialDirac_tmul_monomial`, in `Polynomial/Dirac.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The canonical CK/Fueter monomial with Clifford coefficient `a` and spatial
exponent vector `α`. -/
def ckFueterMonomial
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    CKPolynomial n :=
  ckExtension (CliffordPolynomial.tmul a (MvPolynomial.monomial α 1))

/-- A CK/Fueter monomial is monogenic. -/
@[simp]
theorem ckDirac_ckFueterMonomial
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckDirac (ckFueterMonomial a α) = 0 := by
  exact ckDirac_ckExtension _

/-- Boundary evaluation of a CK/Fueter monomial recovers the prescribed
Clifford-valued monomial. -/
@[simp]
theorem ckBoundaryEval_ckFueterMonomial
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckBoundaryEval (ckFueterMonomial a α) =
      CliffordPolynomial.tmul a (MvPolynomial.monomial α 1) := by
  exact ckBoundaryEval_ckExtension _

/-- Evaluation of the polynomial factor at the all-ones point, used only to
extract the Clifford coefficient of a pure tensor.  It is `ℝ`-linear, not an
algebra map over the Clifford coefficients. -/
private noncomputable def boundaryCoeffAtOne (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (TensorProduct.rid ℝ (EuclideanCliffordAlgebra n)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (MvPolynomial.aeval (fun _ => (1 : ℝ))).toLinearMap

/-- **Distinct Clifford coefficients give distinct CK/Fueter monomials.**

Without this the CK/Fueter API is non-vacuous only up to the possibility that
`ckFueterMonomial` collapses: identities such as
`F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}`, and the anticommutation witness in
`Examples/Fueter.lean`, hold trivially when every monomial is `0`.  The proof is
the boundary round-trip `ckBoundaryEval_ckExtension`, then evaluating the
spatial monomial at the all-ones point, where it is `1`. -/
theorem ckFueterMonomial_left_injective {n : ℕ} (α : Fin n →₀ ℕ) :
    Function.Injective
      (fun a : EuclideanCliffordAlgebra n => ckFueterMonomial a α) := by
  intro a b h
  have hb := congrArg ckBoundaryEval h
  rw [ckBoundaryEval_ckFueterMonomial, ckBoundaryEval_ckFueterMonomial] at hb
  have hev := congrArg (boundaryCoeffAtOne n) hb
  simp only [show ∀ c : EuclideanCliffordAlgebra n,
        boundaryCoeffAtOne n
            (CliffordPolynomial.tmul c (MvPolynomial.monomial α 1)) =
          MvPolynomial.eval (fun _ => (1 : ℝ))
            (MvPolynomial.monomial α 1) • c from fun _ => rfl] at hev
  simpa [MvPolynomial.eval_monomial] using hev

/-- A CK/Fueter monomial vanishes exactly when its Clifford coefficient does. -/
theorem ckFueterMonomial_eq_zero_iff
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α = 0 ↔ a = 0 := by
  constructor
  · intro h
    refine ckFueterMonomial_left_injective α ?_
    show ckFueterMonomial a α = ckFueterMonomial 0 α
    rw [h, ckFueterMonomial,
      show CliffordPolynomial.tmul (0 : EuclideanCliffordAlgebra n)
          (MvPolynomial.monomial α 1) = 0 from TensorProduct.zero_tmul _ _,
      ckExtension_zero]
  · rintro rfl
    rw [ckFueterMonomial,
      show CliffordPolynomial.tmul (0 : EuclideanCliffordAlgebra n)
          (MvPolynomial.monomial α 1) = 0 from TensorProduct.zero_tmul _ _,
      ckExtension_zero]

/-- A CK/Fueter monomial with a nonzero Clifford coefficient is nonzero. -/
theorem ckFueterMonomial_ne_zero
    {n : ℕ} {a : EuclideanCliffordAlgebra n} (α : Fin n →₀ ℕ) (ha : a ≠ 0) :
    ckFueterMonomial a α ≠ 0 :=
  fun h => ha ((ckFueterMonomial_eq_zero_iff a α).1 h)

/-- A CK/Fueter monomial has total homogeneous degree equal to the total degree
of its exponent vector. -/
theorem ckFueterMonomial_mem_homogeneous
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α ∈ homogeneousCKSubmodule n α.degree := by
  apply ckExtension_mem_homogeneous
  exact CliffordPolynomial.tmul_mem_homogeneous a
    (MvPolynomial.isHomogeneous_monomial 1 rfl)

/-- Hence each CK/Fueter monomial belongs to the corresponding homogeneous
CK-monogenic subspace. -/
theorem ckFueterMonomial_mem_homogeneousMonogenic
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α ∈ homogeneousCKMonogenicSubmodule n α.degree := by
  exact (mem_homogeneousCKMonogenicSubmodule _).2
    ⟨ckFueterMonomial_mem_homogeneous a α, ckDirac_ckFueterMonomial a α⟩

/-- The degree-one CK/Fueter monomial is the previously constructed
Clifford-coefficient Fueter variable. -/
theorem ckFueterMonomial_single
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (i : Fin n) :
    ckFueterMonomial a (Finsupp.single i 1) =
      CKPolynomial.tmul a (MvPolynomial.X (some i)) -
        CKPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)
          (MvPolynomial.X none) := by
  unfold ckFueterMonomial
  have hX :
      MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) =
        MvPolynomial.X i := by
    rw [← MvPolynomial.X_pow_eq_monomial]
    simp
  rw [hX]
  exact ckExtension_tmul_X a i

/-- The explicit fixed-degree CK/Fueter basis. This is the previously proved
homogeneous CK monomial basis, now exposed under its constructive
interpretation. -/
noncomputable def homogeneousCKFueterBasis (n d : ℕ) :
    Module.Basis (Finset (Fin n) × HomogeneousExponent n d) ℝ
      ↥(homogeneousCKMonogenicSubmodule n d) :=
  homogeneousCKMonogenicMonomialBasis n d

/-- Each vector of the homogeneous CK/Fueter basis is exactly the CK/Fueter
monomial with the corresponding Clifford basis coefficient and exponent. -/
@[simp]
theorem homogeneousCKFueterBasis_apply
    {n d : ℕ} (s : Finset (Fin n)) (α : HomogeneousExponent n d) :
    (homogeneousCKFueterBasis n d (s, α)).1 =
      ckFueterMonomial (euclideanCliffordBasis n s) α.1 := by
  rw [homogeneousCKFueterBasis, homogeneousCKMonogenicMonomialBasis_apply]
  rfl

end CliffordAnalysis
