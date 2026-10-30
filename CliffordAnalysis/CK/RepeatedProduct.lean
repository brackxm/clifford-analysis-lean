/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Product
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Repeated CK products of Fueter variables

The CK product makes the degree-one Fueter variables into constructive
generators for all unit-coefficient Fueter monomials.  Powers are defined by
actual repeated CK multiplication, and an arbitrary exponent vector is obtained
by multiplying the corresponding coordinate powers in the canonical order on
`Fin n`. The repeated products of the `zᵢ` are computed in [BDS82, 14.13.2, p. 113].
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The unit-coefficient degree-one Fueter generator in coordinate `i`. -/
def ckFueterGenerator {n : ℕ} (i : Fin n) : CKPolynomial n :=
  ckFueterMonomial 1 (Finsupp.single i 1)

/-- Repeated CK product of the `i`th degree-one Fueter generator. -/
def ckFueterGeneratorPower {n : ℕ} (i : Fin n) : ℕ → CKPolynomial n
  | 0 => ckProductOne n
  | k + 1 => ckProduct (ckFueterGeneratorPower i k) (ckFueterGenerator i)

/-- Repeated CK powers of a degree-one Fueter generator are the corresponding
single-coordinate Fueter monomials. -/
@[simp]
theorem ckFueterGeneratorPower_eq_monomial
    {n : ℕ} (i : Fin n) (k : ℕ) :
    ckFueterGeneratorPower i k =
      ckFueterMonomial 1 (Finsupp.single i k) := by
  induction k with
  | zero =>
      unfold ckFueterGeneratorPower ckProductOne ckFueterMonomial
      apply congrArg ckExtension
      simp [CliffordPolynomial.tmul, Algebra.TensorProduct.one_def]
  | succ k ih =>
      rw [ckFueterGeneratorPower, ih, ckFueterGenerator,
        ckProduct_ckFueterMonomial]
      simp [Finsupp.single_add]

/-- Ordered finite CK product of coordinate powers along a list of spatial
coordinates.  The exponent vector `α` supplies the multiplicity of each
coordinate generator. -/
def ckFueterProductList {n : ℕ}
    (α : Fin n →₀ ℕ) (l : List (Fin n)) : CKPolynomial n :=
  l.foldr
    (fun i F => ckProduct (ckFueterGeneratorPower i (α i)) F)
    (ckProductOne n)

/-- The ordered CK product along a list is the Fueter monomial whose exponent
is the sum of the corresponding coordinate exponent vectors. -/
theorem ckFueterProductList_eq_monomial
    {n : ℕ} (α : Fin n →₀ ℕ) (l : List (Fin n)) :
    ckFueterProductList α l =
      ckFueterMonomial 1
        ((l.map fun i => Finsupp.single i (α i)).sum) := by
  induction l with
  | nil =>
      unfold ckFueterProductList ckProductOne ckFueterMonomial
      apply congrArg ckExtension
      simp [CliffordPolynomial.tmul, Algebra.TensorProduct.one_def]
  | cons i l ih =>
      rw [ckFueterProductList, List.foldr_cons,
        ckFueterGeneratorPower_eq_monomial]
      change
        ckProduct (ckFueterMonomial 1 (Finsupp.single i (α i)))
          (ckFueterProductList α l) = _
      rw [ih, ckProduct_ckFueterMonomial]
      simp

/-- Canonical finite repeated CK product for an arbitrary exponent vector:
for each spatial coordinate, multiply the corresponding degree-one Fueter
variable exactly `α i` times, in the canonical order on `Fin n`. -/
def ckFueterRepeatedProduct {n : ℕ} (α : Fin n →₀ ℕ) : CKPolynomial n :=
  ckFueterProductList α (Finset.univ.toList)

/-- The canonical repeated product of degree-one Fueter generators is exactly
the higher unit-coefficient Fueter monomial. -/
@[simp]
theorem ckFueterRepeatedProduct_eq_monomial
    {n : ℕ} (α : Fin n →₀ ℕ) :
    ckFueterRepeatedProduct α = ckFueterMonomial 1 α := by
  rw [ckFueterRepeatedProduct, ckFueterProductList_eq_monomial]
  congr 2
  have hsum :
      ((Finset.univ.toList.map fun i => Finsupp.single i (α i)).sum) =
        ∑ i : Fin n, Finsupp.single i (α i) := by
    simp
  rw [hsum, Finsupp.univ_sum_single]

/-- Arbitrary Clifford-coefficient Fueter monomials are obtained by one left
CK product with the constant coefficient monomial, followed by the finite
product of degree-one generators. -/
theorem ckFueterMonomial_eq_coefficient_ckProduct_repeated
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial a α =
      ckProduct (ckFueterMonomial a 0) (ckFueterRepeatedProduct α) := by
  rw [ckFueterRepeatedProduct_eq_monomial,
    ckProduct_ckFueterMonomial]
  simp

end CliffordAnalysis
