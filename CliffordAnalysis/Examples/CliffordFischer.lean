/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Fischer

/-!
# Worked example: the first Fischer splitting of a degree-one polynomial

Every homogeneous harmonic polynomial of degree `k+1` splits uniquely as
`M_{k+1} + X M_k` with both pieces monogenic.  The smallest instance with a
nonzero lower piece is degree `1` in two spatial variables.  Taking `2x₁` as
the input (the factor `2` only avoids halves in the components):

`2 x₁ = (x₁ + e₁e₀ x₂) + X (-e₀)`,

where `X = e₀ x₁ + e₁ x₂` is the position-vector operator, `x₁ + e₁e₀ x₂` is
monogenic of degree `1`, and the constant `-e₀` is monogenic of degree `0`.

The example ends by *identifying* the splitting: any monogenic pair reproducing
`2x₁` equals this one, via the public
`homogeneousHarmonic_monogenic_add_polynomialPosition_unique`.

## What the public API does and does not give here

The first splitting is fully reachable: existence is exhibited by hand and
uniqueness is a public theorem.

~~What is *not* reachable is the graded internal direct sum `P_d = ⨁ₛ Xˢ M_{d−s}`
— `homogeneousHarmonic_fischer_directSum` in `Polynomial/FischerMonogenic.lean`
is `private`, as is the disjointness fact
`homogeneousMonogenic_disjoint_position`.~~  **Both are public**, and this file
uses both below, under "The complementarity statement, now reachable".  The
graded direct sum itself is `cliffordFischer_internal_directSum`
(`Polynomial/FischerDirectSum.lean`), with the `DirectSum.IsInternal`
repackaging `cliffordFischer_isInternal` beside it.  This paragraph recorded
finding `R7` of `docs/audit.md` from the consumer side; `R7` is now closed and
the paragraph is kept only so the record shows when it stopped being true.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

namespace Examples

open MvPolynomial

/-- The degree-one monogenic component `x₁ + e₁e₀ x₂`. -/
def fischerMonogenicPart : CliffordPolynomial 2 :=
  CliffordPolynomial.tmul 1 (X (0 : Fin 2)) +
    CliffordPolynomial.tmul
      (euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0)
      (X 1)

/-- The degree-zero monogenic component `-e₀`. -/
def fischerConstantPart : CliffordPolynomial 2 :=
  CliffordPolynomial.ofClifford (-euclideanCliffordGenerator (0 : Fin 2))

/-! ### The components are monogenic and homogeneous -/

/-- `x₁ + e₁e₀ x₂` is monogenic: `D` sends it to `e₀ + e₁e₁e₀ = e₀ - e₀ = 0`. -/
theorem polynomialMonogenic_fischerMonogenicPart :
    PolynomialMonogenic fischerMonogenicPart := by
  rw [PolynomialMonogenic, fischerMonogenicPart, polynomialDirac_add,
    polynomialDirac_tmul_X, polynomialDirac_tmul_X, mul_one,
    show CliffordAlgebra.ι (euclideanQuadraticForm 2)
        (standardBasisVector (1 : Fin 2)) =
        euclideanCliffordGenerator 1 from rfl,
    show CliffordAlgebra.ι (euclideanQuadraticForm 2)
        (standardBasisVector (0 : Fin 2)) =
        euclideanCliffordGenerator 0 from rfl,
    ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul,
    show CliffordPolynomial.ofClifford (euclideanCliffordGenerator (0 : Fin 2)) +
        CliffordPolynomial.ofClifford (-euclideanCliffordGenerator (0 : Fin 2)) =
        CliffordPolynomial.ofClifford
          (euclideanCliffordGenerator (0 : Fin 2) +
            -euclideanCliffordGenerator (0 : Fin 2)) from
      (TensorProduct.add_tmul _ _ _).symm,
    add_neg_cancel]
  exact CliffordPolynomial.ofClifford_zero

/-- `x₁ + e₁e₀ x₂` is homogeneous of degree `1`. -/
theorem fischerMonogenicPart_mem_homogeneous :
    fischerMonogenicPart ∈ homogeneousCliffordSubmodule 2 1 := by
  refine Submodule.add_mem _ ?_ ?_
  · exact CliffordPolynomial.tmul_mem_homogeneous 1 (isHomogeneous_X ℝ (0 : Fin 2))
  · exact CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_X ℝ (1 : Fin 2))

/-- The degree-one monogenic component, as an element of the subspace. -/
def fischerM : HomogeneousMonogenicPolynomial 2 1 :=
  ⟨fischerMonogenicPart,
    (mem_homogeneousMonogenicSubmodule _).mpr
      ⟨fischerMonogenicPart_mem_homogeneous,
        polynomialMonogenic_fischerMonogenicPart⟩⟩

/-- Constants are monogenic, so `-e₀` is. -/
theorem polynomialMonogenic_fischerConstantPart :
    PolynomialMonogenic fischerConstantPart :=
  polynomialDirac_ofClifford _

/-- `-e₀` is homogeneous of degree `0`. -/
theorem fischerConstantPart_mem_homogeneous :
    fischerConstantPart ∈ homogeneousCliffordSubmodule 2 0 :=
  CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_one (Fin 2) ℝ)

/-- The degree-zero monogenic component, as an element of the subspace. -/
def fischerP : HomogeneousMonogenicPolynomial 2 0 :=
  ⟨fischerConstantPart,
    (mem_homogeneousMonogenicSubmodule _).mpr
      ⟨fischerConstantPart_mem_homogeneous,
        polynomialMonogenic_fischerConstantPart⟩⟩

/-! ### The position term, computed -/

/-- `X(-e₀) = x₁ - e₁e₀ x₂`.  Both Clifford relations are used: `e₀e₀ = -1`
gives the scalar term, and `e₁e₀` survives untouched in the second. -/
theorem polynomialPosition_fischerConstantPart :
    polynomialPosition fischerConstantPart =
      CliffordPolynomial.tmul 1 (X (0 : Fin 2)) -
        CliffordPolynomial.tmul
          (euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0)
          (X 1) := by
  rw [fischerConstantPart, CliffordPolynomial.ofClifford,
    polynomialPosition_tmul, Fin.sum_univ_two]
  simp only [mul_one, mul_neg,
    show euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 0 = -1 from
      euclideanCliffordGenerator_sq 0,
    neg_neg]
  rw [show CliffordPolynomial.tmul
      (-(euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0))
      (X (1 : Fin 2)) =
      -CliffordPolynomial.tmul
        (euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0)
        (X (1 : Fin 2)) from TensorProduct.neg_tmul _ _]
  rw [sub_eq_add_neg]

/-! ### The splitting -/

/-- **The explicit first Fischer splitting of `2x₁`.** -/
theorem coordinate_add_coordinate_eq_fischer_splitting :
    CliffordPolynomial.coordinate (0 : Fin 2) +
        CliffordPolynomial.coordinate 0 =
      fischerM.1 + polynomialPosition fischerP.1 := by
  show CliffordPolynomial.coordinate (0 : Fin 2) +
      CliffordPolynomial.coordinate 0 =
    fischerMonogenicPart + polynomialPosition fischerConstantPart
  rw [polynomialPosition_fischerConstantPart, fischerMonogenicPart,
    CliffordPolynomial.coordinate]
  abel

/-- **The splitting is the only one.**  Any pair of monogenic homogeneous
components reproducing `2x₁` is the pair above. -/
theorem fischer_splitting_unique
    (m : HomogeneousMonogenicPolynomial 2 1)
    (p : HomogeneousMonogenicPolynomial 2 0)
    (h : CliffordPolynomial.coordinate (0 : Fin 2) +
        CliffordPolynomial.coordinate 0 =
      m.1 + polynomialPosition p.1) :
    m.1 = fischerMonogenicPart ∧ p.1 = fischerConstantPart := by
  obtain ⟨hm, hp⟩ :=
    homogeneousHarmonic_monogenic_add_polynomialPosition_unique (n := 2) (k := 0)
      (by norm_num) (m := m) (p := p) (m' := fischerM) (p' := fischerP)
      (h.symm.trans coordinate_add_coordinate_eq_fischer_splitting)
  exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hp⟩

/-! ### The complementarity statement, now reachable

Before `CliffordAnalysis/Scalar/Fischer.lean` exposed its scalar counterpart publicly, the
statements below could not be made by a consumer at all: the disjointness and direct-sum
lemmas behind the splitting were `private`, so only the *uniqueness* half of the Fischer
theorem was reachable from outside the library.  They are kept here as a regression test of
that API decision, not because the mathematics is new. -/

/-- The degree-one monogenic polynomials and the position-multiples of the degree-zero ones
are disjoint inside the harmonic polynomials. -/
theorem homogeneousMonogenic_disjoint_position_two :
    Disjoint
      (homogeneousMonogenicSubmodule 2 1)
      (homogeneousMonogenicPositionSubmodule 2 0) :=
  homogeneousMonogenic_disjoint_position (by norm_num)

/-- The degree-one harmonic polynomials are exactly the sum of the two pieces, and the sum is
direct: this is the Fischer splitting as a statement about subspaces rather than about a
single polynomial. -/
theorem homogeneousHarmonic_fischer_directSum_two :
    homogeneousHarmonicSubmodule 2 1 =
        homogeneousMonogenicSubmodule 2 1 ⊔
          homogeneousMonogenicPositionSubmodule 2 0 ∧
      Disjoint
        (homogeneousMonogenicSubmodule 2 1)
        (homogeneousMonogenicPositionSubmodule 2 0) :=
  homogeneousHarmonic_fischer_directSum (by norm_num)

end Examples

end CliffordAnalysis
