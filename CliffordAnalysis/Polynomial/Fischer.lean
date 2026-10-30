/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerClassicalUnique

/-!
# The Fischer decomposition equivalence

The first harmonic Fischer splitting is packaged as a real-linear equivalence
between pairs of homogeneous monogenic polynomials and homogeneous harmonic
polynomials, completing the polynomial Fischer-decomposition layer.

This module is the entry point of the layer: importing it pulls in the whole
development, from the Laplacian identities through the classical single-index
decomposition.

## References

For the Fischer decompositions in Euclidean Clifford analysis see [BDS10, eqs. (2), (3), (6),
(7)], [BCRS89, §2, p. 299] (`h_j = m_j + x m_{j−1}`; the unique `f_k = ∑ x^s m_{k−s}`, eq. (3)) and
[DSS92, II.1.10, Theorem 1.10.1 and Corollary 1.10.5, pp. 204–207]. All verified. See the
reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Fischer decomposition equivalence -/

/-- The addition map realizing the first harmonic Fischer decomposition. -/
def homogeneousHarmonicFischerLinearMap
    {n k : ℕ} (hn : 0 < n) :
    (HomogeneousMonogenicPolynomial n (k + 1) ×
        HomogeneousMonogenicPolynomial n k) →ₗ[ℝ]
      HomogeneousHarmonicPolynomial n (k + 1) where
  toFun mp := ⟨mp.1.1 + polynomialPosition mp.2.1, by
    rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn]
    apply (homogeneousMonogenicSubmodule n (k + 1) ⊔
      homogeneousMonogenicPositionSubmodule n k).add_mem
    · exact IsConcreteLE.le_iff.mp
        (le_sup_left :
          homogeneousMonogenicSubmodule n (k + 1) ≤
            homogeneousMonogenicSubmodule n (k + 1) ⊔
              homogeneousMonogenicPositionSubmodule n k) mp.1.2
    · refine IsConcreteLE.le_iff.mp
        (le_sup_right :
          homogeneousMonogenicPositionSubmodule n k ≤
            homogeneousMonogenicSubmodule n (k + 1) ⊔
              homogeneousMonogenicPositionSubmodule n k) ?_
      change polynomialPosition mp.2.1 ∈
        (homogeneousMonogenicSubmodule n k).map
          (polynomialPositionLinearMap (n := n))
      exact ⟨mp.2.1, mp.2.2, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change
      (x.1.1 + y.1.1) +
          polynomialPosition (x.2.1 + y.2.1) =
        (x.1.1 + polynomialPosition x.2.1) +
          (y.1.1 + polynomialPosition y.2.1)
    have hpos :=
      (polynomialPositionLinearMap (n := n)).map_add x.2.1 y.2.1
    rw [show polynomialPosition (x.2.1 + y.2.1) =
        polynomialPosition x.2.1 + polynomialPosition y.2.1 by
      simp [polynomialPosition]]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change
      c • x.1.1 + polynomialPosition (c • x.2.1) =
        c • (x.1.1 + polynomialPosition x.2.1)
    have hpos :=
      (polynomialPositionLinearMap (n := n)).map_smul c x.2.1
    rw [show polynomialPosition (c • x.2.1) =
        c • polynomialPosition x.2.1 by
      simp [polynomialPosition], smul_add]

/-- The bundled Fischer addition map has `m + X p` as its underlying value, by `rfl`: that
is its `toFun` field.  The content of the construction is its bijectivity, proved in
`homogeneousHarmonicFischerLinearMap_bijective`. -/
@[simp]
theorem homogeneousHarmonicFischerLinearMap_apply
    {n k : ℕ} (hn : 0 < n)
    (mp : HomogeneousMonogenicPolynomial n (k + 1) ×
      HomogeneousMonogenicPolynomial n k) :
    (homogeneousHarmonicFischerLinearMap hn mp).1 =
      mp.1.1 + polynomialPosition mp.2.1 :=
  rfl

/-- The Fischer addition map is bijective in positive dimension. -/
theorem homogeneousHarmonicFischerLinearMap_bijective
    {n k : ℕ} (hn : 0 < n) :
    Function.Bijective
      (homogeneousHarmonicFischerLinearMap (n := n) (k := k) hn) := by
  constructor
  · intro x y hxy
    have hvalues :
        x.1.1 + polynomialPosition x.2.1 =
          y.1.1 + polynomialPosition y.2.1 := by
      exact congrArg Subtype.val hxy
    obtain ⟨hm, hp⟩ :=
      homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn hvalues
    exact Prod.ext hm hp
  · intro h
    obtain ⟨m, p, hmp⟩ :=
      homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn h
    refine ⟨(m, p), ?_⟩
    apply Subtype.ext
    exact hmp.symm

/-- The first harmonic Fischer decomposition as a real-linear equivalence:
a pair of consecutive homogeneous monogenic pieces maps to m + X p. -/
noncomputable def homogeneousHarmonicFischerEquiv
    {n k : ℕ} (hn : 0 < n) :
    (HomogeneousMonogenicPolynomial n (k + 1) ×
        HomogeneousMonogenicPolynomial n k) ≃ₗ[ℝ]
      HomogeneousHarmonicPolynomial n (k + 1) :=
  LinearEquiv.ofBijective
    (homogeneousHarmonicFischerLinearMap (n := n) (k := k) hn)
    (homogeneousHarmonicFischerLinearMap_bijective hn)

/-- The Fischer equivalence has the same underlying value as the linear map it is built
from, by `rfl`: `LinearEquiv.ofBijective` changes no value, only adds an inverse. -/
@[simp]
theorem homogeneousHarmonicFischerEquiv_apply
    {n k : ℕ} (hn : 0 < n)
    (mp : HomogeneousMonogenicPolynomial n (k + 1) ×
      HomogeneousMonogenicPolynomial n k) :
    (homogeneousHarmonicFischerEquiv hn mp).1 =
      mp.1.1 + polynomialPosition mp.2.1 :=
  rfl

end CliffordAnalysis
