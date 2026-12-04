/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.NBlockFueterMultisetBasis
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicDimension

/-!
# Two blocks: the basis `V_{(α)} e_A` against Lemma 4.1

[DSS92, II.4, Lemma 4.1, p. 254]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`,
`dim M⁺_{(k,l)} = dim M⁺(m₁; k) · dim M⁺(m₂; l)`; the library proves it for the separately
monogenic Clifford polynomials of `Polynomial/` (`finrank_separatelyMonogenicSubmodule_eq_mul`,
`Spherical/Polyaxial/SeparatelyMonogenicDimension.lean`) through the bihomogeneous Fischer decomposition.
`Polyaxial/Block/NBlockFueterMultisetBasis.lean` counts the inner separately spherical monogenic
functions of `N` blocks through the basis `V_{(α)} e_A` of [DSS92, II.3.3, Theorem 3.3.1 (ii),
p. 245]. This file checks that the two counts agree for `N = 2`.

* `finrank_polySepHomogeneousMonogenic_two` — for blocks `ℝ^{a+1}`, `ℝ^{b+1}`,
  `dim` of the function space of degree `(k, l)` equals `dim M⁺_{(k,l)}` of `Polynomial/`.

## Deviations from the source

The agreement is of dimensions: the two spaces (functions on `ℝ^{a+1} × ℝ^{b+1}` with values in
the coordinates of `Cl_{0,m}`, and Clifford polynomials on `ℝ^{(a+1)+(b+1)}`) are not identified
here. For one block they are (`Harmonic/Polyaxial/BlockFueterPolynomialIdentification.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **Two blocks against Lemma 4.1** [DSS92, II.4, Lemma 4.1, p. 254]: for
`ℝ^{(a+1)+(b+1)} = ℝ^{a+1} × ℝ^{b+1}`, the inner separately spherical monogenics of degree
`(k, l)` with values in `Cl_{0,m}`, counted through the basis `V_{(α)} e_A`, have the dimension of
the space `M⁺_{(k,l)}` of separately monogenic Clifford polynomials of `Polynomial/`. -/
theorem finrank_polySepHomogeneousMonogenic_two (a b k l : ℕ) :
    Module.finrank ℝ (polySepHomogeneousMonogenic (sourceBlockAction ![a, b]) ![k, l]) =
      Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
        (secondBlock (a + 1) (b + 1)) k l) := by
  rw [finrank_polySepHomogeneousMonogenic_eq_prod, Fin.prod_univ_two,
    finrank_separatelyMonogenicSubmodule_eq_mul (Nat.succ_pos a) (Nat.succ_pos b)]
  rfl

end CliffordAnalysis
