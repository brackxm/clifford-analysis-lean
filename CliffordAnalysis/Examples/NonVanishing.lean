/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Distribution.Dirac
public import CliffordAnalysis.Smooth.Local

/-!
# The Dirac operators are not the zero map

**This file contains no mathematics.**  Everything in it is obvious to a reader
who knows what `D` is.  It exists because the formalization did not say it, and
a formalization that does not say it does not mean what it appears to mean.

This is finding `N2` of `docs/audit-distribution-fueter.md`.  Before this file, nothing
in the library ruled out

`polynomialDirac = 0`,  `smoothDirac = 0`,  `distributionalDirac n = 0`.

Had those held, `PolynomialMonogenic`, `SmoothMonogenic` and
`DistributionalMonogenic` would each be the constantly-true predicate, every
theorem asserting that some polynomial or function is monogenic would be
content-free, and the transfer theorems — in particular
`smoothMonogenic_iff_distributionalMonogenic` — would be `True ↔ True`.  Each
of those theorems is correctly *proved*; none of them is thereby shown to be
about anything.  Non-vacuity is a separate obligation, and this is where it is
discharged.

## The witness

One witness serves all three layers: the `i`-th coordinate.

* as a Clifford polynomial, `CliffordPolynomial.coordinate i = 1 ⊗ xᵢ`;
* as a smooth function, `coordinateFunction n i : x ↦ xᵢ`;
* as a distribution, `cliffordOfFun (coordinateFunction n i)`.

Its Dirac derivative is the constant `eᵢ`, and `eᵢ ≠ 0` because `eᵢ² = -1` in a
nontrivial algebra.  The three layers are then chained by the transfer theorems
the library already has, in the direction they were never used in: the
*contrapositive*.  `polynomialMonogenic_iff_smoothDirac_realize_eq_zero` carries
the polynomial witness up to the smooth layer, and
`SmoothMonogenic.of_distributionalMonogenic` carries it up to the distributional
one.  So the transfer theorems pay for themselves here — non-vacuity at the
bottom rung propagates to the top for free.

**Every statement needs `0 < n`, and says so.**  In dimension zero
`Cl_{0,0} ≅ ℝ`, there are no coordinates, the empty frame sum is `0`, and
`polynomialDirac` really *is* the zero map: the vacuity the audit warns about is
a theorem when `n = 0`.  The hypothesis is therefore not bureaucratic.  Where a
statement is indexed by an `i : Fin n` the hypothesis is carried by `i` itself
and is not repeated.

## Contents

| statement | rules out |
| --- | --- |
| `polynomialDirac_ne_zero` | `polynomialDirac = 0` |
| `smoothDirac_ne_zero` | `smoothDirac = 0` |
| `distributionalDirac_ne_zero` | `distributionalDirac n = 0` |
| `exists_not_polynomialMonogenic` | `PolynomialMonogenic ≡ True` |
| `exists_smooth_not_smoothMonogenic` | `SmoothMonogenic ≡ True` |
| `exists_not_distributionalMonogenic` | `DistributionalMonogenic ≡ True` |

Where an argument below needs `(1 : EuclideanCliffordAlgebra n) ≠ 0`, it gets it from
mathlib's `Nontrivial (CliffordAlgebra Q)` instance (any nontrivial base ring in which `2` is
invertible), so `one_ne_zero` applies with no argument from this library.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Nontriviality of the Euclidean Clifford algebra -/

/-! This file originally proved the nontriviality instance and the nonvanishing of the
generators locally.  The instance is gone: it duplicated mathlib's
`Nontrivial (CliffordAlgebra Q)` from `Mathlib/LinearAlgebra/CliffordAlgebra/Contraction.lean`.
The nonvanishing of the generators, `generator_ne_zero`, now lives with the rest of the
Euclidean basis API in `Euclidean/Basis.lean`, because it is general API rather than example
material.  It sits there rather than in `Frame.lean` because it argues from `eᵢ² = -1` to
`1 ≠ 0` and so needs the mathlib instance.  `Basis.lean` imports `Contraction`;
`Frame.lean` does not.

`CliffordPolynomial.ofClifford_ne_zero` below is deliberately *not* relocated to
`Polynomial/Basic.lean`.  Its proof here routes through `cliffordPolynomialRealize` and
evaluation at `0`, which would drag the whole analytic import stack into a file near the
bottom of the layering — reintroducing exactly the inversion that `Polynomial/Dirac.lean`
and `Polynomial/MonomialBasis.lean` were created to remove.  Moving it deserves a
tensor-product-level proof first. -/

namespace CliffordPolynomial

/-- A nonzero Clifford number gives a nonzero constant polynomial.  Proved by
realizing the polynomial as a function and evaluating anywhere. -/
theorem ofClifford_ne_zero {n : ℕ} {a : EuclideanCliffordAlgebra n} (ha : a ≠ 0) :
    ofClifford a ≠ 0 := by
  intro hzero
  refine ha ?_
  have := congrFun (congrArg (cliffordPolynomialRealize n) hzero) (0 : EuclideanPoint n)
  simpa [ofClifford] using this

end CliffordPolynomial

namespace Examples

/-! ## Rung 1: the polynomial Dirac operator -/

/-- The Dirac derivative of the `i`-th coordinate polynomial is the constant `eᵢ`,
which is nonzero. -/
theorem polynomialDirac_coordinate_ne_zero {n : ℕ} (i : Fin n) :
    polynomialDirac (CliffordPolynomial.coordinate i) ≠ 0 := by
  rw [polynomialDirac_coordinate]
  exact CliffordPolynomial.ofClifford_ne_zero (generator_ne_zero i)

/-- **A non-monogenic Clifford polynomial exists**: the coordinate `xᵢ` is not
monogenic. -/
theorem not_polynomialMonogenic_coordinate {n : ℕ} (i : Fin n) :
    ¬ PolynomialMonogenic (CliffordPolynomial.coordinate i) :=
  polynomialDirac_coordinate_ne_zero i

/-- **The polynomial Dirac operator is not the zero map** in positive dimension. -/
theorem polynomialDirac_ne_zero {n : ℕ} (hn : 0 < n) :
    (polynomialDirac : CliffordPolynomial n → CliffordPolynomial n) ≠ 0 := by
  intro hzero
  exact polynomialDirac_coordinate_ne_zero ⟨0, hn⟩ (by rw [hzero]; rfl)

/-- **Polynomial monogenicity is not the constantly-true predicate.** -/
theorem exists_not_polynomialMonogenic {n : ℕ} (hn : 0 < n) :
    ∃ P : CliffordPolynomial n, ¬ PolynomialMonogenic P :=
  ⟨CliffordPolynomial.coordinate ⟨0, hn⟩, not_polynomialMonogenic_coordinate _⟩

/-! ## Rung 2: the smooth Dirac operator -/

/-- The `i`-th Euclidean coordinate as a Clifford-valued function, `x ↦ xᵢ`.

This is the realization of `CliffordPolynomial.coordinate i`, written out so that
the smooth and distributional witnesses below name an explicit function rather
than an image under `cliffordPolynomialRealize`. -/
def coordinateFunction (n : ℕ) (i : Fin n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => x i • (1 : EuclideanCliffordAlgebra n)

theorem cliffordPolynomialRealize_coordinate {n : ℕ} (i : Fin n) :
    cliffordPolynomialRealize n (CliffordPolynomial.coordinate i) = coordinateFunction n i := by
  funext x
  simp [CliffordPolynomial.coordinate, CliffordPolynomial.ofMvPolynomial, coordinateFunction]

theorem cliffordSmooth_coordinateFunction {n : ℕ} (i : Fin n) :
    CliffordSmooth (coordinateFunction n i) := by
  rw [← cliffordPolynomialRealize_coordinate i]
  exact cliffordPolynomialRealize_smooth _

/-- The smooth Dirac derivative of `x ↦ xᵢ` is nonzero: it is the constant
function `eᵢ`. -/
theorem smoothDirac_coordinateFunction_ne_zero {n : ℕ} (i : Fin n) :
    smoothDirac (coordinateFunction n i) ≠ 0 := by
  rw [← cliffordPolynomialRealize_coordinate i]
  intro hzero
  exact not_polynomialMonogenic_coordinate i
    ((polynomialMonogenic_iff_smoothDirac_realize_eq_zero _).mpr hzero)

/-- **A smooth function that is not monogenic exists.** -/
theorem not_smoothMonogenic_coordinateFunction {n : ℕ} (i : Fin n) :
    ¬ SmoothMonogenic (coordinateFunction n i) := fun hf =>
  smoothDirac_coordinateFunction_ne_zero i hf.2

/-- **The smooth Dirac operator is not the zero map** in positive dimension. -/
theorem smoothDirac_ne_zero {n : ℕ} (hn : 0 < n) :
    (smoothDirac : (EuclideanPoint n → EuclideanCliffordAlgebra n) →
      EuclideanPoint n → EuclideanCliffordAlgebra n) ≠ 0 := by
  intro hzero
  exact smoothDirac_coordinateFunction_ne_zero ⟨0, hn⟩ (by rw [hzero]; rfl)

/-- **Smooth monogenicity is not the constantly-true predicate**, even among
smooth functions — so the `CliffordSmooth` conjunct is not what makes
`SmoothMonogenic` fail here. -/
theorem exists_smooth_not_smoothMonogenic {n : ℕ} (hn : 0 < n) :
    ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordSmooth f ∧ ¬ SmoothMonogenic f :=
  ⟨coordinateFunction n ⟨0, hn⟩, cliffordSmooth_coordinateFunction _,
    not_smoothMonogenic_coordinateFunction _⟩

/-! ## Rung 3: the distributional Dirac operator

This is the rung finding `N2` names explicitly. -/

/-- The distribution induced by `x ↦ xᵢ` is not killed by the distributional Dirac
operator.

The proof is the contrapositive of `SmoothMonogenic.of_distributionalMonogenic`:
if the distribution were monogenic then, the function being smooth, the function
would be monogenic, which rung 2 refutes. -/
theorem distributionalDirac_coordinateFunction_ne_zero {n : ℕ} (i : Fin n) :
    distributionalDirac n (cliffordOfFun (coordinateFunction n i)) ≠ 0 := fun hzero =>
  not_smoothMonogenic_coordinateFunction i
    (SmoothMonogenic.of_distributionalMonogenic (cliffordSmooth_coordinateFunction i) hzero)

/-- **The distributional Dirac operator is not the zero map** in positive
dimension.  This is the statement finding `N2` of `docs/audit-distribution-fueter.md`
asks for. -/
theorem distributionalDirac_ne_zero {n : ℕ} (hn : 0 < n) :
    distributionalDirac n ≠ 0 := by
  intro hzero
  exact distributionalDirac_coordinateFunction_ne_zero ⟨0, hn⟩ (by rw [hzero]; rfl)

/-- **A non-monogenic Clifford distribution exists.** -/
theorem not_distributionalMonogenic_coordinateFunction {n : ℕ} (i : Fin n) :
    ¬ DistributionalMonogenic (cliffordOfFun (coordinateFunction n i)) :=
  distributionalDirac_coordinateFunction_ne_zero i

/-- **Distributional monogenicity is not the constantly-true predicate.** -/
theorem exists_not_distributionalMonogenic {n : ℕ} (hn : 0 < n) :
    ∃ T : CliffordDistribution n, ¬ DistributionalMonogenic T :=
  ⟨cliffordOfFun (coordinateFunction n ⟨0, hn⟩),
    not_distributionalMonogenic_coordinateFunction _⟩

/-! ## What the transfer theorem now says

With the three rungs in place, `smoothMonogenic_iff_distributionalMonogenic` is
an equivalence between two conditions that are each satisfiable and each
refutable, rather than an equivalence of two constantly-true predicates.  The
statement below records the refutable half at a concrete function; the
satisfiable half is `distributionalMonogenic_cliffordPolynomialRealize` applied
to any monogenic polynomial, of which the library has many. -/

/-- At the coordinate function, both sides of
`smoothMonogenic_iff_distributionalMonogenic` are false — so the equivalence is
not `True ↔ True`. -/
theorem smoothMonogenic_iff_distributionalMonogenic_not_vacuous {n : ℕ} (hn : 0 < n) :
    ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordSmooth f ∧ ¬ SmoothMonogenic f ∧ ¬ DistributionalMonogenic (cliffordOfFun f) :=
  ⟨coordinateFunction n ⟨0, hn⟩, cliffordSmooth_coordinateFunction _,
    not_smoothMonogenic_coordinateFunction _,
    not_distributionalMonogenic_coordinateFunction _⟩

end Examples

/-! ### The local predicate is not determined by the restriction

Audit finding `N10`: `SmoothMonogenicOnNhd f Ω` is a condition on `f` *near* `Ω`, not on `f|_Ω`.
For a non-open `Ω` two globally smooth functions can agree on `Ω` and disagree on the predicate.
That is unavoidable for a differential operator and is not a defect — what the `OnNhd` suffix
does is announce it, following mathlib's convention for `HarmonicOnNhd`.  This theorem is the
machine-checked form of the counterexample, kept so the claim cannot rot; its counterpart is
`smoothMonogenicOnNhd_congr`, which restores locality exactly when `Ω` is open. -/
theorem smoothMonogenicOnNhd_not_determined_by_restriction {n : ℕ} (hn : 0 < n) :
    ∃ (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) (Ω : Set (EuclideanPoint n)),
      CliffordSmooth f ∧ CliffordSmooth g ∧
        Set.EqOn f g Ω ∧ SmoothMonogenicOnNhd f Ω ∧ ¬ SmoothMonogenicOnNhd g Ω := by
  obtain ⟨x₀, hx₀⟩ :=
    Function.ne_iff.1 (Examples.smoothDirac_coordinateFunction_ne_zero (n := n) ⟨0, hn⟩)
  refine ⟨fun _ => Examples.coordinateFunction n ⟨0, hn⟩ x₀,
    Examples.coordinateFunction n ⟨0, hn⟩, {x₀},
    cliffordSmooth_const _, Examples.cliffordSmooth_coordinateFunction _, ?_, ?_, ?_⟩
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; rfl
  · exact (SmoothMonogenic.smoothMonogenicOnNhd
      ⟨cliffordSmooth_const _, by funext x; simp [smoothDirac, smoothPartial_const]⟩ _)
  · intro hg; exact hx₀ (hg x₀ rfl).2


end CliffordAnalysis
