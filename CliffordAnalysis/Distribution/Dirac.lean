/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Distribution.Basic
public import ClassicalAnalysis.DistributionTheory.DistributionalDirac
public import CliffordAnalysis.Smooth.Dirac

/-!
# The distributional Euclidean Dirac operator

The Dirac operator of this library is `D f = ∑ i, eᵢ • ∂ᵢ f`, with the canonical negative
Euclidean frame and **left** Clifford multiplication.  Both ingredients already exist on
mathlib's distribution space:

* `∂ᵢ` is `Distribution.lineDerivCLM (standardBasisVector i)`, defined by duality [BDS82, 4.4];
* `eᵢ • ·` is a fixed real-linear endomorphism of a finite-dimensional space, hence continuous,
  and `Distribution.mapCLM` pushes any continuous linear map of the codomain through a
  distribution.

So the distributional Dirac operator is *assembled*, not built:

`distributionalDirac n = ∑ i, mapCLM (eᵢ • ·) ∘L lineDerivCLM (eᵢ)`.

Assembling an operator proves nothing.  The content of this file is
`distributionalDirac_cliffordOfFun`: for a smooth Clifford-valued function `f`, the
distribution induced by `smoothDirac f` is the distributional Dirac derivative of the
distribution induced by `f`: the distributional operator *extends* the classical one.

The two monogenicity corollaries follow immediately, and together they say that for smooth
functions distributional monogenicity and classical monogenicity are the same condition.
-/

@[expose] public section

open TopologicalSpace
open scoped Distributions

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Left Clifford multiplication as a continuous map of the coordinate space -/

/-- Left Clifford multiplication by the `i`-th generator of the canonical negative Euclidean
frame, realized on the finite coordinate space.

Continuity is free: this is a linear endomorphism of a finite-dimensional real space, so
`LinearMap.continuous_of_finiteDimensional` applies.  That is what `cliffordCoordinateMap`
packages. -/
def cliffordGeneratorCoordinateMap (n : ℕ) (i : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  cliffordCoordinateMap
    (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)))

/-! ## The operator -/

/-- **The distributional Euclidean Dirac operator**, `D = ∑ i, eᵢ • ∂ᵢ`: an instance of the
hypercomplex constant-coefficient operator `P(D)T = ∑ ∂^α(λ_α T)` of [BDS82, 4.4, p. 27], with
`λ_{εᵢ} = eᵢ` (not [BDS82]'s own `D`, which lives on `ℝ^{m+1}` with `e₀ = 1`).

It is a genuine continuous linear endomorphism of `CliffordDistribution n`, the operator
`∑ᵢ Mᵢ ∂_{vᵢ}` of `ClassicalAnalysis/DistributionTheory/DistributionalDirac.lean` (`distributionalDiracWith`) with
`vᵢ = eᵢ` and `Mᵢ` left multiplication by `eᵢ`, composed from mathlib's `Distribution.mapCLM` and
`Distribution.lineDerivCLM`; no new continuity argument is needed. -/
def distributionalDirac (n : ℕ) :
    CliffordDistribution n →L[ℝ] CliffordDistribution n :=
  ClassicalAnalysis.distributionalDiracWith standardBasisVector (cliffordGeneratorCoordinateMap n)

theorem distributionalDirac_apply (T : CliffordDistribution n) :
    distributionalDirac n T =
      ∑ i : Fin n, Distribution.mapCLM (cliffordGeneratorCoordinateMap n i)
        (Distribution.lineDerivCLM (standardBasisVector i) T) :=
  ClassicalAnalysis.distributionalDiracWith_eq_sum _ _ T

/-! ## Agreement with the smooth Dirac operator

This is the theorem that anchors the definition. -/

/-- **The distributional Dirac operator extends the smooth one.**

For a smooth Clifford-valued function `f` on `ℝⁿ`, the distributional Dirac derivative of the
distribution induced by `f` is the distribution induced by `smoothDirac f`.

The proof is entirely transport: `lineDerivCLM_cliffordOfFun` identifies the dual derivative
with `smoothPartial` (this is where integration by parts is used), `mapCLM_cliffordOfFun`
identifies `mapCLM` with left Clifford multiplication, and `cliffordOfFun_sum` splits the
frame sum.  No new analysis happens here.  The minus sign of mathlib's `lineDerivCLM` cancels that
of integration by parts, so the operator extends the classical one, not its negative, as in
[BDS82, 17.4.1]. -/
theorem distributionalDirac_cliffordOfFun
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    distributionalDirac n (cliffordOfFun f) = cliffordOfFun (smoothDirac f) := by
  have hsmul : ∀ i : Fin n, CliffordSmooth (fun x =>
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i f x) :=
    fun i => (hf.smoothPartial i).clifford_smul _
  have hD : smoothDirac f = fun x => ∑ i : Fin n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i f x := rfl
  rw [distributionalDirac_apply, hD,
    cliffordOfFun_sum Finset.univ fun i _ => hsmul i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivCLM_cliffordOfFun i hf, cliffordGeneratorCoordinateMap,
    mapCLM_cliffordOfFun _ (hf.smoothPartial i)]
  rfl

/-! ## Distributional monogenicity -/

/-- A Clifford-valued distribution is monogenic when it is annihilated by the distributional
Dirac operator: the analogue, for this operator, of a *solution of `D`* in the sense of
[BDS82, 17.3 (ii), p. 144], whose `D` is the operator on `ℝ^{m+1}` with `e₀ = 1`. -/
def DistributionalMonogenic (T : CliffordDistribution n) : Prop :=
  distributionalDirac n T = 0

/-- A smooth monogenic function induces a distributionally monogenic distribution. -/
theorem DistributionalMonogenic.of_smoothMonogenic
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothMonogenic f) :
    DistributionalMonogenic (cliffordOfFun f) := by
  rw [DistributionalMonogenic, distributionalDirac_cliffordOfFun hf.1, hf.2,
    cliffordOfFun_zero]

/-- Conversely, a smooth function whose induced distribution is monogenic is monogenic.
Together with the previous result: for smooth functions the two notions agree. -/
theorem SmoothMonogenic.of_distributionalMonogenic
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (hT : DistributionalMonogenic (cliffordOfFun f)) :
    SmoothMonogenic f := by
  refine ⟨hf, ?_⟩
  have hDsmooth : CliffordSmooth (smoothDirac f) :=
    CliffordSmooth.sum Finset.univ fun i _ => (hf.smoothPartial i).clifford_smul _
  have hzero : cliffordOfFun (smoothDirac f) = cliffordOfFun (0 :
      EuclideanPoint n → EuclideanCliffordAlgebra n) := by
    rw [← distributionalDirac_cliffordOfFun hf, hT, cliffordOfFun_zero]
  exact cliffordOfFun_injective hDsmooth (cliffordSmooth_const 0) hzero

/-- A smooth function is monogenic exactly when the distribution it induces is. -/
theorem smoothMonogenic_iff_distributionalMonogenic
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    SmoothMonogenic f ↔ DistributionalMonogenic (cliffordOfFun f) :=
  ⟨DistributionalMonogenic.of_smoothMonogenic, SmoothMonogenic.of_distributionalMonogenic hf⟩

/-- Every polynomial monogenic gives a distributionally monogenic distribution. -/
theorem distributionalMonogenic_cliffordPolynomialRealize
    {P : CliffordPolynomial n} (hP : PolynomialMonogenic P) :
    DistributionalMonogenic (cliffordOfFun (cliffordPolynomialRealize n P)) :=
  DistributionalMonogenic.of_smoothMonogenic
    (polynomialMonogenic_realize_smoothMonogenic hP)

end CliffordAnalysis
