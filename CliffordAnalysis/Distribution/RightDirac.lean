/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Distribution.Dirac
public import CliffordAnalysis.Smooth.RightDirac

/-!
# The distributional right Dirac operator

The right-handed counterpart of `Distribution/Dirac.lean`: `D_r T = ∑ᵢ (∂ᵢ T) eᵢ`, assembled
from mathlib's `Distribution.mapCLM` (right Clifford multiplication by `eᵢ`, a linear
endomorphism of a finite-dimensional space) and `Distribution.lineDerivCLM`, exactly as the left
operator is.  [BDS82, 4.4, p. 27] allows the constant coefficients `λ_α` to act on either side;
the right action is the one under which `T` is a right `A`-distribution in [BDS82, 8.8 (ii)].

The content is `distributionalRightDirac_cliffordOfFun`: on smooth functions the operator is
`smoothRightDirac` (`Smooth/RightDirac.lean`), by the same transport as on the left.  It is what
makes the right half of `D E = E D = δ` (`Distribution/FundamentalSolution.lean`) a statement.
-/

@[expose] public section

open TopologicalSpace
open scoped Distributions

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- Right Clifford multiplication by the `i`-th generator of the canonical negative Euclidean
frame, realized on the finite coordinate space. -/
def cliffordGeneratorRightCoordinateMap (n : ℕ) (i : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  cliffordCoordinateMap
    (LinearMap.mulRight ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)))

/-- **The distributional right Dirac operator**, `D_r T = ∑ᵢ (∂ᵢ T) eᵢ`. -/
def distributionalRightDirac (n : ℕ) :
    CliffordDistribution n →L[ℝ] CliffordDistribution n :=
  ∑ i : Fin n,
    (Distribution.mapCLM (cliffordGeneratorRightCoordinateMap n i)).comp
      (Distribution.lineDerivCLM (standardBasisVector i))

theorem distributionalRightDirac_apply (T : CliffordDistribution n) :
    distributionalRightDirac n T =
      ∑ i : Fin n, Distribution.mapCLM (cliffordGeneratorRightCoordinateMap n i)
        (Distribution.lineDerivCLM (standardBasisVector i) T) := by
  rw [distributionalRightDirac, sum_apply]
  rfl

/-- **The distributional right Dirac operator extends the smooth one**: for smooth `f`, the
distributional right Dirac derivative of the distribution induced by `f` is the distribution
induced by `smoothRightDirac f`. -/
theorem distributionalRightDirac_cliffordOfFun
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    distributionalRightDirac n (cliffordOfFun f) = cliffordOfFun (smoothRightDirac f) := by
  have hmul : ∀ i : Fin n, CliffordSmooth (fun x =>
      smoothPartial i f x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) :=
    fun i => (hf.smoothPartial i).comp_linearMap (LinearMap.mulRight ℝ _)
  have hD : smoothRightDirac f = fun x => ∑ i : Fin n,
      smoothPartial i f x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := rfl
  rw [distributionalRightDirac_apply, hD,
    cliffordOfFun_sum Finset.univ fun i _ => hmul i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivCLM_cliffordOfFun i hf, cliffordGeneratorRightCoordinateMap,
    mapCLM_cliffordOfFun _ (hf.smoothPartial i)]
  rfl

end CliffordAnalysis
