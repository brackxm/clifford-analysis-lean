/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyPiecewiseSmooth
public import ClassicalAnalysis.Forms.PiecewiseSmoothBall

/-!
# The Cauchy formulas on the piecewise-smooth ball

Plan item 7: on the closed unit ball as a piecewise-smooth
domain (`ClassicalAnalysis/Forms/PiecewiseSmoothBall.lean`), whose outer boundary chain
`ballOuterChain` is `∂(∑ₖ oₖ φₖ)` exactly, its interior faces cancelling, with all its faces on the
sphere, the formulas of `Harmonic/CauchyPiecewiseSmooth.lean` hold at **every** point of the open
ball, the points of the interior faces of the pieces included.

* `PiecewiseSmoothDomain.ball_fluxMul_cauchyKernel_sub_eq` — unnormalized,
  `∫_{∂B} K(y − x) dσ_y f(y) = −σ(Sⁿ) f(x) + ∫_B K(y − x) D f(y) dy`;
* `PiecewiseSmoothDomain.ball_cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub` — **the
  Cauchy–Pompeiu formula** `f(x) = ∫_{∂B} E(y − x) dσ_y f(y) − ∫_B E(y − x) D f(y) dy`;
* `PiecewiseSmoothDomain.ball_fluxMul_fundamentalSolution_sub` — **the Cauchy integral formula**
  `f(x) = ∫_{∂B} E(y − x) dσ_y f(y)` for `f` monogenic near the closed ball;

all at every `x` with `|x|² < 1`, `f` of class `C¹` on an open set containing the closed ball.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ}

private theorem ball_carrier_subset {U : Set (EuclideanPoint (n + 1))}
    (hK : {x | euclideanNormSq x ≤ 1} ⊆ U) : (ball n).carrier ⊆ U := by
  rw [carrier_ball]; exact hK

/-- **The Cauchy–Pompeiu formula on the piecewise-smooth ball**, unnormalized:
`∫_{∂B} K(y − x) dσ_y f(y) = −σ(Sⁿ) f(x) + ∫_B K(y − x) D f(y) dy` at every `x` of the open ball. -/
theorem ball_fluxMul_cauchyKernel_sub_eq
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : {x | euclideanNormSq x ≤ 1} ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    cubeChainFluxMul (ball n).boundary (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in {y | euclideanNormSq y ≤ 1},
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have h := (ball n).fluxMul_cauchyKernel_sub_eq hU (ball_carrier_subset hK) hf
    (setOf_euclideanNormSq_lt_one_subset_interior hx)
    fun _ hτ => notMem_image_of_mem_support_boundary_ball hx hτ
  rwa [carrier_ball] at h

/-- **The Cauchy–Pompeiu formula on the piecewise-smooth ball** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂B} E(y − x) dσ_y f(y) − ∫_B E(y − x) D f(y) dy` at every `x` of the open ball. -/
theorem ball_cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : {x | euclideanNormSq x ≤ 1} ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    cliffordCoordinates f x =
      cubeChainFluxMul (ball n).boundary (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in {y | euclideanNormSq y ≤ 1},
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have h := (ball n).cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU
    (ball_carrier_subset hK) hf (setOf_euclideanNormSq_lt_one_subset_interior hx)
    fun _ hτ => notMem_image_of_mem_support_boundary_ball hx hτ
  rwa [carrier_ball] at h

/-- **The Cauchy integral formula on the piecewise-smooth ball** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{∂B} E(y − x) dσ_y f(y)` for `f` monogenic near the closed ball, at every `x` of the open
ball, the points of the interior faces of the pieces included. -/
theorem ball_fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : {x | euclideanNormSq x ≤ 1} ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    cubeChainFluxMul (ball n).boundary (fun y => fundamentalSolution (n + 1) (y - x)) f =
      cliffordCoordinates f x :=
  (ball n).fluxMul_fundamentalSolution_sub hU (ball_carrier_subset hK) hf hD
    (setOf_euclideanNormSq_lt_one_subset_interior hx)
    fun _ hτ => notMem_image_of_mem_support_boundary_ball hx hτ

end ClassicalAnalysis.PiecewiseSmoothDomain
