/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonCauchyKernel
public import CliffordAnalysis.Polynomial.CliffordL2Module

/-!
# The Hardy module of eigenfunctions of the Dirac operator

[BVAbv, §2]: for `λ ∈ ℝ`, the Hardy module `H²_λ(B_m(1))` of eigenfunctions of the Dirac operator,
`∂ₓ f = λ f` in the unit ball, with radial boundary values in `L₂(S^{m−1})`:
`lim_{r→1} ‖f_r‖² < ∞`, `‖f_r‖² = ∫_{S^{m−1}} |f(rω)|² dS(ω)` (`ballSphereNormSq`,
`IsDiracEigenHardy`), with the norm `‖f‖ = lim_{r→1} ‖f_r‖` (`diracEigenHardyNorm`) and the
`ℝ_m`-valued products `(f_r, g_r) = ∫_{S^{m−1}} \overline{f(rω)} g(rω) dS(ω)`
(`ballSphereInner`), read in coordinates.  Point evaluation is bounded on it
(`Hardy/DiracEigenCauchy.lean`); the traces converge in `L²(S^{m−1})`, mode by mode
(`Hardy/DiracEigenHardyModes.lean`), and `H²_λ` is a right Hilbert module with reproducing kernel
(`Hardy/DiracEigenHardyModule.lean`).

The paper's own statements: `Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv

/-- `‖f_r‖² = ∫_{S^{m−1}} |f(rω)|² dS(ω)`. -/
def ballSphereNormSq (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (r : ℝ) : ℝ :=
  ∫ ω, ‖CliffordSelf.ofCl (f (r • 𝔢 m ω))‖ ^ 2 ∂sphereMeasure m

/-- `(f_r, g_r) = ∫_{S^{m−1}} \overline{f(rω)} g(rω) dS(ω)`, in coordinates. -/
def ballSphereInner (f g : EuclideanPoint m → EuclideanCliffordAlgebra m) (r : ℝ) :
    EuclideanCliffordAlgebra m :=
  (𝔈 m).symm (∫ ω, 𝔈 m (cliffordConj (f (r • 𝔢 m ω)) * g (r • 𝔢 m ω)) ∂sphereMeasure m)

/-- **`H²_λ(B_m(1))`** [BVAbv, Definition 2.1]: `f` is `C¹` in the unit ball, `∂ₓ f = λ f` there,
and `lim_{r→1} ‖f_r‖²` exists. -/
def IsDiracEigenHardy (μ : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ContDiffOn ℝ 1 (fun x => 𝔈 m (f x)) {x | euclideanNormSq x < 1} ∧
    Set.EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1} ∧
    ∃ L, Tendsto (ballSphereNormSq f) (𝓝[<] 1) (𝓝 L)

/-- The norm `‖f‖ = lim_{r→1} ‖f_r‖` of `H²_λ(B_m(1))`. -/
def diracEigenHardyNorm (f : EuclideanPoint m → EuclideanCliffordAlgebra m) : ℝ :=
  √(limUnder (𝓝[<] (1 : ℝ)) (ballSphereNormSq f))

end CliffordAnalysis
