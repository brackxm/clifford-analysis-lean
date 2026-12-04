/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Continuation

/-!
# The derivatives of the continuations off the axis

[DSS92, III.2.3, Remarks 2.3.2 (6), p. 324] on `{|x₀| < |x|}` (`GeneralizedPower/Derivative.lean`):
`∂₀ CK(|x|^α Pₖ) = −α CK(x |x|^{α−2} Pₖ)` and `∂₀ CK(x |x|^β Pₖ) = (n + 2k + β) CK(|x|^β Pₖ)`.
`∂₀` keeps monogenicity, so by the uniqueness of the continuations
(`eqOn_compl_axis_of_eqOn_generalizedPowerDomain`), for `n ≥ 2` the same relations hold on `{x ≠ 0}`
between any continuations `G_I`, `G_O` of the powers:

`∂₀ G_I^α = −α G_O^{α−2}`   (`eqOn_smoothCKTimeDerivative_continuation_inner`),
`∂₀ G_O^β = (n + 2k + β) G_I^β`   (`eqOn_smoothCKTimeDerivative_continuation_outer`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `∂₀` of a continuation `G` of `F` is `∂₀ F` on `{|x₀| < |x|}`. -/
theorem eqOn_smoothCKTimeDerivative_of_eqOn_generalizedPowerDomain
    {G F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : EqOn G F (axialDomain n generalizedPowerDomain)) :
    EqOn (smoothCKTimeDerivative G) (smoothCKTimeDerivative F)
        (axialDomain n generalizedPowerDomain) :=
  fun _ hp => smoothCKTimeDerivative_congr_of_eventuallyEq
    (eventuallyEq_of_mem ((isOpen_axialDomain isOpen_generalizedPowerDomain).mem_nhds hp) h)

/-- **The derivative of a continuation of an inner power** [DSS92, III.2.3, Remarks 2.3.2 (6),
p. 324], `n ≥ 2`: if `G_I`, `G_O` continue `CK(|x|^α Pₖ)`, `CK(x |x|^{α−2} Pₖ)` monogenically
to `{x ≠ 0}`, then `∂₀ G_I = −α G_O` there. -/
theorem eqOn_smoothCKTimeDerivative_continuation_inner (hn : 2 ≤ n) {α : ℝ} {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {GI GO : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIeq : EqOn GI (innerGeneralizedPower α k P) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOeq : EqOn GO (outerGeneralizedPower (α - 2) k P) (axialDomain n generalizedPowerDomain)) :
    EqOn (smoothCKTimeDerivative GI) (fun p => (-α) • GO p) {p | p.2 ≠ 0} := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  refine eqOn_compl_axis_of_eqOn_generalizedPowerDomain hn
      (hGI.smoothCKTimeDerivative (by omega) hO)
    (hGO.const_smul hO _) fun p hp => ?_
  rw [eqOn_smoothCKTimeDerivative_of_eqOn_generalizedPowerDomain hGIeq hp,
    eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn α hP hp]
  simp only [hGOeq hp]

/-- **The derivative of a continuation of an outer power** [DSS92, III.2.3, Remarks 2.3.2 (6),
p. 324], `n ≥ 2`: if `G_O`, `G_I` continue `CK(x |x|^β Pₖ)`, `CK(|x|^β Pₖ)` monogenically to
`{x ≠ 0}`, then `∂₀ G_O = (n + 2k + β) G_I` there. -/
theorem eqOn_smoothCKTimeDerivative_continuation_outer (hn : 2 ≤ n) {β : ℝ} {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {GO GI : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOeq : EqOn GO (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain))
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIeq : EqOn GI (innerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain)) :
    EqOn (smoothCKTimeDerivative GO) (fun p => ((n : ℝ) + 2 * k + β) • GI p) {p | p.2 ≠ 0} := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  refine eqOn_compl_axis_of_eqOn_generalizedPowerDomain hn
      (hGO.smoothCKTimeDerivative (by omega) hO)
    (hGI.const_smul hO _) fun p hp => ?_
  rw [eqOn_smoothCKTimeDerivative_of_eqOn_generalizedPowerDomain hGOeq hp,
    eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn β hP hp]
  simp only [hGIeq hp]

end CliffordAnalysis
