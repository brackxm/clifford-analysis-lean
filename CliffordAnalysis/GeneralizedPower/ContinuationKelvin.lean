/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Continuation

/-!
# The inversion of the continuations off the axis

[DSS92, III.2.3, Remarks 2.3.2 (3), (2.11), p. 323] on `{|x₀| < |x|}`
(`GeneralizedPower/Kelvin.lean`): `J [CK(|x|^α Pₖ)] = −CK(x |x|^{−n−1−α−2k} Pₖ)` and
`J [CK(x |x|^β Pₖ)] = CK(|x|^{−n−1−β−2k} Pₖ)`, `J f(x) = x̄/|x|^{n+1} f(−x̄/|x|²)`. `J` keeps
monogenicity on `{x ≠ 0}` (`smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis`), so by the
uniqueness of the continuations (`eqOn_compl_axis_of_eqOn_generalizedPowerDomain`), for `n ≥ 2` the
same relations hold on `{x ≠ 0}` between any continuations `G_I`, `G_O` of the powers:

`J G_I^α = −G_O^{−n−1−α−2k}`   (`eqOn_ckReflectedInversion_continuation_inner`),
`J G_O^β = G_I^{−n−1−β−2k}`   (`eqOn_ckReflectedInversion_continuation_outer`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The inversion of a continuation of an inner power** [DSS92, III.2.3, (2.11), p. 323],
`n ≥ 2`: if `G_I`, `G_O` continue `CK(|x|^α Pₖ)`, `CK(x |x|^{−n−1−α−2k} Pₖ)` monogenically to
`{x ≠ 0}`, then `J G_I = −G_O` there. -/
theorem eqOn_ckReflectedInversion_continuation_inner (hn : 2 ≤ n) {α : ℝ} {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {GI GO : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIeq : EqOn GI (innerGeneralizedPower α k P) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOeq : EqOn GO (outerGeneralizedPower (-((n : ℝ) + 1) - α - 2 * k) k P)
      (axialDomain n generalizedPowerDomain)) :
    EqOn (ckInversion fun q => GI (-q)) (fun p => -GO p) {p | p.2 ≠ 0} := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hneg : SmoothCKMonogenicOnNhd (fun p => -GO p) {p | p.2 ≠ 0} := by
    simpa using hGO.const_smul hO (-1)
  refine eqOn_compl_axis_of_eqOn_generalizedPowerDomain hn
    (smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis hGI) hneg fun p hp => ?_
  rw [eqOn_ckReflectedInversion_of_eqOn hGIeq hp, eqOn_ckReflectedInversion_innerGeneralizedPower hn α hP hp,
    hGOeq hp]

/-- **The inversion of a continuation of an outer power** [DSS92, III.2.3, (2.11), p. 323],
`n ≥ 2`: if `G_O`, `G_I` continue `CK(x |x|^β Pₖ)`, `CK(|x|^{−n−1−β−2k} Pₖ)` monogenically to
`{x ≠ 0}`, then `J G_O = G_I` there. -/
theorem eqOn_ckReflectedInversion_continuation_outer (hn : 2 ≤ n) {β : ℝ} {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {GO GI : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOeq : EqOn GO (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain))
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIeq : EqOn GI (innerGeneralizedPower (-((n : ℝ) + 1) - β - 2 * k) k P)
      (axialDomain n generalizedPowerDomain)) :
    EqOn (ckInversion fun q => GO (-q)) GI {p | p.2 ≠ 0} := by
  refine eqOn_compl_axis_of_eqOn_generalizedPowerDomain hn
    (smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis hGO) hGI fun p hp => ?_
  rw [eqOn_ckReflectedInversion_of_eqOn hGOeq hp, eqOn_ckReflectedInversion_outerGeneralizedPower hn β hP hp,
    hGIeq hp]

end CliffordAnalysis
