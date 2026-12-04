/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.UniformChord
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.LocalSchur

@[expose] public section

/-!
# Off-diagonal chord geometry for general radial kernel estimates

The common distance and smooth chord facts are independent of the
older plateau-specific uniform bounds and operator derivative wrappers.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingUniformKernel

open ExistingRadialFamily ExistingRadialCancellation ExistingUniformChord ExistingLocalSchur

/-- The denominator is estimated off the diagonal; actual jets on the diagonal
are identically zero and are included separately in the final kernel bound. -/
abbrev SeparatedSpherePair (m : ℕ) :=
  {p : unitSphere m × unitSphere m // p.1 ≠ p.2}

/-- The distance `|x - y|` of a separated pair of sphere points. -/
def pairDistance {m : ℕ} (p : SeparatedSpherePair m) : ℝ :=
  ‖(p.1.1 : Ambient m) - (p.1.2 : Ambient m)‖

theorem pair_ne {m : ℕ} (p : SeparatedSpherePair m) :
    (p.1.1 : Ambient m) ≠ (p.1.2 : Ambient m) := by
  intro h
  exact p.2 (Subtype.ext h)

theorem pairDistance_pos {m : ℕ} (p : SeparatedSpherePair m) : 0 < pairDistance p :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (pair_ne p))

theorem pairDistance_power_product (n : ℕ) (p : SeparatedSpherePair (n + 1)) :
    pairDistance p ^ (-((n + 1 : ℕ) : ℝ)) * pairDistance p ^ 2 =
      radialSchurWeightReal n p.1.1 p.1.2 := by
  rw [radialSchurWeightReal, norm_sub_rev]
  rw [← Real.rpow_natCast (pairDistance p) 2, ← Real.rpow_add (pairDistance_pos p)]
  congr 1
  push_cast
  ring

theorem smoothOn_radialChord_power {m : ℕ} (P : RadialProfiles m)
    (p : ℝ) {u v : Ambient m} (hne : u ≠ v) :
    ContDiffOn ℝ ∞
      (fun t => ‖radialPosition P t u - radialPosition P t v‖ ^ p)
      {t : Parameters | (P.lipSum t : ℝ) < 1} := by
  have h : ContDiffOn ℝ ∞
      (fun t => ‖u - v‖ ^ p * ‖normalizedChord P t u v‖ ^ p)
      {t : Parameters | (P.lipSum t : ℝ) < 1} :=
    contDiffOn_const.mul (smoothOn_normalizedChord_power P p hne)
  exact h.congr fun t _ => radialChord_power_eq P p t hne

end ClassicalAnalysis.SzegoDiagonals.ExistingUniformKernel
