/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.CapCoefficient
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.EndpointDifferentiation

@[expose] public section

/-!
# The differentiated kernel coefficient is the cap integrand coefficient

This bridge reconciles the separate real-power factors used in the cap
coefficient with the actual four-operator derivative calculation.  It does
not identify that scalar integrand with a moving-domain kernel variation.
-/

noncomputable section

namespace ClassicalAnalysis.SzegoDiagonals.EndpointCoefficientBridge

open EndpointDifferentiation

/-- The chain coefficient already used in the cap integral is precisely the
literal four-factor Euler derivative of the three-edge radial kernel. -/
theorem chainCoefficient_eq_fourOperator (m : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    CapCoefficient.chainCoefficient m a b c =
      fourOperator ((m : ℝ) - 1)
        (threeEdgeFactor a b c ((m : ℝ) / 2)) 1 1 1 := by
  have hq : (m : ℝ) - 1 = 2 * ((m : ℝ) / 2) - 1 := by ring
  rw [hq, three_edge_four_operator_identity ha hb hc,
    Real.mul_rpow (mul_pos ha hb).le hc.le, Real.mul_rpow ha.le hb.le]
  unfold CapCoefficient.chainCoefficient
  ring

end ClassicalAnalysis.SzegoDiagonals.EndpointCoefficientBridge
