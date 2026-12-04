/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.FiniteCoefficient

@[expose] public section

/-!
# Positivity of the center coefficient in every dimension `m ≥ 4`

This file proves the strict positivity argument for the actual alternating
numerator in the manuscript, using Mathlib's strict convexity of real powers.
It has no `sorry` or new axioms.

This verifies the sign of the stated finite coefficient formula.  Identifying
that formula with the shape derivative of the genuine Szegő kernel remains a
separate analytic obligation in the library adapter.
-/

noncomputable section

namespace ClassicalAnalysis.SzegoDiagonals.GeneralDimension

/-- The numerator of the three-term divided-difference expression. -/
def alternatingNumerator (A B C q : ℝ) : ℝ :=
  (B - A) * C ^ q - (C - A) * B ^ q + (C - B) * A ^ q

/-- Strict convexity of `x ↦ x^q` proves the required numerator is positive.

This is a theorem for arbitrary positive ordered centers, not a finite list of
dimension checks.  Real powers are used throughout, including odd dimensions.
-/
theorem alternatingNumerator_pos
    {A B C q : ℝ} (hA : 0 < A) (hAB : A < B) (hBC : B < C)
    (hq : 1 < q) :
    0 < alternatingNumerator A B C q := by
  have hC : 0 < C := hA.trans (hAB.trans hBC)
  have hs := (strictConvexOn_rpow hq).slope_strict_mono_adjacent
    (x := A) (y := B) (z := C) hA.le hC.le hAB hBC
  exact FiniteCoefficient.alternatingNumerator_pos A B C
    (A ^ q) (B ^ q) (C ^ q) hAB hBC hs

/-- The exponent `p + 1`, where `p = m/2` in the manuscript. -/
def exponent (m : ℕ) : ℝ := (m : ℝ) / 2 + 1

theorem exponent_gt_one {m : ℕ} (hm : 4 ≤ m) : 1 < exponent m := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  dsimp [exponent]
  linarith

/-- The all-dimensional alternating sum at the four chosen cap centers. -/
def centerAlternatingSum (m : ℕ) : ℝ :=
  ((m : ℝ) ^ 2 * ((m : ℝ) + 2) / (2 : ℝ) ^ exponent m) *
    alternatingNumerator 1 (4 / 3) (5 / 3) (exponent m) /
      ((1 : ℝ) * (4 / 3) * (5 / 3)) ^ exponent m

/-- The alternating sum is positive for every integer dimension `m ≥ 4`. -/
theorem centerAlternatingSum_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < centerAlternatingSum m := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnum : 0 < alternatingNumerator 1 (4 / 3) (5 / 3) (exponent m) :=
    alternatingNumerator_pos (by norm_num) (by norm_num) (by norm_num)
      (exponent_gt_one hm)
  have hpref : 0 <
      (m : ℝ) ^ 2 * ((m : ℝ) + 2) / (2 : ℝ) ^ exponent m :=
    div_pos (mul_pos (pow_pos hmpos 2) (by linarith))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hden : 0 < ((1 : ℝ) * (4 / 3) * (5 / 3)) ^ exponent m :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact div_pos (mul_pos hpref hnum) hden

/-- Center determinant `sqrt(22)/6`, multiplied by the alternating sum and by
the five kernel-normalization factors.  Here `σ` is sphere area; its positivity
is supplied by the existing geometric development. -/
def normalizedCenterCoefficient (m : ℕ) (σ : ℝ) : ℝ :=
  (Real.sqrt 22 / 6) * centerAlternatingSum m / σ ^ 5

theorem normalizedCenterCoefficient_pos
    {m : ℕ} (hm : 4 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    0 < normalizedCenterCoefficient m σ := by
  have hsqrt : 0 < Real.sqrt (22 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hdet : 0 < Real.sqrt (22 : ℝ) / 6 := div_pos hsqrt (by norm_num)
  exact div_pos (mul_pos hdet (centerAlternatingSum_pos hm)) (pow_pos hσ 5)

/-! ## Substitution of actual real powers into the finite weighted identity -/

/-- For an arbitrary common squared base length D, the six surviving
weighted terms are a divided difference of the real power x^(p+1).
No assumption on the shape of the incident edges is needed for the identity. -/
theorem weightedStarSum_rpow_eq_closed
    (m A B C D p : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (FiniteCoefficient.orders.map fun o => (FiniteCoefficient.orderSign o : ℝ) *
      FiniteCoefficient.weightedChainValue m
        (FiniteCoefficient.starEdge (0,0) (A,A ^ (-p)) (B,B ^ (-p))
          (C,C ^ (-p)) (D,D ^ (-p)) o.1 o.2.1)
        (FiniteCoefficient.starEdge (0,0) (A,A ^ (-p)) (B,B ^ (-p))
          (C,C ^ (-p)) (D,D ^ (-p)) o.2.1 o.2.2.1)
        (FiniteCoefficient.starEdge (0,0) (A,A ^ (-p)) (B,B ^ (-p))
          (C,C ^ (-p)) (D,D ^ (-p)) o.2.2.1 o.2.2.2)).sum =
      (m ^ 2 / 2 * (m + 4 / D) * D ^ (-p)) *
        alternatingNumerator A B C (p + 1) / (A * B * C) ^ (p + 1) := by
  have hpair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (1 / x - 1 / y) * x ^ (-p) * y ^ (-p) =
        (y - x) / (x ^ (p + 1) * y ^ (p + 1)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      Real.rpow_add_one hx.ne', Real.rpow_add_one hy.ne']
    field_simp [hx.ne', hy.ne', (Real.rpow_pos_of_pos hx p).ne',
      (Real.rpow_pos_of_pos hy p).ne']
  rw [FiniteCoefficient.sum_orders_weightedStar_eq,
    hpair A B hA hB, hpair A C hA hC, hpair B C hB hC,
    FiniteCoefficient.commonDenominator A B C
      (A ^ (p + 1)) (B ^ (p + 1)) (C ^ (p + 1))
      (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne'
      (Real.rpow_pos_of_pos hC _).ne',
    Real.mul_rpow (mul_nonneg hA.le hB.le) hC.le, Real.mul_rpow hA.le hB.le,
    alternatingNumerator]
  ring

/-- Substituting `A^(-p), B^(-p), C^(-p), 2^(-p)` into the kernel-checked
24-term weighted identity gives the real-power closed formula.  This closes the
finite algebraic substitution step for nonintegral `p` as well as integral `p`.
The analytic identification with a kernel derivative is still separate. -/
theorem weightedSum_rpow_eq_closed
    (m A B C p : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    FiniteCoefficient.weightedSum m A B C
        (A ^ (-p)) (B ^ (-p)) (C ^ (-p)) ((2 : ℝ) ^ (-p)) =
      (m ^ 2 * (m + 2) / (2 : ℝ) ^ (p + 1)) *
        alternatingNumerator A B C (p + 1) / (A * B * C) ^ (p + 1) := by
  rw [FiniteCoefficient.weightedSum_eq_starEdge,
    weightedStarSum_rpow_eq_closed m A B C 2 p hA hB hC]
  have hscale : m ^ 2 / 2 * (m + 4 / 2) * (2 : ℝ) ^ (-p) =
      m ^ 2 * (m + 2) / (2 : ℝ) ^ (p + 1) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']
    ring
  rw [hscale]

/-- The weighted sum with actual real powers at the chosen centers. -/
def weightedCenterSum (m : ℕ) : ℝ :=
  FiniteCoefficient.weightedSum (m : ℝ) 1 (4 / 3) (5 / 3)
    ((1 : ℝ) ^ (-((m : ℝ) / 2)))
    ((4 / 3 : ℝ) ^ (-((m : ℝ) / 2)))
    ((5 / 3 : ℝ) ^ (-((m : ℝ) / 2)))
    ((2 : ℝ) ^ (-((m : ℝ) / 2)))

theorem weightedCenterSum_eq (m : ℕ) :
    weightedCenterSum m = centerAlternatingSum m := by
  simpa [weightedCenterSum, centerAlternatingSum, exponent] using
    weightedSum_rpow_eq_closed (m : ℝ) 1 (4 / 3) (5 / 3) ((m : ℝ) / 2)
      (by norm_num) (by norm_num) (by norm_num)

theorem weightedCenterSum_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < weightedCenterSum m := by
  rw [weightedCenterSum_eq]
  exact centerAlternatingSum_pos hm

/-! ## Exact dimension-four specializations -/

theorem centerAlternatingSum_four : centerAlternatingSum 4 = 81 / 250 := by
  norm_num [centerAlternatingSum, exponent, alternatingNumerator, Real.rpow_ofNat]

theorem normalizedCenterCoefficient_four (σ : ℝ) :
    normalizedCenterCoefficient 4 σ = 27 * Real.sqrt 22 / (500 * σ ^ 5) := by
  rw [normalizedCenterCoefficient, centerAlternatingSum_four]
  calc
    (Real.sqrt 22 / 6) * (81 / 250) / σ ^ 5 =
        (27 * Real.sqrt 22 / 500) / σ ^ 5 := by congr 1; ring
    _ = 27 * Real.sqrt 22 / (500 * σ ^ 5) := by rw [div_div]

theorem normalizedCenterCoefficient_four_eq_finite (σ : ℝ) :
    normalizedCenterCoefficient 4 σ = FiniteCoefficient.normalizedCoefficient4 σ := by
  rw [normalizedCenterCoefficient_four, FiniteCoefficient.normalizedCoefficient4_eq]

end ClassicalAnalysis.SzegoDiagonals.GeneralDimension
