/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.FiniteCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Actual radial differentiation of the separated ball kernel

The Euler operators in this file are defined with Mathlib's `deriv`.  The
first and second moments are proved by the chain and product rules for real
powers, not prescribed as a formal multiplier.  The squared edge distance
`a` is assumed positive; no integrality assumption on the exponent is used.

Identifying the resulting scalar expression with the moving-domain Szegő
kernel variation is a separate analytic obligation.
-/

noncomputable section

namespace ClassicalAnalysis.SzegoDiagonals.EndpointDifferentiation

open Filter
open scoped Topology

/-- The positive off-diagonal radial denominator near radius one. -/
def radialDenominator (a r : ℝ) : ℝ := (1 - r) ^ 2 + a * r

/-- The endpoint has `α = 1`; the middle edge has `α = 0`. -/
def radialFactor (a p α r : ℝ) : ℝ :=
  r ^ α * radialDenominator a r ^ (-p)

/-- The ordinary Euler differential operator `r d/dr`. -/
def euler (f : ℝ → ℝ) (r : ℝ) : ℝ := r * deriv f r

/-- The logarithmic Euler derivative, on the positive radial neighborhood. -/
def radialLogMoment (a p α r : ℝ) : ℝ :=
  α - p * r * (2 * (r - 1) + a) / radialDenominator a r

@[simp] theorem radialDenominator_one (a : ℝ) :
    radialDenominator a 1 = a := by simp [radialDenominator]

theorem radialDenominator_eq (a r : ℝ) :
    radialDenominator a r = 1 - (2 - a) * r + r ^ 2 := by
  unfold radialDenominator
  ring

@[simp] theorem radialFactor_one (a p α : ℝ) :
    radialFactor a p α 1 = a ^ (-p) := by simp [radialFactor]

theorem hasDerivAt_radialDenominator (a r : ℝ) :
    HasDerivAt (radialDenominator a) (2 * (r - 1) + a) r := by
  convert (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).pow 2).add
    ((hasDerivAt_id r).const_mul a) using 1
  · rfl
  · simp; ring

theorem hasDerivAt_radialFactor {a p α r : ℝ}
    (hr : 0 < r) (ha : 0 < radialDenominator a r) :
    HasDerivAt (radialFactor a p α)
      (α * r ^ (α - 1) * radialDenominator a r ^ (-p) +
        r ^ α * ((2 * (r - 1) + a) * (-p) *
          radialDenominator a r ^ (-p - 1))) r := by
  convert (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul
    ((hasDerivAt_radialDenominator a r).rpow_const (Or.inl ha.ne')) using 1
  rfl

theorem euler_radialFactor {a p α r : ℝ}
    (hr : 0 < r) (ha : 0 < radialDenominator a r) :
    euler (radialFactor a p α) r =
      radialFactor a p α r * radialLogMoment a p α r := by
  rw [euler, (hasDerivAt_radialFactor hr ha).deriv]
  rw [Real.rpow_sub_one hr.ne', Real.rpow_sub_one ha.ne']
  unfold radialFactor radialLogMoment
  field_simp; ring

theorem hasDerivAt_radialFactor_one {a p α : ℝ} (ha : 0 < a) :
    HasDerivAt (radialFactor a p α) ((α - p) * a ^ (-p)) 1 := by
  have h := hasDerivAt_radialFactor (a := a) (p := p) (α := α)
    (r := 1) (by norm_num) (by simpa using ha)
  convert h using 1
  simp only [radialDenominator_one, Real.one_rpow, sub_self, mul_zero,
    zero_add, mul_one, one_mul]
  rw [Real.rpow_sub_one ha.ne']
  field_simp; ring

theorem radialLogMoment_one {a p α : ℝ} (ha : 0 < a) :
    radialLogMoment a p α 1 = α - p := by
  simp [radialLogMoment, ha.ne']

theorem hasDerivAt_radialLogMoment_one {a p α : ℝ} (ha : 0 < a) :
    HasDerivAt (radialLogMoment a p α) (-(2 * p / a)) 1 := by
  have hn : HasDerivAt (fun r : ℝ => p * r * (2 * (r - 1) + a))
      (p * a + p * 2) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).const_mul p).mul
      ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul 2).add_const a)
      using 1
    · rfl
    · norm_num
  have hd := hasDerivAt_radialDenominator a 1
  have h := (hasDerivAt_const (1 : ℝ) α).sub
    (hn.div hd (by simpa using ha.ne'))
  convert h using 1
  · rfl
  · simp only [radialDenominator_one, sub_self, mul_zero, zero_add,
      mul_one, zero_sub]
    field_simp; ring

/-- A genuine derivative of the Euler derivative, evaluated at radius one. -/
theorem hasDerivAt_euler_radialFactor_one {a p α : ℝ} (ha : 0 < a) :
    HasDerivAt (euler (radialFactor a p α))
      (((α - p) ^ 2 - 2 * p / a) * a ^ (-p)) 1 := by
  have hprod := (hasDerivAt_radialFactor_one (p := p) (α := α) ha).mul
    (hasDerivAt_radialLogMoment_one (p := p) (α := α) ha)
  have hneighborhood :
      euler (radialFactor a p α) =ᶠ[𝓝 (1 : ℝ)]
        fun r => radialFactor a p α r * radialLogMoment a p α r := by
    have hr : ∀ᶠ r : ℝ in 𝓝 1, 0 < r :=
      eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)
    have hd : ∀ᶠ r : ℝ in 𝓝 1, 0 < radialDenominator a r :=
      (hasDerivAt_radialDenominator a 1).continuousAt.eventually
        (eventually_gt_nhds (by simpa using ha))
    filter_upwards [hr, hd] with r hr hd using euler_radialFactor hr hd
  convert hprod.congr_of_eventuallyEq hneighborhood using 1
  rw [radialLogMoment_one ha, radialFactor_one]
  ring

theorem euler_radialFactor_one {a p α : ℝ} (ha : 0 < a) :
    euler (radialFactor a p α) 1 = (α - p) * a ^ (-p) := by
  simp [euler, (hasDerivAt_radialFactor_one ha).deriv]

theorem euler_twice_radialFactor_one {a p α : ℝ} (ha : 0 < a) :
    euler (euler (radialFactor a p α)) 1 =
      (((α - p) ^ 2 - 2 * p / a) * a ^ (-p)) := by
  simp [euler, (hasDerivAt_euler_radialFactor_one ha).deriv]

/-! ## The two endpoint differential operators -/

/-- Partial Euler differentiation in the first coordinate. -/
def leftEuler (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * deriv (fun s => f s y) x

/-- Partial Euler differentiation in the second coordinate. -/
def rightEuler (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  y * deriv (fun s => f x s) y

/-- The shifted Euler operator `x ∂ₓ f + q f` in the first coordinate. -/
def leftShift (q : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  leftEuler f x y + q * f x y

/-- The shifted Euler operator `y ∂_y f + q f` in the second coordinate. -/
def rightShift (q : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  rightEuler f x y + q * f x y

/-- The factor `D₁ + D₂ + q` in the spectral multiplier. -/
def mixedShift (q : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  leftEuler f x y + rightEuler f x y + q * f x y

theorem euler_const_mul (c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    euler (fun x => c * f x) r = c * euler f r := by
  simp only [euler, deriv_const_mul_field]
  ring

theorem leftEuler_product (F G : ℝ → ℝ) (x y : ℝ) :
    leftEuler (fun x y => F x * G y) x y = euler F x * G y := by
  simp only [leftEuler, euler, deriv_mul_const_field]
  ring

theorem rightEuler_product (F G : ℝ → ℝ) (x y : ℝ) :
    rightEuler (fun x y => F x * G y) x y = F x * euler G y := by
  simp only [rightEuler, euler, deriv_const_mul_field]
  ring

theorem mixedShift_product (q : ℝ) (F G : ℝ → ℝ) (x y : ℝ) :
    mixedShift q (fun x y => F x * G y) x y =
      euler F x * G y + F x * euler G y + q * (F x * G y) := by
  simp only [mixedShift, leftEuler_product, rightEuler_product]

theorem rightShift_product (q : ℝ) (F G : ℝ → ℝ) :
    rightShift q (fun x y => F x * G y) =
      fun x y => F x * (euler G y + q * G y) := by
  funext x y
  simp only [rightShift, rightEuler_product]
  ring

/-- The manuscript's first endpoint reduction, with actual partial Euler
derivatives.  The identity even holds for arbitrary `ψ`: only its displayed
first derivative at `y` is used, and all differentiations needed to establish
the identity itself occur in the smooth endpoint coordinate. -/
theorem left_endpoint_identity {a p : ℝ} (ha : 0 < a)
    (ψ : ℝ → ℝ) (y : ℝ) :
    leftShift (2 * p - 1)
      (mixedShift (2 * p - 1) (fun x y => radialFactor a p 1 x * ψ y)) 1 y =
      a ^ (-p) * p * (euler ψ y + (p - 2 / a) * ψ y) := by
  have hf := hasDerivAt_radialFactor_one (p := p) (α := 1) ha
  have hdf := hasDerivAt_euler_radialFactor_one (p := p) (α := 1) ha
  have hinner : HasDerivAt
      (fun x => mixedShift (2 * p - 1)
        (fun x y => radialFactor a p 1 x * ψ y) x y)
      ((((1 - p) ^ 2 - 2 * p / a) * a ^ (-p)) * ψ y +
        ((1 - p) * a ^ (-p)) * euler ψ y +
        (2 * p - 1) * (((1 - p) * a ^ (-p)) * ψ y)) 1 := by
    convert ((hdf.mul_const (ψ y)).add (hf.mul_const (euler ψ y))).add
      ((hf.mul_const (ψ y)).const_mul (2 * p - 1)) using 1
    funext x
    exact mixedShift_product (2 * p - 1) (radialFactor a p 1) ψ x y
  unfold leftShift leftEuler
  rw [hinner.deriv]
  simp only [one_mul, mixedShift_product,
    euler_radialFactor_one ha, radialFactor_one]
  field_simp; ring

/-- The opposite endpoint reduction, in the order in which the two rightmost
factors occur in the four-factor operator. -/
theorem right_endpoint_identity {c p : ℝ} (hc : 0 < c)
    (ψ : ℝ → ℝ) (x : ℝ) :
    mixedShift (2 * p - 1)
      (rightShift (2 * p - 1) (fun x y => ψ x * radialFactor c p 1 y)) x 1 =
      c ^ (-p) * p * (euler ψ x + (p - 2 / c) * ψ x) := by
  have hf := hasDerivAt_radialFactor_one (p := p) (α := 1) hc
  have hdf := hasDerivAt_euler_radialFactor_one (p := p) (α := 1) hc
  have hsum := hdf.add (hf.const_mul (2 * p - 1))
  have hs : euler (fun y => euler (radialFactor c p 1) y +
      (2 * p - 1) * radialFactor c p 1 y) 1 =
      (((1 - p) ^ 2 - 2 * p / c) * c ^ (-p)) +
        (2 * p - 1) * ((1 - p) * c ^ (-p)) := by
    convert hsum.deriv using 1
    simp only [euler, one_mul]
    rfl
  rw [rightShift_product, mixedShift_product, hs]
  simp only [euler_radialFactor_one hc, radialFactor_one]
  field_simp; ring

/-! ## The complete three-edge, four-operator scalar identity -/

/-- The grade-four scalar radial factor before differentiation. -/
def threeEdgeFactor (a b c p x y z : ℝ) : ℝ :=
  radialFactor a p 1 x * radialFactor b p 0 y * radialFactor c p 1 z

/-- Expanding the separated factors displays the numerator `ρ₁ρ₃`
and the three original real-power denominators. -/
theorem threeEdgeFactor_eq (a b c p x y z : ℝ) :
    threeEdgeFactor a b c p x y z = x * z *
      ((1 - (2 - a) * x + x ^ 2) ^ (-p) *
       (1 - (2 - b) * y + y ^ 2) ^ (-p) *
       (1 - (2 - c) * z + z ^ 2) ^ (-p)) := by
  simp only [threeEdgeFactor, radialFactor, Real.rpow_one, Real.rpow_zero,
    one_mul, radialDenominator_eq]
  ring

/-- Literal composition of the four partial Euler factors
`(D₁+q)(D₁+D₂+q)(D₂+D₃+q)(D₃+q)`, in that order.  The inner
two-coordinate operators act in coordinates two and three; the outer two
act in coordinates one and two with the third coordinate fixed. -/
def fourOperator (q : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  leftShift q (mixedShift q
    (fun u v => mixedShift q (rightShift q (f u)) v z)) x y

/-- The middle function after evaluating the two rightmost operators at
the third radius equal to one. -/
def reducedMiddle (b c p y : ℝ) : ℝ :=
  c ^ (-p) * p *
    (euler (radialFactor b p 0) y + (p - 2 / c) * radialFactor b p 0 y)

theorem right_endpoint_threeEdge {a b c p : ℝ} (hc : 0 < c) :
    (fun x y => mixedShift (2 * p - 1)
      (rightShift (2 * p - 1) (threeEdgeFactor a b c p x)) y 1) =
      fun x y => radialFactor a p 1 x * reducedMiddle b c p y := by
  funext x y
  unfold threeEdgeFactor
  rw [right_endpoint_identity hc, euler_const_mul]
  unfold reducedMiddle
  ring

theorem hasDerivAt_reducedMiddle_one {b c p : ℝ} (hb : 0 < b) :
    HasDerivAt (reducedMiddle b c p)
      (c ^ (-p) * p *
        ((p ^ 2 - 2 * p / b) * b ^ (-p) +
          (p - 2 / c) * (-p * b ^ (-p)))) 1 := by
  have hf := hasDerivAt_radialFactor_one (p := p) (α := 0) hb
  have hdf := hasDerivAt_euler_radialFactor_one (p := p) (α := 0) hb
  convert (hdf.add (hf.const_mul (p - 2 / c))).const_mul (c ^ (-p) * p) using 1
  · rfl
  · ring

theorem reducedMiddle_one {b c p : ℝ} (hb : 0 < b) :
    reducedMiddle b c p 1 =
      c ^ (-p) * p * (-p * b ^ (-p) + (p - 2 / c) * b ^ (-p)) := by
  simp only [reducedMiddle, euler_radialFactor_one hb, radialFactor_one, zero_sub]

theorem euler_reducedMiddle_one {b c p : ℝ} (hb : 0 < b) :
    euler (reducedMiddle b c p) 1 =
      c ^ (-p) * p *
        ((p ^ 2 - 2 * p / b) * b ^ (-p) +
          (p - 2 / c) * (-p * b ^ (-p))) := by
  simp [euler, (hasDerivAt_reducedMiddle_one hb).deriv]

/-- The complete scalar coefficient calculation using actual derivatives.
All four differential factors are applied to the real-power kernel before
the radii are set equal to one. -/
theorem three_edge_four_operator_identity {a b c p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    fourOperator (2 * p - 1) (threeEdgeFactor a b c p) 1 1 1 =
      p ^ 2 * (4 / (a * c) - 2 * p / b) * (a * b * c) ^ (-p) := by
  unfold fourOperator
  rw [right_endpoint_threeEdge hc, left_endpoint_identity ha,
    euler_reducedMiddle_one hb, reducedMiddle_one hb]
  rw [Real.mul_rpow (mul_pos ha hb).le hc.le, Real.mul_rpow ha.le hb.le]
  field_simp; ring

/-- The same result in the manuscript's dimension parameter, including
nonintegral half-dimension: this proves its displayed `Q_m(a,b,c)` formula. -/
theorem three_edge_four_operator_dimension {a b c m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    fourOperator (m - 1) (threeEdgeFactor a b c (m / 2)) 1 1 1 =
      m ^ 2 / 4 * (4 / (a * c) - m / b) / (a * b * c) ^ (m / 2) := by
  have hq : m - 1 = 2 * (m / 2) - 1 := by ring
  rw [hq, three_edge_four_operator_identity ha hb hc,
    Real.rpow_neg (mul_pos (mul_pos ha hb) hc).le]
  ring

end ClassicalAnalysis.SzegoDiagonals.EndpointDifferentiation
