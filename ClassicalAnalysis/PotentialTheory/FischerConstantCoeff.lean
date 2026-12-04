/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.HermitianFischer
public import ClassicalAnalysis.PolynomialFischer.FischerInner

/-!
# The Fischer inner product as a differential operator evaluated at the origin

[BDeSS09b, §2.2] (p. 8) defines the Fischer inner product by `⟨P, Q⟩ = P†(∂ₓ) Q |_{x=0}`.  For
real polynomials this is `fischerInner_eq_constantCoeff_polyDiffOperator`:
`⟨p, q⟩ = (p(∂) q)(0)`, the constant coefficient of `p(∂) q`, from the adjunction
`⟨q r, h⟩ = ⟨r, q*(∂) h⟩` (`hermFischer_mul_left_eq_polyDiffOperator`) at `r = 1`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {n : ℕ}

/-- `⟨1, q⟩ = q(0)`. -/
theorem fischerInner_one_left (q : MvPolynomial (Fin n) ℝ) :
    fischerInner (1 : MvPolynomial (Fin n) ℝ) q = constantCoeff q := by
  rw [fischerInner, MvPolynomial.support_one]
  simp [fischerWeight, MvPolynomial.coeff_one, constantCoeff_eq]

/-- **The Fischer inner product is `p(∂) q` at the origin**: `⟨p, q⟩ = (p(∂) q)(0)`. -/
theorem fischerInner_eq_constantCoeff_polyDiffOperator (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner p q = constantCoeff (polyDiffOperator p q) := by
  have h := hermFischer_mul_left_eq_polyDiffOperator p 1 q
  rw [mul_one, hermFischer_eq_bilinFischer, hermFischer_eq_bilinFischer,
    ← fischerInner_eq_bilinFischer, ← fischerInner_eq_bilinFischer, fischerInner_one_left] at h
  have hp : map (starRingEnd ℝ) p = p := by
    rw [show starRingEnd ℝ = RingHom.id ℝ from RingHom.ext fun _ => rfl, map_id]
  rw [h, hp]
