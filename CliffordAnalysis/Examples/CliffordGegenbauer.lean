/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality

/-!
# The Clifford–Gegenbauer ball pairing on the line

On `ℝ¹` the unit ball is `[−1, 1]` and the ball pairing of constants is the one-variable integral
`∫_{−1}^{1} (1 − t²)^α dt`.  Two independent computations of it must agree:

* the polar route of `Ball/CliffordGegenbauerOrthogonality.lean`, `gegenbauerInner_one_one` at
  `n = 1`: the area `σ(S⁰) = 2` times the Beta factor `(1/2) B(1/2, α + 1)` from `t = r²`, giving
  `√π Γ(α + 1) / Γ(α + 3/2)`;
* the one-variable route of `ClassicalAnalysis/Gegenbauer/Orthogonality.lean`, `integral_gegenbauerWeight`
  at `μ = α + 1/2`: the Beta integral by `t = 2s − 1` and Legendre's duplication formula, giving
  `√π Γ(μ + 1/2) / Γ(μ + 1)`.

`gegenbauerInner_one_one_dim_one` reads the pairing on `ℝ¹` as the interval integral, and
`gegenbauerInner_one_one_check` is the agreement: a wrong constant in either route breaks it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

namespace Examples

/-- On `ℝ¹`, `|x| = |x₀|`. -/
theorem euclideanNorm_const (t : ℝ) : euclideanNorm (fun _ : Fin 1 => t) = |t| := by
  rw [euclideanNorm, euclideanNormSq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

/-- The ball integral of the weight on `ℝ¹` is `∫_{−1}^{1} (1 − t²)^α dt`. -/
theorem integral_ballWeight_dim_one (α : ℝ) :
    ∫ x : EuclideanPoint 1, ballWeight α (euclideanNorm x) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
    (fun x : EuclideanPoint 1 => ballWeight α (euclideanNorm x))
  refine Eq.trans h.symm ?_
  have hx : ∀ t : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := fun t => rfl
  simp only [hx, euclideanNorm_const]
  have hind : (fun t : ℝ => ballWeight α |t|) =
      (Icc (-1 : ℝ) 1).indicator (fun t => (1 - t ^ 2) ^ α) := by
    funext t
    by_cases ht : |t| ≤ 1
    · rw [ballWeight_of_le ht, sq_abs, indicator_of_mem (show t ∈ Icc (-1 : ℝ) 1 from abs_le.1 ht)]
    · rw [ballWeight_of_lt (not_le.1 ht), indicator_of_notMem]
      exact fun h => ht (abs_le.2 h)
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-- **The pairing of constants on `ℝ¹`** is the one-variable integral:
`⟨1, 1⟩_α = ∫_{−1}^{1} (1 − t²)^α dt · 1`. -/
theorem gegenbauerInner_one_one_dim_one (α : ℝ) :
    gegenbauerInner α (CliffordPolynomial.ofClifford 1)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 1)) =
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α) • (1 : EuclideanCliffordAlgebra 1) := by
  rw [gegenbauerInner_eq, ← integral_ballWeight_dim_one]
  have hterm : ballTerm α (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 1))
      (CliffordPolynomial.ofClifford 1) =
      fun x => ballWeight α (euclideanNorm x) • euclideanCliffordCoordinateEquiv 1 1 := by
    funext x
    simp [ballTerm, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, cliffordConj_one]
  rw [hterm, integral_smul_const, ← map_smul, LinearEquiv.symm_apply_apply]

/-- **The check**: for `α > −1`, the polar route (`gegenbauerInner_one_one` at `n = 1`) and the
one-variable route (`integral_gegenbauerWeight` at `μ = α + 1/2`) give the same
`∫_{−1}^{1} (1 − t²)^α dt = √π Γ(α + 1) / Γ(α + 3/2)`. -/
theorem gegenbauerInner_one_one_check {α : ℝ} (hα : -1 < α) :
    Real.sqrt Real.pi ^ 1 * Real.Gamma (α + 1) / Real.Gamma ((1 : ℕ) / 2 + α + 1) =
      Real.sqrt Real.pi * Real.Gamma ((α + 1 / 2) + 1 / 2) / Real.Gamma ((α + 1 / 2) + 1) := by
  have hpolar := gegenbauerInner_one_one (n := 1) (by norm_num) hα
  rw [gegenbauerInner_one_one_dim_one] at hpolar
  have hone : (1 : EuclideanCliffordAlgebra 1) ≠ 0 := one_ne_zero
  have hc := smul_left_injective ℝ hone hpolar
  have hw := integral_gegenbauerWeight (μ := α + 1 / 2) (by linarith)
  rw [show α + 1 / 2 - 1 / 2 = α by ring] at hw
  rw [← hc, hw]

end Examples

end CliffordAnalysis
