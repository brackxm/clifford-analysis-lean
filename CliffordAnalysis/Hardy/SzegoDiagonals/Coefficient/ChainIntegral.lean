/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.ChainCoefficient
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.CapIntegral
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.RadialFamily

@[expose] public section

/-!
# The concrete cap integral is an integral of explicit differentiated chains

The actual normalized cap measures concentrate on pairwise distinct sphere
points at every width used by the manuscript family. This allows the proved
pointwise Clifford-chain calculation to be integrated against precisely
those measures. There are no smoothness, convergence or integrability
assumptions in the resulting equality.

This does not identify the chain integral with a shape derivative of the
actual Szegő kernel. That operator/shape representation remains separate.
-/

noncomputable section

open ClassicalAnalysis.SzegoDiagonals

open ClassicalAnalysis

namespace CliffordAnalysis.SzegoDiagonals.ExistingChainIntegral

open MeasureTheory CliffordAnalysis ExistingCenters ExistingRadialFamily
open ExistingCapIntegral ExistingChainCoefficient FiniteCoefficient

variable {m : ℕ}

/-- The actual four cap marginals assign full measure to configurations with
distinct points. The cap radius bound is uniform over all chosen widths. -/
theorem ae_capMeasures_injective (v : Fin 4 → unitSphere m) (k : ℕ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)) :
    ∀ᵐ u ∂Measure.pi (capMeasures v k), Function.Injective u := by
  have : ∀ j, IsProbabilityMeasure (capMeasures v k j) :=
    capMeasures_isProbabilityMeasure v k
  have hcoord : ∀ j, ∀ᵐ u ∂Measure.pi (capMeasures v k),
      dist (u j) (v j) ≤ 2 * capWidth k := fun j =>
    (Measure.tendsto_eval_ae_ae (μ := capMeasures v k) (i := j)).eventually
      (ae_capMeasures_dist_le v k j)
  filter_upwards [Filter.eventually_all.mpr hcoord] with u hu
  intro i j hij
  by_contra hne
  have hlow := hsep i j hne
  have hi := hu i
  have hj := hu j
  rw [← hij] at hj
  have htri := dist_triangle (v i) (u i) (v j)
  rw [dist_comm (v i) (u i)] at htri
  have hwidth := capWidth_le k
  linarith

theorem ae_manuscript_caps_injective (hm : 4 ≤ m) (k : ℕ) :
    ∀ᵐ u ∂Measure.pi (capMeasures (sphereInDimension m hm) k),
      Function.Injective u :=
  ae_capMeasures_injective (sphereInDimension m hm) k
    (fun _ _ hij => sphereInDimension_separation m hm hij)

/-- Integral of the sum of all 24 literal differentiated explicit Clifford
Abel chains, with exactly the cap marginals defining `localizedCapIntegral`. -/
def localizedChainIntegral (hm : 4 ≤ m) (σ : ℝ) (k : ℕ) : ℝ :=
  ∫ u, (orders.map
      (orderedChainCoefficient hm σ (ExistingCenters.configuration u))).sum
    ∂Measure.pi (capMeasures (sphereInDimension m hm) k)

/-- Exact equality for each cap width, with all geometry and measure
hypotheses discharged using the concrete manuscript centers and caps. -/
theorem localizedChainIntegral_eq_capIntegral (hm : 4 ≤ m) (σ : ℝ) (k : ℕ) :
    localizedChainIntegral hm σ k =
      localizedCapIntegral hm σ (sphereInDimension m hm) k := by
  unfold localizedChainIntegral localizedCapIntegral capIntegral ExistingCapIntegral.sphereIntegrand
  apply integral_congr_ae
  filter_upwards [ae_manuscript_caps_injective hm k] with u hu
  exact sum_orderedChainCoefficient_sphere hm σ u hu

end CliffordAnalysis.SzegoDiagonals.ExistingChainIntegral
