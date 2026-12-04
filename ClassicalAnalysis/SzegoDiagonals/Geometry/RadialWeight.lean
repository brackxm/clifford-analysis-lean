/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.LocalizedFamilies
public import ClassicalAnalysis.SzegoDiagonals.Variation.RadialGramDensity

@[expose] public section

/-!
# Radial Gram weights for the concrete normalized caps

The profiles here are exactly those in localizedBumpFamilies, including their
normalization and support bounds.  The elementary first variation and
vanishing of distinct mixed variations are proved for the explicit radial
weight.  Identifying that weight with the pulled-back surface pairing is a
separate geometric statement.
-/

noncomputable section

open Set Filter
open scoped Topology
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialWeight

open ExistingLocalizedFamilies ExistingRadialFamily RadialGramDensity

theorem profile_nonneg (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ (profiles m hm k).bump i x :=
  capProfile_nonneg (ExistingCenters.sphereInDimension m hm i) (capWidth_pos k) x

/-- The tangential gradient `∇f(θ) − ⟨∇f(θ), θ⟩ θ` of `f` at a sphere point. -/
def tangentialGradient {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : unitSphere m) : EuclideanSpace ℝ (Fin m) :=
  gradient f θ - (inner ℝ (gradient f θ) (θ : EuclideanSpace ℝ (Fin m))) • θ.1

theorem tangentialGradient_eq_zero_of_fderiv_eq_zero {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (θ : unitSphere m)
    (hf : fderiv ℝ f θ.1 = 0) : tangentialGradient f θ = 0 := by
  simp [tangentialGradient, gradient, hf]

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialWeight

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight RadialGramDensity

/-- Exactly the two hypotheses needed for distinct mixed surface variations
to vanish. No specific profile formula or discrete width is assumed. -/
class SeparatedProfileAssumptions {m : ℕ} (P : RadialProfiles m) : Prop where
  nonneg : ∀ i x, 0 ≤ P.bump i x
  disjoint : ∀ i j, i ≠ j → Disjoint (Function.support (P.bump i)) (Function.support (P.bump j))

theorem plateauProfiles_separated (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) where
  nonneg := ExistingRadialWeight.profile_nonneg m hm k
  disjoint := fun _ _ hij => ExistingLocalizedFamilies.profiles_disjoint m hm k hij

/-- The radial density `ρ^a √(1 + |∇_T ρ|²/ρ²)` at `θ`, with `ρ = 1 + ∑ᵢ tᵢ φᵢ(θ)`. -/
def profileDensity (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ) (θ : unitSphere m)
    (t : Parameters) : ℝ :=
  density a (fun i => (P).bump i θ)
    (fun i => tangentialGradient ((P).bump i) θ) t

theorem first_variation (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ) (θ : unitSphere m)
    (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (profileDensity m hm P a θ) 0 =
      (a : ℝ) * (P).bump i θ :=
  directionalDerivative_density_zero a _ _ i

theorem distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) [SeparatedProfileAssumptions P] (a : ℕ)
    (θ : unitSphere m) (is : List (Fin 4)) (hnd : is.Nodup)
    (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (profileDensity m hm P a θ) = 0 := by
  obtain ⟨i, hi⟩ := exists_single_active_profile
    (P).bump (SeparatedProfileAssumptions.nonneg (P := P))
    (SeparatedProfileAssumptions.disjoint (P := P)) θ.1
  exact mixedDirectional_density_eq_zero a _ _ i
    (fun j hji => (hi j hji).1)
    (fun j hji => tangentialGradient_eq_zero_of_fderiv_eq_zero θ (hi j hji).2)
    is hnd hlen

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialWeight

open ExistingLocalizedFamilies ExistingRadialFamily RadialGramDensity

/-- The exponent is the sum of the two homogeneous degrees and m - 1
in the intended boundary pairing. -/
def profileDensity (m : ℕ) (hm : 4 ≤ m) (k a : ℕ) (θ : unitSphere m)
    (t : Parameters) : ℝ :=
  density a (fun i => (profiles m hm k).bump i θ)
    (fun i => tangentialGradient ((profiles m hm k).bump i) θ) t

theorem first_variation (m : ℕ) (hm : 4 ≤ m) (k a : ℕ) (θ : unitSphere m)
    (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (profileDensity m hm k a θ) 0 =
      (a : ℝ) * (profiles m hm k).bump i θ :=
  ExistingGeneralRadial.first_variation m hm (ExistingLocalizedFamilies.profiles m hm k) a θ i

theorem distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m) (k a : ℕ)
    (θ : unitSphere m) (is : List (Fin 4)) (hnd : is.Nodup)
    (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (profileDensity m hm k a θ) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.distinct_mixed_variations_vanish m hm (ExistingLocalizedFamilies.profiles m hm k) a θ is hnd hlen

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialWeight
