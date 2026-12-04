/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.BoundaryPairingVariation

@[expose] public section

/-!
# The Euler degree multiplier in the actual boundary variation

This module extracts the homogeneous-Euler specialization of the already
proved first variation of genuine moving-boundary Hilbert pairings.

If two fixed smooth Clifford tests are radial Euler eigenfunctions of
degrees α and β on the round sphere, their first variation has multiplier
α + β + m - 1. This is the scalar matrix-element multiplier of the
Eulerian operator N T_i + T_i N + (m - 1) T_i.

No projection onto Hardy traces, extension of Eulerian kernel jets, or
identification of the fourth variation with the cap chain is assumed here.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianPairing

open ExistingLocalizedFamilies ExistingBoundaryPairingVariation
open ExistingSmoothSurfaceVariation ReproducingDifferentiation ExistingRadialFamily

/-- The genuine real boundary pairing of two smooth fixed tests has
the expected sum-of-Euler-degrees multiplier when both tests satisfy
the radial Euler identities on the sphere. -/
theorem radialEigen_boundaryRealPairing_first_variation
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m)
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (α β : ℝ)
    (huEuler : ∀ θ : unitSphere m,
      fderiv ℝ (fun x => cliffordEuclideanCoord m (u x)) θ.1 θ.1 =
        α • cliffordEuclideanCoord m (u θ.1))
    (hvEuler : ∀ θ : unitSphere m,
      fderiv ℝ (fun x => cliffordEuclideanCoord m (v x)) θ.1 θ.1 =
        β • cliffordEuclideanCoord m (v θ.1))
    (i : Fin 4) :
    directionalDerivative (coordinateDirection i)
      (boundaryRealPairing m hm k u v) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        ((α + β + ((m - 1 : ℕ) : ℝ)) *
          ⟪cliffordEuclideanCoord m (u θ.1),
            cliffordEuclideanCoord m (v θ.1)⟫_ℝ)
        ∂sphereMeasure m := by
  rw [boundaryRealPairing_first_variation m hm k hu hv i]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [huEuler θ, hvEuler θ]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Homogeneity along positive radial rays yields the actual
Fréchet derivative in the radial direction for Clifford-coordinate
maps on the ambient Euclidean space. This is the genuine differential
statement, not a formal replacement of the unbounded degree operator. -/
theorem radialDerivative_of_positive_homogeneity (m : ℕ)
    (g : Ambient m → EuclideanSpace ℝ (Finset (Fin m)))
    (x : Ambient m) (α : ℝ)
    (hg : DifferentiableAt ℝ g x)
    (hhom : ∀ t : ℝ, 0 < t → g (t • x) = t ^ α • g x) :
    fderiv ℝ g x x = α • g x := by
  have hcomp : HasDerivAt (fun t : ℝ => g (t • x))
      (fderiv ℝ g x x) 1 :=
    DifferentiableAt.hasDerivAt_comp_smul_one hg
  have hpow : HasDerivAt (fun t : ℝ => t ^ α • g x)
      ((α * 1 ^ (α - 1)) • g x) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).smul_const (g x)
  have heq : (fun t : ℝ => g (t • x)) =ᶠ[𝓝 1]
      (fun t : ℝ => t ^ α • g x) :=
    by
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      exact hhom t ht
  have hder := hcomp.unique (hpow.congr_of_eventuallyEq heq)
  simpa using hder

/-- The same Euler-degree matrix-element formula in the *actual*
Fréchet directional-derivative convention used by the reproducing-kernel
recurrence. Smoothness of the genuine boundary pairing justifies
conversion from the affine-line derivative. -/
theorem radialEigen_boundaryRealPairing_direction
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m)
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (α β : ℝ)
    (huEuler : ∀ θ : unitSphere m,
      fderiv ℝ (fun x => cliffordEuclideanCoord m (u x)) θ.1 θ.1 =
        α • cliffordEuclideanCoord m (u θ.1))
    (hvEuler : ∀ θ : unitSphere m,
      fderiv ℝ (fun x => cliffordEuclideanCoord m (v x)) θ.1 θ.1 =
        β • cliffordEuclideanCoord m (v θ.1))
    (i : Fin 4) :
    direction (coordinateDirection i)
      (boundaryRealPairing m hm k u v) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        ((α + β + ((m - 1 : ℕ) : ℝ)) *
          ⟪cliffordEuclideanCoord m (u θ.1),
            cliffordEuclideanCoord m (v θ.1)⟫_ℝ)
        ∂sphereMeasure m := by
  have hU := surfaceNeighborhood_isOpen m hm k
  have ht := zero_mem_surfaceNeighborhood m hm k
  have hd : DifferentiableAt ℝ (boundaryRealPairing m hm k u v) 0 :=
    ((smooth_boundaryRealPairing m hm k hu hv).differentiableOn (by simp)
      0 ht).differentiableAt (hU.mem_nhds ht)
  exact (directionalDerivative_eq_direction hd (coordinateDirection i)).symm.trans
    (radialEigen_boundaryRealPairing_first_variation m hm k
      u v hu hv α β huEuler hvEuler i)

/-- Actual fixed-test boundary pairings of positively homogeneous smooth
Clifford functions have the Euler-degree first-variation multiplier.
The radial eigenfunction assumptions are *derived* from homogeneity,
not added as unproved hypotheses. -/
theorem homogeneous_boundaryRealPairing_direction
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m)
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (α β : ℝ)
    (huHom : ∀ θ : unitSphere m, ∀ t : ℝ, 0 < t →
      cliffordEuclideanCoord m (u (t • θ.1)) =
        t ^ α • cliffordEuclideanCoord m (u θ.1))
    (hvHom : ∀ θ : unitSphere m, ∀ t : ℝ, 0 < t →
      cliffordEuclideanCoord m (v (t • θ.1)) =
        t ^ β • cliffordEuclideanCoord m (v θ.1))
    (i : Fin 4) :
    direction (coordinateDirection i)
      (boundaryRealPairing m hm k u v) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        ((α + β + ((m - 1 : ℕ) : ℝ)) *
          ⟪cliffordEuclideanCoord m (u θ.1),
            cliffordEuclideanCoord m (v θ.1)⟫_ℝ)
        ∂sphereMeasure m := by
  refine radialEigen_boundaryRealPairing_direction m hm k u v hu hv α β ?_ ?_ i
  · intro θ
    apply radialDerivative_of_positive_homogeneity m
      (fun x => cliffordEuclideanCoord m (u x)) θ.1 α
    · exact (hu.differentiable (by simp)) θ.1
    · exact huHom θ
  · intro θ
    apply radialDerivative_of_positive_homogeneity m
      (fun x => cliffordEuclideanCoord m (v x)) θ.1 β
    · exact (hv.differentiable (by simp)) θ.1
    · exact hvHom θ

/-- Distinct higher mixed variations of an actual fixed-test
boundary pairing vanish in precisely the iterated Fréchet derivative
convention required by the fourth-order reproducing recurrence.
The corresponding affine-line statement was already proved from
disjoint support of the concrete radial profiles. -/
theorem boundaryRealPairing_distinct_iterDirection_zero
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m)
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    iterDirection coordinateDirection is (boundaryRealPairing m hm k u v) 0 = 0 := by
  have hU := surfaceNeighborhood_isOpen m hm k
  have ht := zero_mem_surfaceNeighborhood m hm k
  have hEq := mixedDirectional_eq_iterDirection hU
    (smooth_boundaryRealPairing m hm k hu hv) coordinateDirection is ht
  have hz := boundaryRealPairing_distinct_mixed_variations_vanish
    m hm k hu hv is hnd hlen
  exact hEq.symm.trans hz

/-- For any two constant Clifford tests, the normalized radial cap
has first pairing variation equal to (m-1) times their coefficient
inner product. The result does not depend on the cap width or its
center, only on its actual proved normalization. -/
theorem constant_boundaryRealPairing_first_variation_normalized
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : EuclideanCliffordAlgebra m) (i : Fin 4) :
    directionalDerivative (coordinateDirection i)
      (boundaryRealPairing m hm k (fun _ => u) (fun _ => v)) 0 =
      ((m - 1 : ℕ) : ℝ) *
        ⟪cliffordEuclideanCoord m u, cliffordEuclideanCoord m v⟫_ℝ := by
  have hu : ContDiff ℝ ∞
      (fun _ : Ambient m => cliffordEuclideanCoord m u) := contDiff_const
  have hv : ContDiff ℝ ∞
      (fun _ : Ambient m => cliffordEuclideanCoord m v) := contDiff_const
  have h := radialEigen_boundaryRealPairing_first_variation m hm k
    (fun _ => u) (fun _ => v) hu hv 0 0
    (by intro θ; simp)
    (by intro θ; simp) i
  have h0 : directionalDerivative (coordinateDirection i)
      (boundaryRealPairing m hm k (fun _ => u) (fun _ => v)) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (((m - 1 : ℕ) : ℝ) *
          ⟪cliffordEuclideanCoord m u, cliffordEuclideanCoord m v⟫_ℝ)
        ∂sphereMeasure m := by
    simpa only [zero_add] using h
  calc
    _ = ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (((m - 1 : ℕ) : ℝ) *
          ⟪cliffordEuclideanCoord m u, cliffordEuclideanCoord m v⟫_ℝ)
        ∂sphereMeasure m := h0
    _ = _ := by
      rw [integral_mul_const, profiles_integral_one m hm k i]
      simp

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianPairing
