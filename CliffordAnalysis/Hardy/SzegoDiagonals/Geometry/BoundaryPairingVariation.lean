/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialNormal
public import CliffordAnalysis.Hardy.SzegoDiagonals.Analysis.WeightedL2

@[expose] public section

/-!
# Actual boundary-L² pairings under the radial variations

The arbitrary-smooth-test surface formula is applied to the released
`boundaryL2` classes and their real Hilbert pairing.  Square integrability
on every constructed boundary is proved from continuity and compactness.
The functions in these theorems are fixed ambient functions, not yet the
parameter-dependent Szegő kernel.
-/

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingBoundaryPairingVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSurfaceVariation
open ExistingSmoothSurfaceVariation

theorem memLp_boundary_of_continuous_coordinates {m : ℕ} (D : SmoothDomain m)
    {u : Ambient m → EuclideanCliffordAlgebra m}
    (hu : Continuous (fun x => cliffordEuclideanCoord m (u x))) :
    MemLp (fun x => cliffordEuclideanCoord m (u x)) 2 D.surfaceMeasure := by
  obtain ⟨C, hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C
    (D.ae_mem_boundary.mono fun x hx => hC x hx)

end CliffordAnalysis.SzegoDiagonals.ExistingBoundaryPairingVariation

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingBoundaryPairingVariation ExistingSmoothSurfaceVariation

/-- The real `L²` pairing of the boundary traces of `u` and `v` on the perturbed domain at
parameter `t`. -/
def boundaryRealPairing (m : ℕ) (_hm : 4 ≤ m) (Pprof : RadialProfiles m)
    (u v : Ambient m → EuclideanCliffordAlgebra m) (t : Parameters) : ℝ :=
  let D := (Pprof).domain (unitBallDomain m) t
  ⟪boundaryL2 D u, boundaryL2 D v⟫_ℝ

theorem boundaryRealPairing_eq_surfaceIntegral (m : ℕ) (hm : 4 ≤ m) (Pprof : RadialProfiles m)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : Continuous (fun x => cliffordEuclideanCoord m (u x)))
    (hv : Continuous (fun x => cliffordEuclideanCoord m (v x))) :
    boundaryRealPairing m hm Pprof u v =
      surfaceIntegral m hm Pprof
        (fun x => ⟪cliffordEuclideanCoord m (u x), cliffordEuclideanCoord m (v x)⟫_ℝ) := by
  funext t
  unfold boundaryRealPairing surfaceIntegral
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundaryL2_ae_eq (memLp_boundary_of_continuous_coordinates _ hu),
    boundaryL2_ae_eq (memLp_boundary_of_continuous_coordinates _ hv)] with x hux hvx
  rw [hux, hvx]

theorem boundaryRealPairing_eq_scalar_cliffordInnerL2
    (m : ℕ) (hm : 4 ≤ m) (Pprof : RadialProfiles m)
    (u v : Ambient m → EuclideanCliffordAlgebra m) (t : Parameters) :
    boundaryRealPairing m hm Pprof u v t =
      cliffordScalarCoord m
        (cliffordInnerL2 ((Pprof).domain (unitBallDomain m) t)
          (boundaryL2 ((Pprof).domain (unitBallDomain m) t) u)
          (boundaryL2 ((Pprof).domain (unitBallDomain m) t) v)) :=
  (cliffordScalarCoord_cliffordInnerL2 _ _).symm

/-- Smooth dependence of each actual fixed-function boundary-L² pairing.
This does not assert operator-norm smoothness on an extension space. -/
theorem smooth_boundaryRealPairing (m : ℕ) (hm : 4 ≤ m) (Pprof : RadialProfiles m)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x))) :
    ContDiffOn ℝ ∞ (boundaryRealPairing m hm Pprof u v) (surfaceNeighborhood m hm Pprof) := by
  rw [boundaryRealPairing_eq_surfaceIntegral m hm Pprof hu.continuous hv.continuous]
  exact smooth_surfaceIntegral m hm Pprof (hu.inner ℝ hv)

/-- The derivative of the actual Hilbert pairing contains the two radial
derivatives and the surface-area term, for arbitrary smooth Clifford tests. -/
theorem boundaryRealPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (Pprof : RadialProfiles m)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x))) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (boundaryRealPairing m hm Pprof u v) 0 =
      ∫ θ : unitSphere m, (Pprof).bump i θ *
        (⟪fderiv ℝ (fun x => cliffordEuclideanCoord m (u x)) θ.1 θ.1,
            cliffordEuclideanCoord m (v θ.1)⟫_ℝ +
          ⟪cliffordEuclideanCoord m (u θ.1),
            fderiv ℝ (fun x => cliffordEuclideanCoord m (v x)) θ.1 θ.1⟫_ℝ +
          ((m - 1 : ℕ) : ℝ) *
            ⟪cliffordEuclideanCoord m (u θ.1), cliffordEuclideanCoord m (v θ.1)⟫_ℝ)
        ∂sphereMeasure m := by
  rw [boundaryRealPairing_eq_surfaceIntegral m hm Pprof hu.continuous hv.continuous]
  exact surfaceIntegral_inner_first_variation m hm Pprof hu hv i

theorem boundaryRealPairing_distinct_mixed_variations_vanish
    (m : ℕ) (hm : 4 ≤ m) (Pprof : RadialProfiles m) [SeparatedProfileAssumptions Pprof]
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (boundaryRealPairing m hm Pprof u v) 0 = 0 := by
  rw [boundaryRealPairing_eq_surfaceIntegral m hm Pprof hu.continuous hv.continuous]
  exact surfaceIntegral_inner_distinct_mixed_variations_vanish m hm Pprof hu hv is hnd hlen

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingBoundaryPairingVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSurfaceVariation
open ExistingSmoothSurfaceVariation

/-- The real `L²` pairing of the boundary traces of `u` and `v` on the plateau domain at
parameter `t`. -/
def boundaryRealPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m) (t : Parameters) : ℝ :=
  let D := (profiles m hm k).domain (unitBallDomain m) t
  ⟪boundaryL2 D u, boundaryL2 D v⟫_ℝ

theorem boundaryRealPairing_eq_surfaceIntegral (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : Continuous (fun x => cliffordEuclideanCoord m (u x)))
    (hv : Continuous (fun x => cliffordEuclideanCoord m (v x))) :
    boundaryRealPairing m hm k u v =
      surfaceIntegral m hm k
        (fun x => ⟪cliffordEuclideanCoord m (u x), cliffordEuclideanCoord m (v x)⟫_ℝ) :=
  ExistingGeneralRadial.boundaryRealPairing_eq_surfaceIntegral m hm (profiles m hm k) hu hv

theorem boundaryRealPairing_eq_scalar_cliffordInnerL2
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (u v : Ambient m → EuclideanCliffordAlgebra m) (t : Parameters) :
    boundaryRealPairing m hm k u v t =
      cliffordScalarCoord m
        (cliffordInnerL2 ((profiles m hm k).domain (unitBallDomain m) t)
          (boundaryL2 ((profiles m hm k).domain (unitBallDomain m) t) u)
          (boundaryL2 ((profiles m hm k).domain (unitBallDomain m) t) v)) :=
  (cliffordScalarCoord_cliffordInnerL2 _ _).symm

/-- Smooth dependence of each actual fixed-function boundary-L² pairing.
This does not assert operator-norm smoothness on an extension space. -/
theorem smooth_boundaryRealPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x))) :
    ContDiffOn ℝ ∞ (boundaryRealPairing m hm k u v) (surfaceNeighborhood m hm k) :=
  ExistingGeneralRadial.smooth_boundaryRealPairing m hm (profiles m hm k) hu hv

/-- The derivative of the actual Hilbert pairing contains the two radial
derivatives and the surface-area term, for arbitrary smooth Clifford tests. -/
theorem boundaryRealPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x))) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (boundaryRealPairing m hm k u v) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (⟪fderiv ℝ (fun x => cliffordEuclideanCoord m (u x)) θ.1 θ.1,
            cliffordEuclideanCoord m (v θ.1)⟫_ℝ +
          ⟪cliffordEuclideanCoord m (u θ.1),
            fderiv ℝ (fun x => cliffordEuclideanCoord m (v x)) θ.1 θ.1⟫_ℝ +
          ((m - 1 : ℕ) : ℝ) *
            ⟪cliffordEuclideanCoord m (u θ.1), cliffordEuclideanCoord m (v θ.1)⟫_ℝ)
        ∂sphereMeasure m :=
  ExistingGeneralRadial.boundaryRealPairing_first_variation m hm (profiles m hm k) hu hv i

theorem boundaryRealPairing_distinct_mixed_variations_vanish
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → EuclideanCliffordAlgebra m}
    (hu : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (u x)))
    (hv : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord m (v x)))
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (boundaryRealPairing m hm k u v) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.boundaryRealPairing_distinct_mixed_variations_vanish m hm (profiles m hm k) hu hv is hnd hlen

end CliffordAnalysis.SzegoDiagonals.ExistingBoundaryPairingVariation
