/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.RadialFamily
public import ClassicalAnalysis.SzegoDiagonals.Geometry.ShapeBridge

@[expose] public section

/-!
# Actual unit-ball Szegő data for the deformation argument

These lemmas identify the zeroth-order kernel in the existing hypersurface
library.  They use its actual Cauchy representative, Hardy projection, and
Clifford-valued pairing; they do not assume a shape-derivative identity.

Parameter differentiability of the transported projection and the fourth
variation remain separate analytic obligations.

Clifford-free, the boundary and the normal of the unit ball:
`ClassicalAnalysis/SzegoDiagonals/Geometry/ShapeBridge.lean`.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingShapeBridge

open ClassicalAnalysis.SzegoDiagonals.ExistingShapeBridge

theorem zero_mem_unitBall_domainInner (m : ℕ) :
    (0 : EuclideanPoint m) ∈ domainInner (unitBallDomain m) := by
  simp [domainInner, SmoothDomain.inner, unitBallDomain, unitBallDefining]

/-- The actual unit-ball Cauchy evaluation representative at the origin is
the scalar constant `σ⁻¹` on the boundary. -/
theorem cauchyKernelFun_unitBall_zero {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin (n + 1))}
    (hζ : ζ ∈ (unitBallDomain (n + 1)).boundary) :
    cauchyKernelFun (unitBallDomain (n + 1)) 0 ζ =
      ((sphereMeasure (n + 1)).real univ)⁻¹ •
        (1 : EuclideanCliffordAlgebra (n + 1)) := by
  have hnorm := norm_eq_one_of_mem_unitBall_boundary hζ
  rw [cauchyKernelFun_eq_normal_mul, sub_zero, fundamentalSolution_eq_smul_ι,
    cliffordNormal, unitBall_normal_eq hζ, mul_smul_comm,
    ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, hnorm]
  simp

theorem cauchyKernelL2_unitBall_zero (n : ℕ) :
    cauchyKernelL2 (unitBallDomain (n + 1)) 0 =
      ((sphereMeasure (n + 1)).real univ)⁻¹ •
        boundaryL2 (unitBallDomain (n + 1)) (fun _ => 1) := by
  rw [cauchyKernelL2]
  calc
    boundaryL2 (unitBallDomain (n + 1))
        (cauchyKernelFun (unitBallDomain (n + 1)) 0) =
        boundaryL2 (unitBallDomain (n + 1))
          (fun _ => ((sphereMeasure (n + 1)).real univ)⁻¹ •
            (1 : EuclideanCliffordAlgebra (n + 1))) :=
      boundaryL2_congr fun _ hζ => cauchyKernelFun_unitBall_zero hζ
    _ = _ := boundaryL2_smul _
      (memLp_of_mem_lipschitzSubmodule one_mem_lipschitzSubmodule)

/-- Projection does not change the constant unit-ball evaluation representative. -/
theorem szegoKernelL2_unitBall_zero (n : ℕ) (hn : 2 ≤ n + 1) :
    szegoKernelL2 (unitBallDomain (n + 1)) hn 0 =
      ((sphereMeasure (n + 1)).real univ)⁻¹ •
        boundaryL2 (unitBallDomain (n + 1)) (fun _ => 1) := by
  rw [szegoKernelL2, cauchyKernelL2_unitBall_zero, map_smul,
    P_of_mem_hardyPlusBoundary hn (one_mem_hardyPlusBoundary hn)]

theorem cliffordInnerL2_smul_right {m : ℕ} {D : SmoothDomain m}
    (c : ℝ) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f (c • g) = c • cliffordInnerL2 D f g := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  ext T
  rw [map_smul, Pi.smul_apply, coord_cliffordInnerL2, coord_cliffordInnerL2,
    inner_smul_right]
  rfl

/-- The actual hypersurface Szegő kernel of the unit ball satisfies
`S(0,0) = σ⁻¹`.  This is the base value used by the variation recurrence. -/
theorem hypersurfaceSzegoKernel_unitBall_zero (n : ℕ) (hn : 2 ≤ n + 1) :
    hypersurfaceSzegoKernel (unitBallDomain (n + 1)) hn 0 0 =
      algebraMap ℝ (EuclideanCliffordAlgebra (n + 1))
        (((sphereMeasure (n + 1)).real univ)⁻¹) := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2]
  conv_lhs => rhs; rw [szegoKernelL2_unitBall_zero]
  rw [cliffordInnerL2_smul_right,
    cliffordInnerL2_szegoKernelL2_one hn (zero_mem_unitBall_domainInner (n + 1)),
    Algebra.algebraMap_eq_smul_one]

/-- The concrete radial family has the required scalar zeroth-order kernel. -/
theorem hypersurfaceSzegoKernel_radialDomain_zero (n : ℕ) (hn : 2 ≤ n + 1)
    (v : Fin 4 → unitSphere (n + 1)) (k : ℕ) :
    hypersurfaceSzegoKernel (ExistingRadialFamily.radialDomain v k 0) hn 0 0 =
      algebraMap ℝ (EuclideanCliffordAlgebra (n + 1))
        (((sphereMeasure (n + 1)).real univ)⁻¹) := by
  rw [ExistingRadialFamily.radialDomain_zero, hypersurfaceSzegoKernel_unitBall_zero]

end CliffordAnalysis.SzegoDiagonals.ExistingShapeBridge
