/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.ChainCoefficient
public import CliffordAnalysis.Spherical.CauchyKernel

@[expose] public section

/-!
# The explicit Abel kernel and the released spherical expansion

This connects the literal Clifford kernel used in the coefficient calculation
to the actual spherical monogenic kernels of the reference library. It is a
pointwise series and integral representation, not a shape-derivative theorem.
-/

noncomputable section

open ClassicalAnalysis CliffordAnalysis MeasureTheory Set

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelKernel

open ExistingChainCoefficient EndpointDifferentiation

theorem abelKernel_eq_norm_formula {m : ℕ} (σ : ℝ) (u v : unitSphere m) (r : ℝ) :
    abelKernel σ (euclideanSpaceEquiv m u) (euclideanSpaceEquiv m v) r =
      ((σ * ‖r • (u : EuclideanSpace ℝ (Fin m)) - v‖ ^ m)⁻¹) •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m u) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m v))) := by
  have hu : euclideanNormSq (euclideanSpaceEquiv m u) = 1 :=
    euclideanNormSq_euclideanSpaceEquiv u
  have hv : euclideanNormSq (euclideanSpaceEquiv m v) = 1 :=
    euclideanNormSq_euclideanSpaceEquiv v
  rw [abelKernel_eq_ball_formula σ _ _ hu hv]
  congr 1
  have hi : (∑ i, euclideanSpaceEquiv m u i * euclideanSpaceEquiv m v i) =
      inner ℝ (u : EuclideanSpace ℝ (Fin m)) v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hi]
  have hp : (1 - 2 * r * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v + r ^ 2) ^
      ((m : ℝ) / 2) = ‖r • (u : EuclideanSpace ℝ (Fin m)) - v‖ ^ m := by
    rw [show 2 * r * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v =
      2 * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v * r by ring,
      ← norm_smul_sub_sq_of_mem_unitSphere,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    rw [show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by norm_num; ring,
      Real.rpow_natCast]
  have hnonneg : 0 ≤ 1 - 2 * r * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v + r ^ 2 := by
    rw [show 2 * r * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v =
      2 * inner ℝ (u : EuclideanSpace ℝ (Fin m)) v * r by ring,
      ← norm_smul_sub_sq_of_mem_unitSphere]
    positivity
  rw [Real.rpow_neg hnonneg, hp, mul_inv_rev, mul_comm]

theorem hasSum_abelKernel {m : ℕ} (hm : 3 ≤ m) (u v : unitSphere m) {r : ℝ}
    (hr : |r| < 1) :
    HasSum
      (fun k => euclideanCliffordCoordinateEquiv m (r ^ k • sphericalMonogenicKernel m k u v))
      (euclideanCliffordCoordinateEquiv m
        (abelKernel ((sphereMeasure m).real univ)
          (euclideanSpaceEquiv m u) (euclideanSpaceEquiv m v) r)) := by
  rw [abelKernel_eq_norm_formula]
  exact hasSum_pow_smul_sphericalMonogenicKernel hm u v hr

theorem hasSum_sphereIntegral_abelKernel_mul {m : ℕ} (hm : 3 ≤ m)
    (u : unitSphere m) {r : ℝ} (hr : |r| < 1)
    {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure m)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv m
        (sphereIntegral fun v => r ^ k • sphericalMonogenicKernel m k u v * F v))
      (euclideanCliffordCoordinateEquiv m (sphereIntegral fun v : unitSphere m =>
        abelKernel ((sphereMeasure m).real univ)
          (euclideanSpaceEquiv m u) (euclideanSpaceEquiv m v) r * F v)) := by
  simp_rw [abelKernel_eq_norm_formula]
  exact hasSum_sphereIntegral_cauchyKernel_mul hm u hr hF

end CliffordAnalysis.SzegoDiagonals.ExistingAbelKernel
