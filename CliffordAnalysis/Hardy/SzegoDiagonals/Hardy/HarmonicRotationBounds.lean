/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Analysis.SphereCasimirRegularity

@[expose] public section

/-!
# Rotation estimates on actual homogeneous harmonic polynomial traces

The rotations used in the scalar spherical Casimir preserve homogeneous
harmonic polynomial degree. Their L² energy is exactly the scalar
Casimir eigenvalue. Consequently a single rotation costs at most one
polynomial degree weight, uniformly over the whole eigenspace.

These are inputs for smooth multiplier estimates on the actual Hardy
spectral scale, not assumptions about the moving kernel's regularity.
Source candidate: requires compilation and an executed axiom audit.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingHarmonicRotationBounds

open ExistingSphereGradientIBP

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "C" => EuclideanSpace ℝ (Finset (Fin m))

theorem laplacian_partialDerivative (P : CliffordPolynomial m) (i : Fin m) :
    polynomialLaplacian (polynomialPartialDerivative i P) =
      polynomialPartialDerivative i (polynomialLaplacian P) := by
  rw [polynomialLaplacian_eq_sum,polynomialLaplacian_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    polynomialPartialDerivative j
        (polynomialPartialDerivative j (polynomialPartialDerivative i P)) =
      polynomialPartialDerivative j
        (polynomialPartialDerivative i (polynomialPartialDerivative j P)) := by
          rw [polynomialPartialDerivative_comm_apply j i P]
    _ = polynomialPartialDerivative i
        (polynomialPartialDerivative j (polynomialPartialDerivative j P)) :=
          polynomialPartialDerivative_comm_apply j i _

theorem laplacian_coordinateMultiplication (P : CliffordPolynomial m) (i : Fin m) :
    polynomialLaplacian (polynomialCoordinateMultiplication i P) =
      polynomialCoordinateMultiplication i (polynomialLaplacian P) +
        2 • polynomialPartialDerivative i P := by
  classical
  calc
    polynomialLaplacian (polynomialCoordinateMultiplication i P) =
      ∑ j : Fin m,
        (polynomialCoordinateMultiplication i
          (polynomialPartialDerivative j (polynomialPartialDerivative j P)) +
          (if j = i then
            polynomialPartialDerivative j P + polynomialPartialDerivative j P
            else 0)) := by
      rw [polynomialLaplacian_eq_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [polynomialPartialDerivative_coordinateMultiplication_apply,map_add,
        polynomialPartialDerivative_coordinateMultiplication_apply]
      by_cases h : j = i
      · subst j
        simp only [ite_true]
        abel
      · simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib,← map_sum,← polynomialLaplacian_eq_sum]
      simp [two_mul]

theorem laplacian_sub (P Q : CliffordPolynomial m) :
    polynomialLaplacian (P-Q) = polynomialLaplacian P-polynomialLaplacian Q := by
  simp only [polynomialLaplacian_eq_sum,map_sub,Finset.sum_sub_distrib]

/-- Scalar angular momentum commutes with the polynomial Laplacian.
The two extra mixed partials cancel with their original order. -/
theorem laplacian_angularMomentum (P : CliffordPolynomial m) (i j : Fin m) :
    polynomialLaplacian (polynomialAngularMomentum i j P) =
      polynomialAngularMomentum i j (polynomialLaplacian P) := by
  rw [polynomialAngularMomentum_eq_coordinatePartial,
    polynomialAngularMomentum_eq_coordinatePartial,laplacian_sub,
    laplacian_coordinateMultiplication,laplacian_coordinateMultiplication,
    laplacian_partialDerivative,laplacian_partialDerivative,
    polynomialPartialDerivative_comm_apply i j P]
  abel

/-- The rotation does not increase the homogeneous degree. -/
theorem angularMomentum_mem_homogeneous (P : CliffordPolynomial m) (d : ℕ)
    (hP : P ∈ homogeneousCliffordSubmodule m d) (i j : Fin m) :
    polynomialAngularMomentum i j P ∈ homogeneousCliffordSubmodule m d := by
  rw [polynomialAngularMomentum_eq_coordinatePartial]
  cases d with
  | zero =>
      rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hP,
        polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero j hP,
        map_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
  | succ d =>
      have hi : polynomialPartialDerivative i P ∈ homogeneousCliffordSubmodule m d := by
        simpa only [Nat.succ_sub_one] using (polynomialPartialDerivative_mem_homogeneous i hP)
      have hj : polynomialPartialDerivative j P ∈ homogeneousCliffordSubmodule m d := by
        simpa only [Nat.succ_sub_one] using (polynomialPartialDerivative_mem_homogeneous j hP)
      exact (homogeneousCliffordSubmodule m (d+1)).sub_mem
        (polynomialCoordinateMultiplication_mem_homogeneous i hj)
        (polynomialCoordinateMultiplication_mem_homogeneous j hi)

theorem angularMomentum_mem_homogeneousHarmonic (P : CliffordPolynomial m) (d : ℕ)
    (hP : P ∈ homogeneousHarmonicSubmodule m d) (i j : Fin m) :
    polynomialAngularMomentum i j P ∈ homogeneousHarmonicSubmodule m d := by
  obtain ⟨hhom,harm⟩ := (mem_homogeneousHarmonicSubmodule P).mp hP
  refine (mem_homogeneousHarmonicSubmodule _).mpr
    ⟨angularMomentum_mem_homogeneous P d hhom i j,?_⟩
  change polynomialLaplacian (polynomialAngularMomentum i j P) = 0
  change polynomialLaplacian P = 0 at harm
  rw [laplacian_angularMomentum,harm,map_zero]

theorem trace_realizedPolynomial (P : CliffordPolynomial m) :
    smoothSphereTrace (realizedPolynomial P) (smooth_realizedPolynomial P) =
      sphereRestrictL2 m P := by
  apply Lp.ext
  filter_upwards [smoothSphereTrace_ae (realizedPolynomial P)
    (smooth_realizedPolynomial P),sphereRestrictL2_ae_eq P] with θ h₁ h₂
  rw [h₁,h₂]
  rfl

theorem inner_smoothTrace (f g : E → C)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    inner ℝ (smoothSphereTrace f hf) (smoothSphereTrace g hg) =
      ∫ θ : unitSphere m, inner ℝ (f θ.1) (g θ.1) ∂sphereMeasure m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothSphereTrace_ae f hf,smoothSphereTrace_ae g hg]
    with θ h₁ h₂
  rw [h₁,h₂]

theorem inner_polynomialTrace (P Q : CliffordPolynomial m) :
    inner ℝ (sphereRestrictL2 m P) (sphereRestrictL2 m Q) =
      ∫ θ : unitSphere m, inner ℝ (realizedPolynomial P θ.1)
        (realizedPolynomial Q θ.1) ∂sphereMeasure m := by
  rw [← trace_realizedPolynomial P,← trace_realizedPolynomial Q]
  exact inner_smoothTrace _ _ _ _

theorem inner_rotation_square (P : CliffordPolynomial m) (i j : Fin m) (hij : i ≠ j) :
    inner ℝ (sphereRestrictL2 m (polynomialAngularMomentum i j
      (polynomialAngularMomentum i j P))) (sphereRestrictL2 m P) =
      - ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖^2 := by
  rw [inner_polynomialTrace,← real_inner_self_eq_norm_sq,inner_polynomialTrace]
  simpa only [sphereRotationDerivative_realizedPolynomial] using
    integral_inner_sphereRotationDerivative i j hij
      (smooth_realizedPolynomial (polynomialAngularMomentum i j P))
      (smooth_realizedPolynomial P)

/-- Exact energy identity, with the same Ioi indexing as the
existing scalar Casimir. -/
theorem rotation_energy (P : CliffordPolynomial m) (d : ℕ)
    (hP : P ∈ homogeneousHarmonicSubmodule m d) :
    (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖^2) =
      ((d : ℝ)*(d+m-2)) * ‖sphereRestrictL2 m P‖^2 := by
  have hcas : polynomialCasimirH P = (-((d : ℝ)*(d+m-2))) • P := by
    rw [polynomialCasimirH_eq,polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule hP]
  calc
    _ = -inner ℝ (sphereRestrictL2 m (polynomialCasimirH P)) (sphereRestrictL2 m P) := by
      unfold polynomialCasimirH
      simp only [map_sum,sum_inner]
      have h (i : Fin m) :
          (∑ j ∈ Finset.Ioi i, inner ℝ
            (sphereRestrictL2 m (polynomialAngularMomentum i j
              (polynomialAngularMomentum i j P))) (sphereRestrictL2 m P)) =
          -(∑ j ∈ Finset.Ioi i,
            ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖^2) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        exact inner_rotation_square P i j (Finset.mem_Ioi.mp hj).ne
      simp only [h,Finset.sum_neg_distrib,neg_neg]
    _ = _ := by rw [hcas,map_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,neg_mul,neg_neg]

/-- Each ordered rotation costs at most one polynomial degree
weight. We deliberately use a coarse constant m+1; it is independent
of d and of the particular polynomial in its eigenspace. -/
theorem norm_rotation_le (hm : 3 ≤ m) (P : CliffordPolynomial m) (d : ℕ)
    (hP : P ∈ homogeneousHarmonicSubmodule m d) (i j : Fin m) (hij : i < j) :
    ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖ ≤
      ((m : ℝ)+1)*(1+(d : ℝ))*‖sphereRestrictL2 m P‖ := by
  have hsingle :
      ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖^2 ≤
        ∑ a : Fin m, ∑ b ∈ Finset.Ioi a,
          ‖sphereRestrictL2 m (polynomialAngularMomentum a b P)‖^2 :=
    (Finset.single_le_sum (f := fun b =>
      ‖sphereRestrictL2 m (polynomialAngularMomentum i b P)‖^2)
      (fun b _ => sq_nonneg _) (Finset.mem_Ioi.mpr hij)).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.Ioi a,
        ‖sphereRestrictL2 m (polynomialAngularMomentum a b P)‖^2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
  rw [rotation_energy P d hP] at hsingle
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hprod := mul_nonneg hm0 hd
  have hcasimirBound : (d : ℝ)*(d+m-2) ≤ (((m : ℝ)+1)*(1+(d : ℝ)))^2 := by
    have h₁ : (d : ℝ) ≤ ((m : ℝ)+1)*(1+(d : ℝ)) := by nlinarith
    have h₂ : (d : ℝ)+m-2 ≤ ((m : ℝ)+1)*(1+(d : ℝ)) := by nlinarith
    calc
      _ ≤ (((m : ℝ)+1)*(1+(d : ℝ))) * (((m : ℝ)+1)*(1+(d : ℝ))) :=
        mul_le_mul h₁ h₂ (by linarith) (by positivity)
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ ((d : ℝ)*(d+m-2)) * ‖sphereRestrictL2 m P‖^2 := hsingle
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcasimirBound (sq_nonneg _)

end CliffordAnalysis.SzegoDiagonals.ExistingHarmonicRotationBounds
