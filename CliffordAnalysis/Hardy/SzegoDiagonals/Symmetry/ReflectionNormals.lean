/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.SurfaceSymmetry
public import ClassicalAnalysis.Sphere.SpecialOrthogonal

@[expose] public section

/-!
# Explicit rank-one reflections for missing amplitudes

The reflection in the span of all active centres need not reverse the
first four-plane orientation when more than one amplitude is zero.
Instead choose one missing label i and a unit normal in the first
four-plane orthogonal to the other three (even if some are inactive).
The four explicit normals below work in every ambient dimension by
extension by zero. They produce genuine hyperplane reflections, fix
all active centres, and preserve the domain and boundary measure.

The remaining Clifford coefficient sign and Hardy-space covariance are
separate from this geometric construction.
-/

noncomputable section

open Set MeasureTheory
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperReflectionNormals

open ExistingRadialFamily ExistingCenters CapCoefficient
open ExistingPaperGeometry ExistingPaperSurfaceSymmetry

/-- Unnormalized normals in the first four-plane: the `i`-th is orthogonal to the three centers
other than `i`. -/
def missingNormalRaw : Fin 4 → Fin 4 → ℝ :=
  fun i => (![![Real.sqrt 22,0,0,-3],
    ![0,Real.sqrt 22,0,-2], ![0,0,Real.sqrt 22,-1], ![0,0,0,1]] :
      Fin 4 → Fin 4 → ℝ) i

/-- The squared Euclidean norm of the unnormalized normal `missingNormalRaw i`. -/
def missingNormalSq (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, (missingNormalRaw i j)^2

theorem missingNormalSq_pos (i : Fin 4) : 0 < missingNormalSq i := by
  have hs : (Real.sqrt (22 : ℝ))^2 = 22 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [missingNormalSq,missingNormalRaw,Fin.sum_univ_four,hs]

set_option linter.unusedTactic false in
theorem missingNormalRaw_orthogonal (i j : Fin 4) (hji : j ≠ i) :
    ∑ l : Fin 4, missingNormalRaw i l * CenterGeometry.centers j l = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hji rfl).elim |
      (norm_num [missingNormalRaw,CenterGeometry.centers,Fin.sum_univ_four] <;> ring)

/-- The unit normal in the first four-plane orthogonal to the three centers other than `i`. -/
def missingNormal (i : Fin 4) : Fin 4 → ℝ :=
  fun j => missingNormalRaw i j / Real.sqrt (missingNormalSq i)

theorem missingNormal_unit (i : Fin 4) :
    ∑ j : Fin 4, (missingNormal i j)^2 = 1 := by
  simp only [missingNormal,div_pow]
  rw [← Finset.sum_div,Real.sq_sqrt (missingNormalSq_pos i).le]
  exact div_self (missingNormalSq_pos i).ne'

theorem missingNormal_orthogonal (i j : Fin 4) (hji : j ≠ i) :
    ∑ l : Fin 4, missingNormal i l * CenterGeometry.centers j l = 0 := by
  simp only [missingNormal]
  calc
    (∑ l : Fin 4, missingNormalRaw i l / Real.sqrt (missingNormalSq i) *
        CenterGeometry.centers j l) =
        ∑ l : Fin 4, (missingNormalRaw i l * CenterGeometry.centers j l) /
          Real.sqrt (missingNormalSq i) := by
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = 0 := by
      rw [← Finset.sum_div,missingNormalRaw_orthogonal i j hji,zero_div]

/-- The unit normal `missingNormal i` extended by zero to `ℝ^(4+d)`. -/
def extendedMissingNormal (d : ℕ) (i : Fin 4) : EuclideanPoint (4+d) :=
  Fin.append (missingNormal i) (fun _ : Fin d => 0)

theorem extendedMissingNormal_unit (d : ℕ) (i : Fin 4) :
    ∑ l, (extendedMissingNormal d i l)^2 = 1 := by
  simpa [Fin.sum_univ_add,extendedMissingNormal] using missingNormal_unit i

theorem extendedMissingNormal_orthogonal (d : ℕ) (i j : Fin 4) (hji : j ≠ i) :
    ∑ l, extendedMissingNormal d i l * extendedCenters d j l = 0 := by
  simpa [Fin.sum_univ_add,extendedMissingNormal,extendedCenters] using
    missingNormal_orthogonal i j hji

/-- Explicit coordinate formula for the actual reflection matrix from
the released Clifford library. -/
theorem reflectionMatrix_apply_formula {m : ℕ} (w y : EuclideanPoint m) (j : Fin m) :
    linearSubstMap (reflectionMatrix w) y j =
      y j - 2 * (∑ l, w l * y l) * w j := by
  rw [linearSubstMap_apply]
  have h₁ : ∀ l, reflectionMatrix w j l * y l =
      (if j = l then y l else 0) - 2 * w j * (w l * y l) := fun l => by
    simp only [reflectionMatrix]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => h₁ l,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,← Finset.mul_sum]
  simp only [Finset.mem_univ,ite_true]
  ring

/-- The rank-one hyperplane reflection in ambient Euclidean space. -/
def missingReflection (d : ℕ) (i : Fin 4) :
    Ambient (4+d) ≃ₗᵢ[ℝ] Ambient (4+d) :=
  orthogonalIsometry (reflectionOrthogonal (extendedMissingNormal_unit d i))

theorem missingReflection_coordinates (d : ℕ) (i : Fin 4) (x : Ambient (4+d)) :
    euclideanSpaceEquiv (4+d) (missingReflection d i x) =
      linearSubstMap (reflectionMatrix (extendedMissingNormal d i))
        (euclideanSpaceEquiv (4+d) x) := by
  unfold missingReflection
  rw [euclideanSpaceEquiv_orthogonalIsometry,orthogonalMatrix_reflectionOrthogonal]

theorem missingReflection_fixes_other (d : ℕ) (i j : Fin 4) (hji : j ≠ i) :
    missingReflection d i (ambient d j) = ambient d j := by
  apply (euclideanSpaceEquiv (4+d)).injective
  rw [missingReflection_coordinates,coordinates_ambient]
  exact ClassicalAnalysis.linearSubstMap_reflectionMatrix_of_orthogonal (extendedMissingNormal_orthogonal d i j hji)

theorem missingReflection_involutive (d : ℕ) (i : Fin 4) :
    Function.Involutive (missingReflection d i) := by
  intro x
  apply (euclideanSpaceEquiv (4+d)).injective
  rw [missingReflection_coordinates,missingReflection_coordinates]
  exact linearSubstMap_reflectionMatrix_involutive
    (extendedMissingNormal_unit d i) (euclideanSpaceEquiv (4+d) x)

/-- A missing amplitude implies the existence of this specific genuine
reflection symmetry, irrespective of the other amplitudes. -/
theorem missingReflection_rho (d k : ℕ) (t : Parameters) (i : Fin 4) (hi : t i = 0) :
    DomainSymmetry (radialDomain (sphere d) k t) (missingReflection d i) := by
  intro x
  apply radialDomain_rho_isometry_fix_active
  intro j hj
  have hji : j ≠ i := by
    intro h
    exact hj (h.symm ▸ hi)
  exact missingReflection_fixes_other d i j hji

theorem missingReflection_surfaceMeasure (d k : ℕ) (t : Parameters)
    (i : Fin 4) (hi : t i = 0) :
    MeasurePreserving (missingReflection d i)
      (radialDomain (sphere d) k t).surfaceMeasure
      (radialDomain (sphere d) k t).surfaceMeasure :=
  surfaceMeasurePreserving _ _ (missingReflection_rho d k t i hi)

/-- The released smooth reflection preserves the actual monogenic test
submodule whenever the defining function is reflection-invariant.
The domain condition is expressed in the library's coordinate notation. -/
theorem smoothReflection_mem_monogenicInner {n : ℕ} (D : SmoothDomain (n+1))
    {w : EuclideanPoint (n+1)} (hw : ∑ l, w l ^ 2 = 1)
    (hfix : ∀ y ∈ domainInner D,
      linearSubstMap (reflectionMatrix w) y ∈ domainInner D)
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1)}
    (hf : f ∈ monogenicInner D) :
    smoothReflection w f ∈ monogenicInner D := by
  refine ⟨hf.1.smoothReflection w,?_⟩
  intro y hy
  rw [smoothDirac_smoothReflection hw hf.1]
  change -(CliffordAlgebra.ι (euclideanQuadraticForm (n+1)) w *
    smoothDirac f (linearSubstMap (reflectionMatrix w) y)) = 0
  rw [show smoothDirac f (linearSubstMap (reflectionMatrix w) y) = 0 from
    hf.2 (hfix y hy)]
  simp

end CliffordAnalysis.SzegoDiagonals.ExistingPaperReflectionNormals
