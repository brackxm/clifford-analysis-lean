/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.ReflectionSigns
public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.EqualAmplitude
public import CliffordAnalysis.Spherical.Spin.SpinGenerator

@[expose] public section

/-!
# Close the reflection and equal-amplitude part of the paper theorem

The unit normal corresponding to a missing amplitude lies in the first
four-plane and fixes all other cap centres. Genuine kernel covariance
and the Clifford sign lemma give coordinate-hyperplane vanishing.
Every coordinate outside the four-plane also has a genuine reflection
symmetry. Evenness and the coordinate reflection sign kill all
coefficients involving such an index.

Consequently the equal-amplitude fourth-order ratio theorem has no
additional symmetry premise. For sufficiently large discrete cap index
and sufficiently small positive amplitude, the actual diagonal is
a + b I4 with a > b > 0. Strict convexity and the precise exponential
profile family in the paper are not part of this theorem.

Clifford-free, the continuity of the equal amplitudes:
`ClassicalAnalysis/SzegoDiagonals/Symmetry/EqualAmplitude.lean`.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperSymmetryConclusion

open ClassicalAnalysis.SzegoDiagonals.ExistingPaperSymmetryConclusion

open ExistingClifford ExistingLibrary ExistingCenters ExistingRadialFamily
open ExistingLocalizedFamilies ExistingCauchyRegularity ExistingResolventJets
open ExistingPaperGeometry ExistingPaperSurfaceSymmetry ExistingPaperReflectionNormals
open ExistingPaperHardyReflection ExistingPaperReflectionSigns ExistingPaperEqualAmplitude
open ExistingPaperDiagonalForm CapCoefficient

/-- The zero extension of a vector has zero coordinates outside the first
four indices. The inequality proof is independent of the particular vector. -/
theorem append_zero_outside (d : ℕ) (v : Fin 4 → ℝ)
    (j : Fin (4+d)) (hj : 4 ≤ j.val) :
    Fin.append v (fun _ : Fin d => (0 : ℝ)) j = 0 := by
  let l : Fin d := ⟨j.val - 4, by omega⟩
  have he : Fin.natAdd 4 l = j := by
    apply Fin.ext
    change 4 + (j.val-4) = j.val
    omega
  rw [← he]
  simp

theorem extendedMissingNormal_supported (d : ℕ) (hm : 4 ≤ 4+d) (i : Fin 4)
    (j : Fin (4+d)) (hj : j ∉ firstFourBlade (4+d) hm) :
    extendedMissingNormal d i j = 0 := by
  apply append_zero_outside
  have h := (not_congr (mem_firstFourBlade_iff hm j)).mp hj
  omega

/-- A profile-independent missing-label reflection. Only invariance
under isometries fixing the active centres is needed. -/
theorem exists_missing_normal_of_fix_active (m : ℕ) (hm : 4 ≤ m)
    (D : SmoothDomain m) (t : Parameters) (i : Fin 4) (hi : t i = 0)
    (hsym : ∀ e : Ambient m ≃ₗᵢ[ℝ] Ambient m,
      (∀ j, t j ≠ 0 → e (sphereInDimension m hm j).1 =
        (sphereInDimension m hm j).1) → DomainSymmetry D e) :
    ∃ w : EuclideanPoint m, ∃ hw : ∑ j, w j ^ 2 = 1,
      (∀ j : Fin m, j ∉ firstFourBlade m hm → w j = 0) ∧
      DomainSymmetry D (ambientReflection w hw) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨extendedMissingNormal d i,extendedMissingNormal_unit d i,
    fun j hj => extendedMissingNormal_supported d hm i j hj,?_⟩
  apply hsym
  intro j hj
  have hji : j ≠ i := by
    intro h
    exact hj (h.symm ▸ hi)
  rw [sphereInDimension_four_add]
  change missingReflection d i (ambient d j) = ambient d j
  exact missingReflection_fixes_other d i j hji

/-- Select a single missing label. This avoids the parity ambiguity
of reflection in the span of all active centres when several vanish. -/
theorem exists_missing_normal (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (i : Fin 4) (hi : t i = 0) :
    ∃ w : EuclideanPoint m, ∃ hw : ∑ j, w j ^ 2 = 1,
      (∀ j : Fin m, j ∉ firstFourBlade m hm → w j = 0) ∧
      DomainSymmetry (radialDomain (sphereInDimension m hm) k t)
        (ambientReflection w hw) := by
  apply exists_missing_normal_of_fix_active m hm _ t i hi
  intro e he x
  exact radialDomain_rho_isometry_fix_active _ k t e he x

theorem center_coordinate_zero_outside (m : ℕ) (hm : 4 ≤ m)
    (i : Fin 4) (j : Fin m) (hj : j ∉ firstFourBlade m hm) :
    euclideanSpaceEquiv m (sphereInDimension m hm i).1 j = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sphereInDimension_four_add]
  change euclideanSpaceEquiv (4+d) (ambient d i) j = 0
  rw [coordinates_ambient]
  apply append_zero_outside
  have h := (not_congr (mem_firstFourBlade_iff hm j)).mp hj
  omega

theorem coordinateNormal_dot {m : ℕ} (j : Fin m) (y : EuclideanPoint m) :
    ∑ l, standardBasisVector j l * y l = y j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp [standardBasisVector]
  · intro l _ hlj
    simp [standardBasisVector,Ne.symm hlj]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- An outside-coordinate reflection fixes each selected centre,
independently of the radial profile. -/
theorem outsideReflection_fixes_center (m : ℕ) (hm : 4 ≤ m)
    (j : Fin m) (hj : j ∉ firstFourBlade m hm) (i : Fin 4) :
    ambientReflection (standardBasisVector j) (CliffordAnalysis.sum_standardBasisVector_sq j)
      (sphereInDimension m hm i).1 = (sphereInDimension m hm i).1 := by
  apply (euclideanSpaceEquiv m).injective
  rw [ambientReflection_coordinates]
  apply ClassicalAnalysis.linearSubstMap_reflectionMatrix_of_orthogonal
  rw [coordinateNormal_dot]
  exact center_coordinate_zero_outside m hm i j hj

/-- Genuine diagonal support from outside-coordinate reflection symmetry.
The domain may have arbitrary geometry; no cap profile enters the proof. -/
theorem diagonal_support_firstFour_of_reflections {n : ℕ} (hm : 4 ≤ n+1)
    (D : SmoothDomain (n+1))
    (h0 : (0 : EuclideanPoint (n+1)) ∈ domainInner D)
    (hsym : ∀ j : Fin (n+1), j ∉ firstFourBlade (n+1) hm →
      DomainSymmetry D (ambientReflection (standardBasisVector j) (CliffordAnalysis.sum_standardBasisVector_sq j)))
    (T : Finset (Fin (n+1))) (hT : ¬ T ⊆ firstFourBlade (n+1) hm) :
    euclideanCliffordCoordinateEquiv (n+1)
      (hypersurfaceSzegoKernel D (kernel_dimension_bound hm) 0 0) T = 0 := by
  classical
  have hj : ∃ j ∈ T, j ∉ firstFourBlade (n+1) hm := by
    by_contra! h
    exact hT h
  obtain ⟨j,hjT,hj⟩ := hj
  have hcomm : Commute (coordinateGenerator j)
      (hypersurfaceSzegoKernel D (kernel_dimension_bound hm) 0 0) :=
    actual_diagonal_commutes_normal D (standardBasisVector j) (CliffordAnalysis.sum_standardBasisVector_sq j)
      (hsym j hj) (kernel_dimension_bound hm) h0
  have hEven := involute_hypersurfaceSzegoKernel_self (kernel_dimension_bound hm)
    (notMem_domainBoundary_of_mem_domainInner D h0)
  exact coordinate_zero_of_even_commutes j hEven hcomm hjT

/-- Outside-coordinate reflections fix every cap centre. -/
theorem outsideReflection_rho (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (j : Fin m) (hj : j ∉ firstFourBlade m hm) :
    DomainSymmetry (radialDomain (sphereInDimension m hm) k t)
      (ambientReflection (standardBasisVector j) (CliffordAnalysis.sum_standardBasisVector_sq j)) := by
  intro x
  apply radialDomain_rho_isometry_fix_active
  intro i _
  exact outsideReflection_fixes_center m hm j hj i

/-- The perturbed domain at parameters `t` for the localized profile family of index `k` in
`ℝ^(n+1)`. -/
abbrev paperDomain (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (t : Parameters) :
    SmoothDomain (n+1) :=
  radialDomain (sphereInDimension (n+1) hm) k t

/-- The diagonal `S(0, 0)` of the Szegő kernel of `paperDomain n hm k t` at the origin. -/
abbrev paperDiagonal (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (t : Parameters) :
    EuclideanCliffordAlgebra (n+1) :=
  hypersurfaceSzegoKernel (paperDomain n hm k t) (kernel_dimension_bound hm) 0 0

theorem paperDomain_zero_inner (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (t : Parameters) :
    (0 : EuclideanPoint (n+1)) ∈ domainInner (paperDomain n hm k t) := by
  change (euclideanSpaceEquiv (n+1)).symm 0 ∈ (paperDomain n hm k t).inner
  rw [map_zero]
  exact zero_mem_radialDomain _ _ _

theorem paperGradeFour_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (t : Parameters) :
    paperGradeFour n hm k t = gradeFourCoefficient (n+1) hm (paperDiagonal n hm k t) := rfl

/-- The actual missing-amplitude vanishing, in every ambient dimension.
No kernel symmetry or coefficient-vanishing hypothesis remains. -/
theorem actual_coordinate_hyperplane_zero (n : ℕ) (hm : 4 ≤ n+1)
    (k : ℕ) (t : Parameters) (i : Fin 4) (hi : t i = 0) :
    paperGradeFour n hm k t = 0 := by
  obtain ⟨w,hw,hsupp,he⟩ := exists_missing_normal (n+1) hm k t i hi
  have h := actual_diagonal_reflection (paperDomain n hm k t) w hw he
    (kernel_dimension_bound hm) (paperDomain_zero_inner n hm k t)
  rw [paperGradeFour_eq]
  exact gradeFour_zero_of_normal_invariance hm w hw hsupp _ h

/-- The exact support conclusion: coefficients containing any index
outside the first four-plane vanish for the genuine diagonal. -/
theorem actual_diagonal_support_firstFour (n : ℕ) (hm : 4 ≤ n+1)
    (k : ℕ) (t : Parameters) (T : Finset (Fin (n+1)))
    (hT : ¬ T ⊆ firstFourBlade (n+1) hm) :
    euclideanCliffordCoordinateEquiv (n+1) (paperDiagonal n hm k t) T = 0 := by
  exact diagonal_support_firstFour_of_reflections hm (paperDomain n hm k t)
    (paperDomain_zero_inner n hm k t)
    (fun j hj => outsideReflection_rho (n+1) hm k t j hj) T hT

theorem actual_diagonal_twoComponent (n : ℕ) (hm : 4 ≤ n+1)
    (k : ℕ) (t : Parameters) :
    paperDiagonal n hm k t =
      euclideanCliffordCoordinateEquiv (n+1) (paperDiagonal n hm k t) ∅ •
        (1 : EuclideanCliffordAlgebra (n+1)) +
      paperGradeFour n hm k t • bladeFour (n+1) hm := by
  rw [paperGradeFour_eq]
  exact diagonal_eq_twoComponent_of_support hm (paperDomain n hm k t)
    (paperDomain_zero_inner n hm k t)
    (fun T hT => actual_diagonal_support_firstFour n hm k t T hT)

/-- Actual equal-amplitude fourth-order asymptotic, now unconditional
for every index of the verified plateau family. -/
theorem actual_equalAmplitude_ratio_limit_unconditional (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    Tendsto (fun s : ℝ => paperGradeFour n hm k (equalAmplitude s) / s^4)
      (𝓝[>] 0)
      (𝓝 (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k)) :=
  actual_equalAmplitude_ratio_limit n hm k
    (fun i t _ hi => actual_coordinate_hyperplane_zero n hm k t i hi)

theorem eventually_positive_equalAmplitude (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < paperGradeFour n hm k (equalAmplitude s) :=
  eventually_positive_equalAmplitude_of_coordinate_zero n hm
    (fun k i t _ hi => actual_coordinate_hyperplane_zero n hm k t i hi)

theorem eventually_equalAmplitude_admissible (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, equalAmplitude s ∈ admissibleParameters (n+1) hm k := by
  have hs : ∀ᶠ s : ℝ in 𝓝 0, equalAmplitude s ∈ admissibleParameters (n+1) hm k :=
    tendsto_equalAmplitude_zero ((admissibleParameters_isOpen (n+1) hm k).mem_nhds
      (zero_mem_admissibleParameters (n+1) hm k))
  exact hs.filter_mono nhdsWithin_le_nhds

/-- Positive two-component diagonal for all sufficiently narrow formal
caps and all sufficiently small positive equal amplitudes. This refers to
the genuine radial domain, not an arbitrary witness or the total-definition
fallback. It does not assert strict convexity. -/
theorem eventual_paper_twoComponent (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      equalAmplitude s ∈ admissibleParameters (n+1) hm k ∧
      ∃ a b : ℝ, b = paperGradeFour n hm k (equalAmplitude s) ∧
        0 < b ∧ b < a ∧
        paperDiagonal n hm k (equalAmplitude s) =
          a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm := by
  filter_upwards [eventually_positive_equalAmplitude n hm] with k hk
  filter_upwards [hk,eventually_equalAmplitude_admissible n hm k] with s hs hadm
  let t := equalAmplitude s
  let a := euclideanCliffordCoordinateEquiv (n+1) (paperDiagonal n hm k t) ∅
  let b := paperGradeFour n hm k t
  have hform : paperDiagonal n hm k t =
      a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm :=
    actual_diagonal_twoComponent n hm k t
  have hbound := twoComponent_abs_lt_scalar hm (paperDomain n hm k t)
    (paperDomain_zero_inner n hm k t) hform
  have hb : 0 < b := hs
  refine ⟨hadm,a,b,rfl,hb,?_,hform⟩
  simpa only [abs_of_pos hb] using hbound

end CliffordAnalysis.SzegoDiagonals.ExistingPaperSymmetryConclusion
