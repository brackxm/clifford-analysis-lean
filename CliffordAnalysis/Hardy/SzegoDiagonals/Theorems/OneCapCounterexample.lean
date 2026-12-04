/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.LocalizedFamilies

@[expose] public section

/-!
# A single positive fourth variation already produces a counterexample

The original construction assumed an identity for every shrinking cap
width and then used convergence. The existence of a non-scalar
Szegő diagonal is much weaker: at one fixed width, a nonzero genuine
fourth mixed derivative forces a non-scalar value on the open family.

The scalar product-cap integral is known to be strictly positive for
at least one width. Consequently it is enough to identify the actual
mixed Szegő derivative with that one positive integral.

No limit identity, shape-calculus axiom or new admitted proof is used.
The single-width identification remains a genuine mathematical
hypothesis, not an unproved declaration.
-/

noncomputable section

open Filter Set
open scoped Topology
open CliffordAnalysis ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingOneCapCounterexample

open ExistingLocalizedFamilies ExistingCapIntegral ExistingCenters

/-- Nonvanishing of the ACTUAL fourth mixed diagonal coefficient at
one specific cap width gives a genuine non-scalar Szegő domain. -/
theorem actual_counterexample_of_one_nonzero_mixedCoefficient
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (hnonzero : mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k ≠ 0) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  let K := ExistingLibrary.successorKernelAPI n hm
  let F := localizedBumpFamilies n hm
  have hzero : (0 : Parameters) ∈ Metric.ball 0 (F.radius k) := by
    simpa using F.radius_pos k
  have hnonzero' : mixedDirectional fourDirections
      (fun t => K.grade4 (K.diagonalAtOrigin (F.domain k t))) 0 ≠ 0 := by
    change mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k ≠ 0
    exact hnonzero
  set_option maxRecDepth 4096 in
    exact exists_nonscalar_diagonal_of_mixedDirectional_ne_zero
      K.admissible K.diagonalAtOrigin K.scalar K.grade4
      K.grade4_scalar (F.domain k) Metric.isOpen_ball hzero
      (F.admissible_family k) fourDirections hnonzero'

/-- The cap integral itself is known to be positive at SOME finite
index, without using any analytic assertion about the Szegő kernel. -/
theorem exists_positive_concrete_cap_index (n : ℕ) (hm : 4 ≤ n + 1) :
    ∃ k : ℕ, 0 < localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k :=
  (ClassicalAnalysis.SzegoDiagonals.ExistingCapIntegral.eventually_pos_localizedCapIntegral_inDimension (n + 1) hm).exists

/-- A single positive cap with the exact fourth-variation identity
already produces a genuine smooth-domain Szegő counterexample.
Crucially, there is NO universal quantifier over the cap widths. -/
theorem actual_counterexample_of_one_positive_cap_identity
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (hpositive : 0 < localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k)
    (hidentity : mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k =
      localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  apply actual_counterexample_of_one_nonzero_mixedCoefficient n hm k
  rw [hidentity]
  exact ne_of_gt hpositive

/-- It suffices to establish the analytic identity only for cap
widths where the separately proved cap integral is positive.
This is strictly weaker than the original all-width hypothesis. -/
theorem actual_counterexample_of_positive_cap_identities
    (n : ℕ) (hm : 4 ≤ n + 1)
    (hidentity : ∀ k : ℕ,
      0 < localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k →
      mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k =
        localizedCapIntegral hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (sphereInDimension (n + 1) hm) k) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  obtain ⟨k, hk⟩ := exists_positive_concrete_cap_index n hm
  exact actual_counterexample_of_one_positive_cap_identity n hm k hk
    (hidentity k hk)

/-- Dimension four: one positive finite-cap equality suffices
to exhibit a non-real Szegő diagonal in the actual Clifford library. -/
theorem actual_counterexample_dimension_four_of_one_positive_cap_identity
    (k : ℕ)
    (hpositive : 0 < localizedCapIntegral (by decide : 4 ≤ 4)
      ((sphereMeasure 4).real Set.univ)
      (sphereInDimension 4 (by decide)) k)
    (hidentity : mixedCoefficient (ExistingLibrary.successorKernelAPI 3 (by decide))
      (localizedBumpFamilies 3 (by decide)) k =
      localizedCapIntegral (by decide : 4 ≤ 4)
        ((sphereMeasure 4).real Set.univ)
        (sphereInDimension 4 (by decide)) k) :
    ∃ D : SmoothDomain 4,
      (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D (by decide) 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra 4) r := by
  exact actual_counterexample_of_one_positive_cap_identity 3
    (by decide) k hpositive hidentity


/-- An exact cap-integral identity is not required: it suffices that
the discrepancy of the ACTUAL fourth Szegő coefficient from the
positive concrete cap integral is strictly smaller than the integral
itself, at one fixed cap width. This is a quantitative, robust
counterexample criterion. -/
theorem actual_counterexample_of_one_accurate_cap
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (_hpositive : 0 < localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k)
    (herror : |mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k -
      localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k| <
      localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  have hcoeff : 0 < mixedCoefficient
      (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k := by
    have h := (abs_lt.mp herror).1
    linarith
  exact actual_counterexample_of_one_nonzero_mixedCoefficient n hm k
    (ne_of_gt hcoeff)

/-- It suffices that the *error* between the actual fourth Szegő
derivative and the explicit positive cap integral tends to zero. The
much stronger exact identity at every cap width is unnecessary for
existence of a non-scalar diagonal. The cap integral has an
independently proved positive limit in every dimension at least four. -/
theorem actual_counterexample_of_asymptotic_cap_error
    (n : ℕ) (hm : 4 ≤ n + 1)
    (herror : Tendsto
      (fun k : ℕ =>
        mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
          (localizedBumpFamilies n hm) k -
        localizedCapIntegral hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (sphereInDimension (n + 1) hm) k)
      atTop (𝓝 0)) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  have hlim := herror.add (concrete_cap_limit (n + 1) hm)
  have hmixed : Tendsto
      (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm)) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (n + 1)
        ((sphereMeasure (n + 1)).real Set.univ))) := by
    simpa only [sub_add_cancel, zero_add] using hlim
  exact ExistingLibrary.actual_counterexample_of_variation_limit hm
    (ExistingLibrary.kernel_dimension_bound hm)
    (localizedBumpFamilies n hm) hmixed


/-- One accurate positive cap also refutes the universal
positive-real formulation of the printed Szegő assertion. This
conclusion does not need an all-width fourth-variation identity. -/
theorem not_universally_scalar_of_one_accurate_cap
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (hpositive : 0 < localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k)
    (herror : |mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k -
      localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k| <
      localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k) :
    ¬ (∀ D : SmoothDomain (n + 1), ∀ x : EuclideanPoint (n + 1),
      x ∈ domainInner D → ∃ r : ℝ, 0 < r ∧
        hypersurfaceSzegoKernel D
          (ExistingLibrary.kernel_dimension_bound hm) x x =
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r) := by
  obtain ⟨D, hD, hnonscalar⟩ :=
    actual_counterexample_of_one_accurate_cap n hm k hpositive herror
  intro hscalar
  obtain ⟨r, _, hr⟩ := hscalar D 0 hD
  exact hnonscalar r hr


/-- Concrete ambient dimension four: an approximate finite-cap fourth
variation, with absolute error smaller than the positive cap integral,
is already sufficient for a non-real Szegő diagonal. -/
theorem actual_counterexample_dimension_four_of_one_accurate_cap
    (k : ℕ)
    (hpositive : 0 < localizedCapIntegral (by decide : 4 ≤ 4)
      ((sphereMeasure 4).real Set.univ)
      (sphereInDimension 4 (by decide)) k)
    (herror : |mixedCoefficient (ExistingLibrary.successorKernelAPI 3 (by decide))
      (localizedBumpFamilies 3 (by decide)) k -
      localizedCapIntegral (by decide : 4 ≤ 4)
        ((sphereMeasure 4).real Set.univ)
        (sphereInDimension 4 (by decide)) k| <
      localizedCapIntegral (by decide : 4 ≤ 4)
        ((sphereMeasure 4).real Set.univ)
        (sphereInDimension 4 (by decide)) k) :
    ∃ D : SmoothDomain 4,
      (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D (by decide) 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra 4) r := by
  exact actual_counterexample_of_one_accurate_cap 3
    (by decide) k hpositive herror

/-- A quantitatively small error in the actual fourth variation is enough
for an unconditional nonscalar conclusion. Specifically, if the error
is bounded by a fixed constant times the shrinking cap radius, then it
vanishes as the cap index grows. No exact fourth-variation integral
identity is required. The displayed error estimate is an explicit
hypothesis, not a claimed theorem about the moving Szegő kernel. -/
theorem actual_counterexample_of_linear_capWidth_error
    (n : ℕ) (hm : 4 ≤ n + 1) (C : ℝ)
    (herror : ∀ k : ℕ,
      |mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k -
        localizedCapIntegral hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (sphereInDimension (n + 1) hm) k|
        ≤ C * ExistingRadialFamily.capWidth k) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D
        (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  have hlim :
      Tendsto (fun k : ℕ =>
        mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
          (localizedBumpFamilies n hm) k -
        localizedCapIntegral hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (sphereInDimension (n + 1) hm) k)
        atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => by
      simpa only [Real.norm_eq_abs] using herror k)
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul ExistingRadialFamily.capWidth_tendsto)
  exact actual_counterexample_of_asymptotic_cap_error n hm hlim

/-- The same quantitative-error criterion in ambient dimension four,
where the intended non-scalar coefficient is the grade-four blade. -/
theorem actual_counterexample_dimension_four_of_linear_capWidth_error
    (C : ℝ)
    (herror : ∀ k : ℕ,
      |mixedCoefficient (ExistingLibrary.successorKernelAPI 3 (by decide))
        (localizedBumpFamilies 3 (by decide)) k -
        localizedCapIntegral (by decide : 4 ≤ 4)
          ((sphereMeasure 4).real Set.univ)
          (sphereInDimension 4 (by decide)) k|
        ≤ C * ExistingRadialFamily.capWidth k) :
    ∃ D : SmoothDomain 4,
      (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D (by decide) 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra 4) r :=
  actual_counterexample_of_linear_capWidth_error 3
    (by decide) C herror

end CliffordAnalysis.SzegoDiagonals.ExistingOneCapCounterexample
