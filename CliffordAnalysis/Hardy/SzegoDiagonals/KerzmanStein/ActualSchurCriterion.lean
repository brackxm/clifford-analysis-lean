/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.KernelJets
public import ClassicalAnalysis.SzegoDiagonals.Analysis.ParametricSchur

@[expose] public section

/-!
# A quantitative Schur criterion for the actual radial Szegő diagonal

The kernels in this file are the explicit parameter jets of the actual
transported Kerzman--Stein kernel.  Its zeroth integral representation,
including the fallback unit-ball domain, is proved.  The spherical
majorant of order `2 - m` has already been proved Schur-integrable.

The remaining hypotheses are explicit spatially uniform estimates for
finitely many parameter jets: finite domination constants, local weighted
Lipschitz estimates, and local weighted quadratic Taylor estimates.  From
these estimates the actual operator, Szegő column, and diagonal
coordinates are C^q.  The estimates themselves are not proved here, and
no fourth-variation identity is asserted.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingActualSchurCriterion

open ExistingRadialFamily ExistingLocalizedFamilies ExistingCauchyColumn
open ExistingCauchyRegularity ExistingTransportedKernel ExistingMovingKernel
open ExistingKernelJets ExistingParametricSchur

/-- The concrete weak singularity is `‖η - θ‖^(2 - m)`, with zero
assigned to the diagonal by the real-power convention. -/
abbrev radialSchurWeight (n : ℕ) :=
  sphereWeakWeight (n + 1) (((n + 1 : ℕ) : ℝ) - 2)

end CliffordAnalysis.SzegoDiagonals.ExistingActualSchurCriterion

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric InnerProductSpace ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingKernelSmoothness ExistingMovingKernel
open ExistingKernelJets ExistingParametricSchur ExistingActualSchurCriterion ReproducingDifferentiation

/-- The actual total operator vanishes outside the admissible region,
because the actual total domain then is the unit ball. -/
theorem radialKerzmanSteinFamily_eq_zero_of_not_mem
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters)
    (ht : t ∉ admissibleParameters (n + 1) hm P) :
    radialKerzmanSteinFamily n hm P t = 0 := by
  have hD : (P).domain (unitBallDomain (n + 1)) t =
      unitBallDomain (n + 1) := by
    have ht' : ¬ ((P).lipSum t : ℝ) < 1 := ht
    simp only [RadialProfiles.domain, dite_eq_right ht']
  have hA : kerzmanSteinOp
      ((P).domain (unitBallDomain (n + 1)) t) (by omega) = 0 := by
    rw [hD]
    exact kerzmanSteinOp_unitBall_eq_zero n (by omega)
  simp only [radialKerzmanSteinFamily, transportedKerzmanSteinOp, hA,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- The explicit zeroth jet represents the actual operator for every
parameter and every L² input; integrability is part of the conclusion. -/
theorem radialKerzmanSteinFamily_representation
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters) :
    IntegralRepresentation (radialKerzmanSteinFamily n hm P t)
      (guardedRadialKSJet n hm P [] t) := by
  by_cases ht : t ∈ admissibleParameters (n + 1) hm P
  · rw [guardedRadialKSJet_nil, radialKerzmanSteinFamily_eq n hm P t ht]
    exact ⟨ae_integrable_radialKerzmanSteinKernelCLM n hm P t ht,
      radialKerzmanSteinOp_ae_eq n hm P t ht⟩
  · rw [guardedRadialKSJet_eq_zero n hm P [] t ht,
      radialKerzmanSteinFamily_eq_zero_of_not_mem n hm P t ht]
    refine ⟨?_, ?_⟩
    · intro f
      filter_upwards [] with θ
      change Integrable (fun _ : unitSphere (n + 1) =>
        (0 : EuclideanSpace ℝ (Finset (Fin (n + 1))))) (sphereMeasure (n + 1))
      exact integrable_zero _ _ _
    · intro f
      change (0 : CliffordSphereL2 (n + 1)) =ᵐ[sphereMeasure (n + 1)]
        fun _ => ∫ _ : unitSphere (n + 1),
          (0 : EuclideanSpace ℝ (Finset (Fin (n + 1)))) ∂sphereMeasure (n + 1)
      filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ
        (Finset (Fin (n + 1)))) (p := 2) (μ := sphereMeasure (n + 1))] with θ hθ
      simpa only [integral_zero, Pi.zero_apply] using hθ

/-- Only jets through order q are used.  Zero extension in word length
avoids any hypotheses about higher-order kernels. -/
def finiteRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (w : List (Fin 4)) (t : Parameters) :=
  if w.length ≤ q then guardedRadialKSJet n hm P w t else 0

theorem finiteRadialKSJet_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (w : List (Fin 4)) (hw : w.length ≤ q) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) :
    finiteRadialKSJet n hm P q w t = radialKSJet n hm P w t := by
  rw [finiteRadialKSJet, ite_eq_left hw, guardedRadialKSJet_eq n hm P w t ht]

theorem finiteRadialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (t : Parameters) :
    finiteRadialKSJet n hm P q [] t = guardedRadialKSJet n hm P [] t := by
  simp only [finiteRadialKSJet, List.length_nil, Nat.zero_le, ite_true]

theorem aestronglyMeasurable_finiteRadialKSJet
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) (w : List (Fin 4)) (t : Parameters) :
    AEStronglyMeasurable (Function.uncurry (finiteRadialKSJet n hm P q w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) := by
  by_cases hw : w.length ≤ q
  · rw [finiteRadialKSJet, ite_eq_left hw]
    exact aestronglyMeasurable_guardedRadialKSJet n hm P w t
  · rw [finiteRadialKSJet, ite_eq_right hw]
    exact aestronglyMeasurable_const

/-- The precise estimates still needed for the actual kernel.  Constants
are finite and may depend on the word, base parameter, and cap profile.
All spatial quantifiers are uniform over the whole sphere. -/
structure RadialSchurJetEstimates (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) : Prop where
  domination : ∀ w : List (Fin 4), w.length ≤ q →
    ∀ t ∈ admissibleParameters (n + 1) hm P, ∃ C : ℝ≥0, ∀ θ η,
      ‖radialKSJet n hm P w t θ η‖ₑ ≤ (C : ℝ≥0∞) * radialSchurWeight n θ η
  lipschitz : ∀ w : List (Fin 4), w.length ≤ q →
    ∀ t ∈ admissibleParameters (n + 1) hm P, ∃ C : ℝ≥0,
      ∀ᶠ s in 𝓝 t, ∀ θ η,
        ‖(radialKSJet n hm P w s - radialKSJet n hm P w t) θ η‖ₑ ≤
          (C : ℝ≥0∞) * (‖s - t‖₊ : ℝ≥0∞) * radialSchurWeight n θ η
  quadratic : ∀ w : List (Fin 4), w.length < q →
    ∀ t ∈ admissibleParameters (n + 1) hm P, ∃ C : ℝ≥0,
      ∀ᶠ h in 𝓝 (0 : Parameters), ∀ θ η,
        ‖(radialKSJet n hm P w (t + h) - radialKSJet n hm P w t -
            linearKernel (fun i => radialKSJet n hm P (i :: w) t) h) θ η‖ₑ ≤
          (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * radialSchurWeight n θ η

theorem RadialSchurJetEstimates.finite_domination
    {n : ℕ} {hm : 4 ≤ n + 1} {P : RadialProfiles (n + 1)} {q : ℕ}
    (H : RadialSchurJetEstimates n hm P q) (w : List (Fin 4)) (t : Parameters) :
    ∃ C : ℝ≥0, ∀ θ η,
      ‖finiteRadialKSJet n hm P q w t θ η‖ₑ ≤
        (C : ℝ≥0∞) * radialSchurWeight n θ η := by
  by_cases hw : w.length ≤ q
  · by_cases ht : t ∈ admissibleParameters (n + 1) hm P
    · rw [finiteRadialKSJet_eq n hm P q w hw t ht]
      exact H.domination w hw t ht
    · refine ⟨0, ?_⟩
      intro θ η
      rw [finiteRadialKSJet, ite_eq_left hw,
        guardedRadialKSJet_eq_zero n hm P w t ht]
      simp only [Pi.zero_apply, ENNReal.coe_zero, zero_mul]
      change (‖(0 : EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
        EuclideanSpace ℝ (Finset (Fin (n + 1))))‖₊ : ℝ≥0∞) ≤ 0
      simp
  · refine ⟨0, ?_⟩
    intro θ η
    rw [finiteRadialKSJet, ite_eq_right hw]
    simp only [Pi.zero_apply, ENNReal.coe_zero, zero_mul]
    change (‖(0 : EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))))‖₊ : ℝ≥0∞) ≤ 0
    simp

theorem RadialSchurJetEstimates.finite_lipschitz
    {n : ℕ} {hm : 4 ≤ n + 1} {P : RadialProfiles (n + 1)} {q : ℕ}
    (H : RadialSchurJetEstimates n hm P q) (w : List (Fin 4)) (hw : w.length ≤ q)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 t, ∀ θ η,
      ‖(finiteRadialKSJet n hm P q w s - finiteRadialKSJet n hm P q w t) θ η‖ₑ ≤
        (C : ℝ≥0∞) * (‖s - t‖₊ : ℝ≥0∞) * radialSchurWeight n θ η := by
  obtain ⟨C, hC⟩ := H.lipschitz w hw t ht
  refine ⟨C, ?_⟩
  filter_upwards [hC, (admissibleParameters_isOpen (n + 1) hm P).mem_nhds ht]
    with s hs hst
  simpa only [finiteRadialKSJet_eq n hm P q w hw s hst,
    finiteRadialKSJet_eq n hm P q w hw t ht] using hs

theorem RadialSchurJetEstimates.finite_quadratic
    {n : ℕ} {hm : 4 ≤ n + 1} {P : RadialProfiles (n + 1)} {q : ℕ}
    (H : RadialSchurJetEstimates n hm P q) (w : List (Fin 4)) (hw : w.length < q)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    ∃ C : ℝ≥0, ∀ᶠ h in 𝓝 (0 : Parameters), ∀ θ η,
      ‖(finiteRadialKSJet n hm P q w (t + h) - finiteRadialKSJet n hm P q w t -
          linearKernel (fun i => finiteRadialKSJet n hm P q (i :: w) t) h) θ η‖ₑ ≤
        (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * radialSchurWeight n θ η := by
  obtain ⟨C, hC⟩ := H.quadratic w hw t ht
  have hmem : ∀ᶠ h in 𝓝 (0 : Parameters),
      t + h ∈ admissibleParameters (n + 1) hm P := by
    have hc : Continuous (fun h : Parameters => t + h) := continuous_const.add continuous_id
    have htend : Tendsto (fun h : Parameters => t + h) (𝓝 0) (𝓝 t) := by
      simpa only [add_zero] using hc.tendsto 0
    exact htend ((admissibleParameters_isOpen (n + 1) hm P).mem_nhds ht)
  have hnext : (fun i => finiteRadialKSJet n hm P q (i :: w) t) =
      (fun i => radialKSJet n hm P (i :: w) t) := by
    funext i
    exact finiteRadialKSJet_eq n hm P q (i :: w) (by simpa using hw) t ht
  refine ⟨C, ?_⟩
  filter_upwards [hC, hmem] with h hh hht
  simpa only [finiteRadialKSJet_eq n hm P q w (Nat.le_of_lt hw) (t + h) hht,
    finiteRadialKSJet_eq n hm P q w (Nat.le_of_lt hw) t ht, hnext] using hh

/-- Explicit estimates for the actual finite jets imply operator-norm
C^q regularity of the actual transported singular integral.  All jet
operators and their derivatives are constructed by the Schur theorem. -/
theorem contDiffOn_radialKerzmanSteinFamily_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (H : RadialSchurJetEstimates n hm P q) :
    ContDiffOn ℝ q (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P) := by
  obtain ⟨M, hM⟩ := exists_kerzmanSteinSphereMajorant (n + 1) (by omega)
  apply contDiffOn_of_dominated_lipschitz_quadratic_kernel_jets q
    (admissibleParameters (n + 1) hm P) (admissibleParameters_isOpen (n + 1) hm P)
    (finiteRadialKSJet n hm P q) (aestronglyMeasurable_finiteRadialKSJet n hm P q)
    M _ _ _ (radialKerzmanSteinFamily n hm P) _
  · intro w t
    simpa only [hM] using H.finite_domination w t
  · intro w hw t ht
    simpa only [hM] using H.finite_lipschitz w hw t ht
  · intro w hw t ht
    simpa only [hM] using H.finite_quadratic w hw t ht
  · intro t _ f
    rw [finiteRadialKSJet_nil]
    exact (radialKerzmanSteinFamily_representation n hm P t).ae_eq f

/-- The Cauchy-column regularity and actual resolvent identity have
already been proved, so the same explicit estimates suffice for the
actual Szegő column in the fixed Hilbert space. -/
theorem contDiffOn_radialSzegoColumn_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (H : RadialSchurJetEstimates n hm P q) :
    ContDiffOn ℝ q (fun t => radialBoundaryTransport (n + 1) hm P t
      (szegoKernelL2 ((P).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialSzegoColumn_of_operator n hm P q
    (contDiffOn_radialKerzmanSteinFamily_of_estimates n hm P q H)

/-- Conditional C^q regularity of every actual Clifford coordinate of
the Szegő diagonal; there is no operator-regularity hypothesis left. -/
theorem contDiffOn_radialDiagonal_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) (T : Finset (Fin (n + 1)))
    (H : RadialSchurJetEstimates n hm P q) :
    ContDiffOn ℝ q (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialDiagonal_of_operator n hm P q T
    (contDiffOn_radialKerzmanSteinFamily_of_estimates n hm P q H)

/-- The order required by the proposed fourth-variation calculation,
conditional only on the displayed estimates for the actual finite jets. -/
theorem contDiffOn_radialDiagonal_four_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (T : Finset (Fin (n + 1)))
    (H : RadialSchurJetEstimates n hm P 4) :
    ContDiffOn ℝ 4 (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialDiagonal_of_estimates n hm P 4 T H

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingActualSchurCriterion

open ExistingRadialFamily ExistingLocalizedFamilies ExistingCauchyColumn
open ExistingCauchyRegularity ExistingTransportedKernel ExistingMovingKernel
open ExistingKernelJets ExistingParametricSchur

/-- The actual total operator vanishes outside the admissible region,
because the actual total domain then is the unit ball. -/
theorem radialKerzmanSteinFamily_eq_zero_of_not_mem
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters)
    (ht : t ∉ admissibleParameters (n + 1) hm k) :
    radialKerzmanSteinFamily n hm k t = 0 :=
  ExistingGeneralRadial.radialKerzmanSteinFamily_eq_zero_of_not_mem n hm (profiles (n+1) hm k) t ht

/-- The explicit zeroth jet represents the actual operator for every
parameter and every L² input; integrability is part of the conclusion. -/
theorem radialKerzmanSteinFamily_representation
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    IntegralRepresentation (radialKerzmanSteinFamily n hm k t)
      (guardedRadialKSJet n hm k [] t) :=
  ExistingGeneralRadial.radialKerzmanSteinFamily_representation n hm (profiles (n+1) hm k) t

/-- Only jets through order q are used.  Zero extension in word length
avoids any hypotheses about higher-order kernels. -/
def finiteRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (w : List (Fin 4)) (t : Parameters) :=
  if w.length ≤ q then guardedRadialKSJet n hm k w t else 0

theorem finiteRadialKSJet_eq (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (w : List (Fin 4)) (hw : w.length ≤ q) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) :
    finiteRadialKSJet n hm k q w t = radialKSJet n hm k w t :=
  ExistingGeneralRadial.finiteRadialKSJet_eq n hm (profiles (n+1) hm k) q w hw t ht

theorem finiteRadialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (t : Parameters) :
    finiteRadialKSJet n hm k q [] t = guardedRadialKSJet n hm k [] t :=
  ExistingGeneralRadial.finiteRadialKSJet_nil n hm (profiles (n+1) hm k) q t

theorem aestronglyMeasurable_finiteRadialKSJet
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ) (w : List (Fin 4)) (t : Parameters) :
    AEStronglyMeasurable (Function.uncurry (finiteRadialKSJet n hm k q w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
  ExistingGeneralRadial.aestronglyMeasurable_finiteRadialKSJet n hm (profiles (n+1) hm k) q w t

/-- The precise estimates still needed for the actual kernel.  Constants
are finite and may depend on the word, base parameter, and cap profile.
All spatial quantifiers are uniform over the whole sphere. -/
structure RadialSchurJetEstimates (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ) : Prop where
  domination : ∀ w : List (Fin 4), w.length ≤ q →
    ∀ t ∈ admissibleParameters (n + 1) hm k, ∃ C : ℝ≥0, ∀ θ η,
      ‖radialKSJet n hm k w t θ η‖ₑ ≤ (C : ℝ≥0∞) * radialSchurWeight n θ η
  lipschitz : ∀ w : List (Fin 4), w.length ≤ q →
    ∀ t ∈ admissibleParameters (n + 1) hm k, ∃ C : ℝ≥0,
      ∀ᶠ s in 𝓝 t, ∀ θ η,
        ‖(radialKSJet n hm k w s - radialKSJet n hm k w t) θ η‖ₑ ≤
          (C : ℝ≥0∞) * (‖s - t‖₊ : ℝ≥0∞) * radialSchurWeight n θ η
  quadratic : ∀ w : List (Fin 4), w.length < q →
    ∀ t ∈ admissibleParameters (n + 1) hm k, ∃ C : ℝ≥0,
      ∀ᶠ h in 𝓝 (0 : Parameters), ∀ θ η,
        ‖(radialKSJet n hm k w (t + h) - radialKSJet n hm k w t -
            linearKernel (fun i => radialKSJet n hm k (i :: w) t) h) θ η‖ₑ ≤
          (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * radialSchurWeight n θ η

/-- Plateau estimates are the general estimates at the plateau profiles.
Keep the historical structure and projection names for API compatibility. -/
theorem RadialSchurJetEstimates.toGeneral
    {n : ℕ} {hm : 4 ≤ n + 1} {k q : ℕ}
    (H : RadialSchurJetEstimates n hm k q) :
    ExistingGeneralRadial.RadialSchurJetEstimates n hm (profiles (n+1) hm k) q :=
  ⟨H.domination, H.lipschitz, H.quadratic⟩

theorem RadialSchurJetEstimates.finite_domination
    {n : ℕ} {hm : 4 ≤ n + 1} {k q : ℕ}
    (H : RadialSchurJetEstimates n hm k q) (w : List (Fin 4)) (t : Parameters) :
    ∃ C : ℝ≥0, ∀ θ η,
      ‖finiteRadialKSJet n hm k q w t θ η‖ₑ ≤
        (C : ℝ≥0∞) * radialSchurWeight n θ η :=
  ExistingGeneralRadial.RadialSchurJetEstimates.finite_domination H.toGeneral w t

theorem RadialSchurJetEstimates.finite_lipschitz
    {n : ℕ} {hm : 4 ≤ n + 1} {k q : ℕ}
    (H : RadialSchurJetEstimates n hm k q) (w : List (Fin 4)) (hw : w.length ≤ q)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 t, ∀ θ η,
      ‖(finiteRadialKSJet n hm k q w s - finiteRadialKSJet n hm k q w t) θ η‖ₑ ≤
        (C : ℝ≥0∞) * (‖s - t‖₊ : ℝ≥0∞) * radialSchurWeight n θ η :=
  ExistingGeneralRadial.RadialSchurJetEstimates.finite_lipschitz H.toGeneral w hw t ht

theorem RadialSchurJetEstimates.finite_quadratic
    {n : ℕ} {hm : 4 ≤ n + 1} {k q : ℕ}
    (H : RadialSchurJetEstimates n hm k q) (w : List (Fin 4)) (hw : w.length < q)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    ∃ C : ℝ≥0, ∀ᶠ h in 𝓝 (0 : Parameters), ∀ θ η,
      ‖(finiteRadialKSJet n hm k q w (t + h) - finiteRadialKSJet n hm k q w t -
          linearKernel (fun i => finiteRadialKSJet n hm k q (i :: w) t) h) θ η‖ₑ ≤
        (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * radialSchurWeight n θ η :=
  ExistingGeneralRadial.RadialSchurJetEstimates.finite_quadratic H.toGeneral w hw t ht

/-- Explicit estimates for the actual finite jets imply operator-norm
C^q regularity of the actual transported singular integral.  All jet
operators and their derivatives are constructed by the Schur theorem. -/
theorem contDiffOn_radialKerzmanSteinFamily_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (H : RadialSchurJetEstimates n hm k q) :
    ContDiffOn ℝ q (radialKerzmanSteinFamily n hm k)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialKerzmanSteinFamily_of_estimates n hm (profiles (n+1) hm k) q H.toGeneral

/-- The Cauchy-column regularity and actual resolvent identity have
already been proved, so the same explicit estimates suffice for the
actual Szegő column in the fixed Hilbert space. -/
theorem contDiffOn_radialSzegoColumn_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (H : RadialSchurJetEstimates n hm k q) :
    ContDiffOn ℝ q (fun t => radialBoundaryTransport (n + 1) hm k t
      (szegoKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialSzegoColumn_of_estimates n hm (profiles (n+1) hm k) q H.toGeneral

/-- Conditional C^q regularity of every actual Clifford coordinate of
the Szegő diagonal; there is no operator-regularity hypothesis left. -/
theorem contDiffOn_radialDiagonal_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ) (T : Finset (Fin (n + 1)))
    (H : RadialSchurJetEstimates n hm k q) :
    ContDiffOn ℝ q (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialDiagonal_of_estimates n hm (profiles (n+1) hm k) q T H.toGeneral

/-- The order required by the proposed fourth-variation calculation,
conditional only on the displayed estimates for the actual finite jets. -/
theorem contDiffOn_radialDiagonal_four_of_estimates
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (T : Finset (Fin (n + 1)))
    (H : RadialSchurJetEstimates n hm k 4) :
    ContDiffOn ℝ 4 (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialDiagonal_four_of_estimates n hm (profiles (n+1) hm k) T H.toGeneral

end CliffordAnalysis.SzegoDiagonals.ExistingActualSchurCriterion
