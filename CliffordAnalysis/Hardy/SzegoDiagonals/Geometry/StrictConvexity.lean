/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.PlateauDiagonal
public import ClassicalAnalysis.SzegoDiagonals.Geometry.StrictConvexity

@[expose] public section

/-!
# Strict convexity of the actual small radial perturbations

Use the already proved uniform spatial Taylor remainder and inverse
Lipschitz bound for the actual ambient radial map F. If u,v lie in the
closed unit ball, a,b>0, a+b=1, put w=a u+b v and q=F^{-1}(a F(u)+b F(v)).
The Taylor linear terms at w cancel exactly. With C the uniform
quadratic remainder constant and L the perturbation Lipschitz constant,

  (1-L) ||q-w|| <= C a b ||u-v||².

The Euclidean ball has a quantitative interior margin
||w|| <= 1 - a b ||u-v||²/2. Thus L <= 1/2 and C <= 1/8
imply ||q|| < 1 whenever u != v. This proves the strict convexity of
the closure of the genuine domain, including segments with boundary
endpoints, without relying on a curvature-stability assertion.

For fixed profiles every spatial derivative of the actual displacement
is a linear combination of the fixed profile-field derivatives, with
operator norm uniformly O(||t||) on every compact set.

Clifford-free, the strict convexity of the closures:
`ClassicalAnalysis/SzegoDiagonals/Geometry/StrictConvexity.lean`.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperConvexity

open ClassicalAnalysis.SzegoDiagonals.ExistingPaperConvexity

open ExistingRadialFamily ExistingRadialJacobian ExistingRadialCancellation
open ExistingKernelCancellation ExistingUniformRemainder
open ExistingLocalizedFamilies ExistingPaperEqualAmplitude ExistingPaperSymmetryConclusion
open ExistingPaperQuantitative ExistingLowerBound

variable {m : ℕ}

theorem eventually_strictConvex_equalAmplitude (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      StrictConvex ℝ (closure (paperDomain n hm k (equalAmplitude s)).inner) := by
  let P := profiles (n+1) hm k
  have hs0 : ∀ᶠ s : ℝ in 𝓝 0,
      (P.lipSum (equalAmplitude s) : ℝ) ≤ 1/2 ∧
        ‖equalAmplitude s‖ * remainderBound P ≤ 1/8 :=
    tendsto_equalAmplitude_zero (eventually_small_profiles P)
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (P.lipSum (equalAmplitude s) : ℝ) ≤ 1/2 ∧
        ‖equalAmplitude s‖ * remainderBound P ≤ 1/8 :=
    hs0.filter_mono nhdsWithin_le_nhds
  filter_upwards [hs] with s h
  exact radialDomain_strictConvex_closure _ _ h.1 h.2

/-- The actual spatial displacement is exactly the profile field. -/
theorem radial_displacement_eq (P : RadialProfiles m) (t : Parameters) :
    (fun x => radialPosition P t x - x) = P.field t := by
  funext x
  rw [radialPosition_eq_add_field]
  abel

/-- Uniform bounds in every ambient C^q seminorm on every compact set.
This implies smooth convergence of the radial parametrizations to the
identity as the shape parameters tend to zero. -/
theorem uniform_iteratedFDeriv_displacement_bound (P : RadialProfiles m)
    (q : ℕ) (K : Set (Ambient m)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Parameters) (x : Ambient m), x ∈ K →
      ‖iteratedFDeriv ℝ q (fun y => radialPosition P t y-y) x‖ ≤ C * ‖t‖ := by
  classical
  have hbound (i : Fin 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ q (P.vectorField i) x‖ ≤ M := by
    have hc : Continuous (fun x => ‖iteratedFDeriv ℝ q (P.vectorField i) x‖) :=
      ((P.smooth_vectorField i).continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M,hM⟩ := hK.bddAbove_image hc.continuousOn
    refine ⟨max M 0,le_max_right _ _,fun x hx => ?_⟩
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  choose M hM using hbound
  refine ⟨∑ i : Fin 4, M i,Finset.sum_nonneg (fun i _ => (hM i).1),?_⟩
  intro t x hx
  rw [radial_displacement_eq]
  unfold RadialProfiles.field
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => ((P.smooth_vectorField i).const_smul (t i)).contDiffAt.of_le (by simp))]
  have hderiv (i : Fin 4) :
      iteratedFDeriv ℝ q (fun y => t i • P.vectorField i y) x =
        t i • iteratedFDeriv ℝ q (P.vectorField i) x :=
    iteratedFDeriv_const_smul_apply' ((P.smooth_vectorField i).contDiffAt.of_le (by simp))
  rw [Finset.sum_congr rfl (fun i _ => hderiv i)]
  calc
    _ ≤ ∑ i : Fin 4, ‖t i • iteratedFDeriv ℝ q (P.vectorField i) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, M i * ‖t‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,mul_comm]
      exact mul_le_mul ((hM i).2 x hx) (norm_le_pi_norm t i)
        (norm_nonneg _) (hM i).1
    _ = _ := by rw [Finset.sum_mul]

/-- Each compact-set seminorm tends to zero uniformly, in the quantified
epsilon formulation. No fixed spatial order or compact set is assumed. -/
theorem eventually_small_all_spatial_derivatives (P : RadialProfiles m)
    (q : ℕ) (K : Set (Ambient m)) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : Parameters in 𝓝 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ q (fun y => radialPosition P t y-y) x‖ < ε := by
  obtain ⟨C,_,hC⟩ := uniform_iteratedFDeriv_displacement_bound P q K hK
  have hc : ContinuousAt (fun t : Parameters => C * ‖t‖) 0 :=
    (continuous_const.mul continuous_norm).continuousAt
  have hs : ∀ᶠ t : Parameters in 𝓝 0, C*‖t‖ < ε :=
    hc (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hs] with t ht
  exact fun x hx => (hC t x hx).trans_lt ht

/-- Combine the actual equal-amplitude theorem, strict convexity of the
closure and the reciprocal-area inequality for the plateau sequence. -/
theorem eventual_strictlyConvex_paper_counterexample (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      let t := equalAmplitude s
      let D := paperDomain n hm k t
      StrictConvex ℝ (closure D.inner) ∧
      equalAmplitude s ∈ ExistingCauchyRegularity.admissibleParameters (n+1) hm k ∧
      (0 : EuclideanPoint (n+1)) ∈ domainInner D ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧
        b = paperGradeFour n hm k t ∧
        1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
        paperDiagonal n hm k t =
          a • (1 : EuclideanCliffordAlgebra (n+1)) +
          b • ExistingPaperDiagonalForm.bladeFour (n+1) hm := by
  filter_upwards [eventual_paper_twoComponent n hm] with k hk
  filter_upwards [hk,eventually_strictConvex_equalAmplitude n hm k] with s hs hconv
  obtain ⟨hadm,a,b,hb,hpos,hlt,hform⟩ := hs
  dsimp only
  refine ⟨hconv,hadm,paperDomain_zero_inner n hm k _,a,b,hpos,hlt,hb,?_,hform⟩
  rw [← surface_area_eq_boundary]
  have h := twoComponent_quantitative_lower_bound hm (paperDomain n hm k (equalAmplitude s))
    (paperDomain_zero_inner n hm k _) hform
  simpa only [abs_of_pos hpos] using h

end CliffordAnalysis.SzegoDiagonals.ExistingPaperConvexity
