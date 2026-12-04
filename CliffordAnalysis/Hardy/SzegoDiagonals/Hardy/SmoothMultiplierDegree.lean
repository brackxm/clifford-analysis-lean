/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.SmoothMultiplierCasimir
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Projected smooth multipliers on the actual Hardy degree domains

For f in the Hardy degree domain of order 2s+2, take its actual
orthogonal homogeneous monogenic expansion. The preceding Casimir
estimate makes the s-th positive Casimir of each smooth product
absolutely summable in L², using the two extra weights and the
convergent reciprocal-square series. Passing each homogeneous
projection through the two norm-convergent sums identifies the
weighted projections of the genuine multiplied vector.

This proves the useful, non-sharp domain mapping
    P0 M_h : H_{2s+2} -> H_s.
In particular the intersection of ALL finite degree domains is
invariant. No smooth extension of f across the sphere is needed.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree

open ExistingSmoothMultiplierCasimir ExistingSphereGradientIBP
open ExistingEulerianTransportCorrection ExistingAbelRegularity
open ExistingMonogenicReproduction ExistingLocalizedFamilies

theorem hasSum_hardy_modes {m : ℕ} (f : CliffordSphereL2 m) (hf : f ∈ hardyL2 m) :
    HasSum (fun d : ℕ => (sphericalDiracPiece m (.inl d)).starProjection f) f := by
  refine (hasSum_sphericalMonogenicProjection_add f).congr_fun fun d => ?_
  change (sphericalDiracPiece m (.inl d)).starProjection f =
    (sphericalDiracPiece m (.inl d)).starProjection f +
    (sphericalDiracPiece m (.inr d)).starProjection f
  rw [starProjection_inr_eq_zero_of_mem_hardyL2 hf,add_zero]

theorem summable_reciprocal_degree_sq :
    Summable (fun d : ℕ => 1 / (1+(d : ℝ))^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  have hs := (summable_nat_add_iff 1).2 h
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hs

/-- No extra degree is needed beyond the 2s Casimir order: orthogonal
summation occurs before multiplication, and the finite Leibniz expansion
preserves convergence. All positive Hardy spectral coefficients are
still identified with the actual projected multiplier. -/
theorem exists_smoothMultiplier_casimir_majorant_no_loss (hm : 3 ≤ m) (s t : ℕ)
    (hst : 2*s ≤ t) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f w : CliffordSphereL2 m), f ∈ hardyL2 m →
      (f,w) ∈ diagonalGraph m (degreeWeight m t) →
      ∃ Q : CliffordSphereL2 m, ‖Q‖ ≤ C*‖w‖ ∧ ∀ d : ℕ,
        (sphericalDiracPiece m (.inl d)).starProjection Q =
          (1+(d : ℝ)*(d+m-2))^s •
            (sphericalDiracPiece m (.inl d)).starProjection
              (scalarMultiplier (scalarBoundary h) f) := by
  classical
  obtain ⟨K,hK,hbound₀⟩ := exists_degreeSeriesBound_rotationWord_casimir hm s [] h
  have hbound : DegreeSeriesBound (2*s)
      (fun P => traceLinear m (casimirIterate s (smoothProduct h (polyFn P)))) K := by
    simpa only [rotationWord,LinearMap.id_apply,List.length_nil,add_zero] using hbound₀
  refine ⟨K,hK,?_⟩
  intro f w hH hw
  rw [mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum] at hw
  have hmode (d : ℕ) : ∃ P : CliffordPolynomial m,
      P ∈ homogeneousMonogenicSubmodule m d ∧
      sphereRestrictL2 m P = (sphericalDiracPiece m (.inl d)).starProjection f :=
    (sphericalDiracPiece m (.inl d)).starProjection_apply_mem f
  choose P hP hPproj using hmode
  have hPharm (d : ℕ) : P d ∈ homogeneousHarmonicSubmodule m d := by
    obtain ⟨hhom,hmono⟩ := (mem_homogeneousMonogenicSubmodule (P d)).mp (hP d)
    exact (mem_homogeneousHarmonicSubmodule _).mpr
      ⟨hhom,PolynomialMonogenic.polynomialHarmonic _ hmono⟩
  let M := scalarMultiplier (scalarBoundary h)
  let q (d : ℕ) := traceLinear m (casimirIterate s (smoothProduct h (polyFn (P d))))
  let b (d : ℕ) : ℝ := ‖(sphericalDiracPiece m (.inl d)).starProjection w‖
  have hwH : w ∈ hardyL2 m := by
    apply mem_hardyL2_of_forall_inr
    intro d
    rw [hw.2,starProjection_inr_eq_zero_of_mem_hardyL2 hH,smul_zero]
  have hb : HasSum (fun d => b d ^ 2) (‖w‖ ^ 2) := by
    refine (hasSum_norm_sq_sphericalMonogenicProjection_add w).congr_fun fun d => ?_
    change ‖(sphericalDiracPiece m (.inl d)).starProjection w‖ ^ 2 =
      ‖(sphericalDiracPiece m (.inl d)).starProjection w‖ ^ 2 +
        ‖(sphericalDiracPiece m (.inr d)).starProjection w‖ ^ 2
    rw [starProjection_inr_eq_zero_of_mem_hardyL2 hwH,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
  have hweight (d : ℕ) : (1+(d : ℝ))^(2*s) * ‖sphereRestrictL2 m (P d)‖ ≤ b d := by
    change _ ≤ ‖(sphericalDiracPiece m (.inl d)).starProjection w‖
    rw [hw.2,degreeWeight_inl,← hPproj d,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+(d : ℝ))^t)]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hst) (norm_nonneg _)
  obtain ⟨Q,hqsum,hQnorm⟩ := hbound P b ‖w‖ hPharm (norm_nonneg _) hb hweight
  have hfSum : HasSum (fun d => sphereRestrictL2 m (P d)) f :=
    (hasSum_hardy_modes f hH).congr_fun hPproj
  let c (d : ℕ) := (1+(d : ℝ)*(d+m-2))^s
  have hqproj (a d : ℕ) :
      (sphericalDiracPiece m (.inl d)).starProjection (q a) =
        c d • (sphericalDiracPiece m (.inl d)).starProjection (M (sphereRestrictL2 m (P a))) := by
    let F := smoothProduct h (polyFn (P a))
    have hF := starProjection_casimirPower_inl s d F.1 F.2
    rw [← traceLinear_casimirIterate s F] at hF
    change (sphericalDiracPiece m (.inl d)).starProjection (q a) =
      c d • (sphericalDiracPiece m (.inl d)).starProjection (traceLinear m F) at hF
    dsimp only [F] at hF
    rw [traceLinear_product_eq_multiplier,traceLinear_polyFn] at hF
    exact hF
  have hQproj (d : ℕ) :
      (sphericalDiracPiece m (.inl d)).starProjection Q =
        c d • (sphericalDiracPiece m (.inl d)).starProjection (M f) := by
    let D := (sphericalDiracPiece m (.inl d)).starProjection
    have hleft := hqsum.mapL D
    have hright := ((hfSum.mapL M).mapL D).const_smul (c d)
    have hright' : HasSum (fun a => D (q a)) (c d • D (M f)) :=
      hright.congr_fun fun a => hqproj a d
    exact hleft.unique hright'
  exact ⟨Q,hQnorm,hQproj⟩

/-- Compatibility form of the former estimate with one extra degree. -/
theorem exists_smoothMultiplier_casimir_majorant_of_le (hm : 3 ≤ m) (s t : ℕ)
    (hst : 2*s+1 ≤ t) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f w : CliffordSphereL2 m), f ∈ hardyL2 m →
      (f,w) ∈ diagonalGraph m (degreeWeight m t) →
      ∃ Q : CliffordSphereL2 m, ‖Q‖ ≤ C*‖w‖ ∧ ∀ d : ℕ,
        (sphericalDiracPiece m (.inl d)).starProjection Q =
          (1+(d : ℝ)*(d+m-2))^s •
            (sphericalDiracPiece m (.inl d)).starProjection
              (scalarMultiplier (scalarBoundary h) f) := by
  exact exists_smoothMultiplier_casimir_majorant_no_loss hm s t (by omega) h

/-- The actual spectral expansion produces a Casimir majorant Q
whose norm is bounded by a fixed constant times the input weighted
component. The constant is independent of the Hardy input. -/
theorem exists_smoothMultiplier_casimir_majorant (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f w : CliffordSphereL2 m), f ∈ hardyL2 m →
      (f,w) ∈ diagonalGraph m (degreeWeight m (2*s+2)) →
      ∃ Q : CliffordSphereL2 m, ‖Q‖ ≤ C*‖w‖ ∧ ∀ d : ℕ,
        (sphericalDiracPiece m (.inl d)).starProjection Q =
          (1+(d : ℝ)*(d+m-2))^s •
            (sphericalDiracPiece m (.inl d)).starProjection
              (scalarMultiplier (scalarBoundary h) f) := by
  exact exists_smoothMultiplier_casimir_majorant_of_le hm s (2*s+2) (by omega) h

/-- On each Hardy mode the positive Casimir weight dominates the degree
weight. The same norm inequality controls domain membership and the graph norm. -/
theorem norm_degree_smul_le_casimir_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hm : 3 ≤ m) (s d : ℕ) (v : E) :
    ‖(1+(d : ℝ))^s • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖ := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbase : 1+(d : ℝ) ≤ 1+(d : ℝ)*(d+m-2) := by
    nlinarith [mul_nonneg hd (show 0 ≤ (d : ℝ)+m-3 by linarith)]
  have ha : 0 ≤ 1+(d : ℝ) := by positivity
  have hb := ha.trans hbase
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha _),
    abs_of_nonneg (pow_nonneg hb _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hbase s) (norm_nonneg _)

/-- In dimension at least four, one positive Casimir power dominates
two degree powers, with constant one. -/
theorem norm_even_degree_smul_le_casimir_smul {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : 4 ≤ m) (s d : ℕ) (v : E) :
    ‖(1+(d : ℝ))^(2*s) • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖ := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbase : (1+(d : ℝ))^2 ≤ 1+(d : ℝ)*(d+m-2) := by
    nlinarith [mul_nonneg hd (show 0 ≤ (m : ℝ)-4 by linarith)]
  have ha : 0 ≤ (1+(d : ℝ))^2 := sq_nonneg _
  have hb := ha.trans hbase
  rw [pow_mul]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha _),
    abs_of_nonneg (pow_nonneg hb _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hbase s) (norm_nonneg _)

/-- A majorant for the positive-degree modes of a vector also bounds
the weighted modes of its actual Hardy projection. The negative modes
vanish. The same comparison supplies both domain membership and the
quantitative norm estimate after lifting to the graph. -/
theorem norm_weighted_hardyProjection_le_of_majorant
    {m : ℕ} (k : ℕ) (g Q : CliffordSphereL2 m) (c : ℕ → ℝ)
    (hcmp : ∀ (d : ℕ) (v : CliffordSphereL2 m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖c d • v‖)
    (hQ : ∀ d : ℕ, (sphericalDiracPiece m (.inl d)).starProjection Q =
      c d • (sphericalDiracPiece m (.inl d)).starProjection g)
    (j : ℕ ⊕ ℕ) :
    ‖degreeWeight m k j •
      (sphericalDiracPiece m j).starProjection (hardyProjection m g)‖ ≤
      ‖(sphericalDiracPiece m j).starProjection Q‖ := by
  cases j with
  | inr d =>
      have hp : hardyProjection m g ∈ hardyL2 m :=
        (hardyL2 m).starProjection_apply_mem g
      rw [starProjection_inr_eq_zero_of_mem_hardyL2 hp, smul_zero, norm_zero]
      exact norm_nonneg _
  | inl d =>
      rw [degreeWeight_inl, starProjection_inl_hardyProjection, hQ]
      exact hcmp d _

/-- Domain mapping whenever the requested output weight is dominated
by the available Casimir weight. This separates the analytic majorant
from its scalar comparison. -/
theorem hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison_no_loss
    (hm : 3 ≤ m) (s t k : ℕ) (hst : 2*s ≤ t)
    (hcmp : ∀ (d : ℕ) (v : CliffordSphereL2 m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m t)) :
    hardyProjection m (scalarMultiplier (scalarBoundary h) f) ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m k) := by
  let M := scalarMultiplier (scalarBoundary h)
  let w := diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (degreeWeight m t) ⟨f,hf⟩
  have hw : (f,w) ∈ diagonalGraph m (degreeWeight m t) :=
    (mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum).2
      ⟨hf,fun j => starProjection_diagonalOperator
        sphericalDiracPiece_isHilbertSum.OrthogonalFamily
        (degreeWeight m t) ⟨f,hf⟩ j⟩
  obtain ⟨K,hK,hmajor⟩ := exists_smoothMultiplier_casimir_majorant_no_loss hm s t hst h
  obtain ⟨Q,hQ,hQproj⟩ := hmajor f w hH hw
  exact mem_diagonalDomain_of_projection_majorant (degreeWeight m k)
    (norm_weighted_hardyProjection_le_of_majorant k (M f) Q
      (fun d => (1+(d : ℝ)*(d+m-2))^s) hcmp hQproj)

/-- Compatibility at the previously used input weight. -/
theorem hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison
    (hm : 3 ≤ m) (s t k : ℕ) (hst : 2*s+1 ≤ t)
    (hcmp : ∀ (d : ℕ) (v : CliffordSphereL2 m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m t)) :
    hardyProjection m (scalarMultiplier (scalarBoundary h) f) ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m k) := by
  exact hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison_no_loss
    hm s t k (by omega) hcmp h f hH hf

/-- Domain mapping with any input weight at least 2s+1. -/
theorem hardyProjection_scalarMultiplier_mem_degreeDomain_of_le
    (hm : 3 ≤ m) (s t : ℕ) (hst : 2*s+1 ≤ t) (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m t)) :
    hardyProjection m (scalarMultiplier (scalarBoundary h) f) ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m s) := by
  exact hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison hm s t s hst
    (fun d v => norm_degree_smul_le_casimir_smul hm s d v) h f hH hf

/-- Almost lossless regularity at even degree levels in dimension at least four. -/
theorem hardyProjection_scalarMultiplier_mem_even_degreeDomain
    (hm : 4 ≤ m) (s t : ℕ) (hst : 2*s+1 ≤ t) (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m t)) :
    hardyProjection m (scalarMultiplier (scalarBoundary h) f) ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m (2*s)) := by
  exact hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison (by omega) s t (2*s) hst
    (fun d v => norm_even_degree_smul_le_casimir_smul hm s d v) h f hH hf

/-- The actual projected smooth multiplier maps the (2s+2)-degree
domain into the s-degree domain. This suffices for all finite weights
of the actual recursively constructed Eulerian jets. -/
theorem hardyProjection_scalarMultiplier_mem_degreeDomain
    (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m (2*s+2))) :
    hardyProjection m (scalarMultiplier (scalarBoundary h) f) ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m s) := by
  exact hardyProjection_scalarMultiplier_mem_degreeDomain_of_le hm s (2*s+2) (by omega) h f hH hf

/-- Intersection of all genuine finite Hardy degree domains. -/
def RapidHardy (m : ℕ) (f : CliffordSphereL2 m) : Prop :=
  f ∈ hardyL2 m ∧ ∀ s : ℕ, f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s)

theorem RapidHardy.add {m : ℕ} {f g : CliffordSphereL2 m}
    (hf : RapidHardy m f) (hg : RapidHardy m g) : RapidHardy m (f+g) :=
  ⟨(hardyL2 m).add_mem hf.1 hg.1,fun s => (diagonalDomain _ _).add_mem (hf.2 s) (hg.2 s)⟩

theorem RapidHardy.neg {m : ℕ} {f : CliffordSphereL2 m}
    (hf : RapidHardy m f) : RapidHardy m (-f) :=
  ⟨(hardyL2 m).neg_mem hf.1,fun s => (diagonalDomain _ _).neg_mem (hf.2 s)⟩

theorem RapidHardy.sub {m : ℕ} {f g : CliffordSphereL2 m}
    (hf : RapidHardy m f) (hg : RapidHardy m g) : RapidHardy m (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem RapidHardy.smul {m : ℕ} {f : CliffordSphereL2 m}
    (hf : RapidHardy m f) (a : ℝ) : RapidHardy m (a • f) :=
  ⟨(hardyL2 m).smul_mem a hf.1,fun s => (diagonalDomain _ _).smul_mem a (hf.2 s)⟩

theorem rapidHardy_projectedMultiplier (hm : 3 ≤ m) (h : SmoothFn m ℝ)
    (f : CliffordSphereL2 m) (hf : RapidHardy m f) :
    RapidHardy m (hardyProjection m (scalarMultiplier (scalarBoundary h) f)) :=
  ⟨(hardyL2 m).starProjection_apply_mem _,fun s =>
    hardyProjection_scalarMultiplier_mem_degreeDomain hm s h f hf.1 (hf.2 (2*s+2))⟩

end CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingSmoothMultiplierDegree
open ExistingEulerianTransportCorrection

/-- Projection of the cap multiplier onto the actual Hardy space. -/
def projectedCapMultiplier (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) : CliffordSphereL2 (n+1) :=
  hardyProjection (n+1) (capMultiplier n hm Pprof i f)

theorem rapidHardy_projectedCapMultiplier
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    RapidHardy (n+1) (projectedCapMultiplier n hm Pprof i f) := by
  let h : ExistingSmoothMultiplierCasimir.SmoothFn (n+1) ℝ :=
    ⟨(Pprof).bump i,(Pprof).smooth i⟩
  exact rapidHardy_projectedMultiplier (by omega) h f hf

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree

open ExistingSmoothMultiplierCasimir ExistingSphereGradientIBP
open ExistingEulerianTransportCorrection ExistingAbelRegularity
open ExistingMonogenicReproduction ExistingLocalizedFamilies

/-- The Hardy projection of multiplication by the `i`-th cap profile of cap index `k`. -/
def projectedCapMultiplier (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) : CliffordSphereL2 (n+1) :=
  hardyProjection (n+1) (capMultiplier n hm k i f)

theorem rapidHardy_projectedCapMultiplier
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    RapidHardy (n+1) (projectedCapMultiplier n hm k i f) :=
  ExistingGeneralRadial.rapidHardy_projectedCapMultiplier n hm (profiles (n+1) hm k) i f hf

end CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree
