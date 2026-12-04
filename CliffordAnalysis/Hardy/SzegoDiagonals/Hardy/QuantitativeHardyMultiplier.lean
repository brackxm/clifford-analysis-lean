/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.SmoothMultiplierDegree

@[expose] public section

/-!
# Quantitative projected multipliers on the actual Hardy graph scale

The earlier Casimir proof is strengthened here by retaining its uniform
majorant constant. The resulting graph norm bound has the same finite
loss 2s+2 -> s, sufficient for a four-operator chain. No assertion
of sharp Sobolev boundedness or of bounded N on bare L² is needed.


-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingQuantitativeHardyMultiplier

open ExistingAbelRegularity ExistingDegreeScale
open ExistingSmoothMultiplierDegree ExistingSmoothMultiplierCasimir
open ExistingSphereGradientIBP ExistingEulerianTransportCorrection
open ExistingMonogenicReproduction ExistingLocalizedFamilies

/-- The Clifford-valued `L²` space of the unit sphere `S^{m-1}`. -/
abbrev Sph (m : ℕ) := CliffordSphereL2 m
/-- The graph of the degree weight of order `s` on the Hardy space of the sphere, with the graph
norm. -/
abbrev G (m s : ℕ) := hardyDegreeGraph m s

/-- Each graph vector carries its exact projected spectral identity. -/
theorem graph_spec {m s : ℕ} (f : G m s) :
    f.1.1 ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s) ∧
      ∀ j, (sphericalDiracPiece m j).starProjection f.1.2 =
        degreeWeight m s j • (sphericalDiracPiece m j).starProjection f.1.1 :=
  (mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum).1 f.2.1

/-- A norm inequality can be checked on the complete family of
actual orthogonal projections, by Parseval. -/
theorem norm_le_of_projection_norm_le {m : ℕ} (f g : Sph m)
    (h : ∀ j, ‖(sphericalDiracPiece m j).starProjection f‖ ≤
      ‖(sphericalDiracPiece m j).starProjection g‖) : ‖f‖ ≤ ‖g‖ := by
  have hf := hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum f
  have hg := hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum g
  have hh := hf.summable.tsum_le_tsum (fun j => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
    hg.summable
  rw [hf.tsum_eq,hg.tsum_eq] at hh
  exact (sq_le_sq₀ (norm_nonneg f) (norm_nonneg g)).mp hh

theorem degreeWeight_one_le (m s : ℕ) (j : ℕ ⊕ ℕ) : 1 ≤ degreeWeight m s j := by
  unfold degreeWeight
  exact one_le_pow₀ (by linarith [abs_nonneg (sphericalDiracEigenvalue m j)])

theorem norm_graph_first_le_second {m s : ℕ} (f : G m s) : ‖f.1.1‖ ≤ ‖f.1.2‖ := by
  apply norm_le_of_projection_norm_le
  intro j
  rw [(graph_spec f).2,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ((zero_le_one).trans (degreeWeight_one_le m s j))]
  exact le_mul_of_one_le_left (norm_nonneg _) (degreeWeight_one_le m s j)

/-- The weighted component dominates the first component, so the
actual product graph norm is exactly its weighted norm. -/
theorem norm_graph_eq_second {m s : ℕ} (f : G m s) : ‖f‖ = ‖f.1.2‖ := by
  change max ‖f.1.1‖ ‖f.1.2‖ = _
  exact max_eq_right (norm_graph_first_le_second f)

/-- Graph lifts with the exact weighted second component. -/
def liftGraph {m : ℕ} (s : ℕ) (f : Sph m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s)) : G m s := by
  let w := diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (degreeWeight m s) ⟨f,hf⟩
  have hw (j : ℕ ⊕ ℕ) : (sphericalDiracPiece m j).starProjection w =
      degreeWeight m s j • (sphericalDiracPiece m j).starProjection f :=
    starProjection_diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
      (degreeWeight m s) ⟨f,hf⟩ j
  have hW : w ∈ hardyL2 m := by
    apply mem_hardyL2_of_forall_inr
    intro j
    rw [hw,starProjection_inr_eq_zero_of_mem_hardyL2 hH,smul_zero]
  exact ⟨(f,w),(mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum).2
    ⟨hf,hw⟩,hH,hW⟩

theorem liftGraph_first {m : ℕ} (s : ℕ) (f : Sph m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s)) :
    (liftGraph s f hH hf).1.1 = f := rfl

/-- Uniqueness of the weighted component, so equality of graph
vectors is reduced to equality of the underlying actual L² vectors. -/
theorem graph_ext_first {m s : ℕ} {f g : G m s} (h : f.1.1 = g.1.1) : f = g := by
  apply Subtype.ext
  apply Prod.ext h
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  rw [(graph_spec f).2,(graph_spec g).2,h]

/-- Linearity of a graph-valued lifting is determined by its actual
first component. This does not assert boundedness of the underlying
unbounded degree operator; the supplied linear map acts on L². -/
theorem graphValue_map_add_of_first {m s t : ℕ}
    (F : G m t → G m s) (A : Sph m →ₗ[ℝ] Sph m)
    (h : ∀ f, (F f).1.1 = A f.1.1) (f g : G m t) :
    F (f + g) = F f + F g := by
  apply graph_ext_first
  change (F (f+g)).1.1 = (F f).1.1 + (F g).1.1
  rw [h, h, h]
  exact A.map_add _ _

theorem graphValue_map_smul_of_first {m s t : ℕ}
    (F : G m t → G m s) (A : Sph m →ₗ[ℝ] Sph m)
    (h : ∀ f, (F f).1.1 = A f.1.1) (a : ℝ) (f : G m t) :
    F (a • f) = a • F f := by
  apply graph_ext_first
  change (F (a • f)).1.1 = a • (F f).1.1
  rw [h, h]
  exact A.map_smul a _

/-- The actual spectral expansion produces a Casimir majorant Q
whose norm is bounded by a fixed constant times the input weighted
component. The constant is independent of the Hardy input. -/
theorem exists_multiplier_casimir_majorant (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f w : Sph m), f ∈ hardyL2 m →
      (f,w) ∈ diagonalGraph m (degreeWeight m (2*s+2)) →
      ∃ Q : Sph m, ‖Q‖ ≤ C*‖w‖ ∧ ∀ d : ℕ,
        (sphericalDiracPiece m (.inl d)).starProjection Q =
          (1+(d : ℝ)*(d+m-2))^s •
            (sphericalDiracPiece m (.inl d)).starProjection
              (scalarMultiplier (scalarBoundary h) f) := by
  exact exists_smoothMultiplier_casimir_majorant hm s h

/-- Lift the actual projected multiplier for arbitrary admissible graph levels. -/
def multiplierGraphValueOfComparisonNoLoss (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) (f : G m t) : G m k :=
  liftGraph k (hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1))
    ((hardyL2 m).starProjection_apply_mem _)
    (hardyProjection_scalarMultiplier_mem_degreeDomain_of_comparison_no_loss hm s t k hst hcmp
      h f.1.1 f.2.2.1 (graph_spec f).1)

/-- The Hardy projection of the multiplication by a smooth scalar `h`, as a linear map from the
degree graph of order `t` to that of order `k`, given `2s ≤ t` and the degree comparison. -/
def multiplierGraphLinearOfComparisonNoLoss (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) : G m t →ₗ[ℝ] G m k where
  toFun := multiplierGraphValueOfComparisonNoLoss hm s t k hst hcmp h
  map_add' := graphValue_map_add_of_first
    (multiplierGraphValueOfComparisonNoLoss hm s t k hst hcmp h)
    ((hardyProjection m).comp (scalarMultiplier (scalarBoundary h))).toLinearMap
    (fun _ => rfl)
  map_smul' := graphValue_map_smul_of_first
    (multiplierGraphValueOfComparisonNoLoss hm s t k hst hcmp h)
    ((hardyProjection m).comp (scalarMultiplier (scalarBoundary h))).toLinearMap
    (fun _ => rfl)

/-- The Hardy projection of `h f` in the degree graph of order `k`, for `f` in the graph of order
`t ≥ 2s + 1`, given the degree comparison. -/
def multiplierGraphValueOfComparison (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s+1 ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) (f : G m t) : G m k :=
  multiplierGraphValueOfComparisonNoLoss hm s t k (by omega) hcmp h f

/-- The Hardy projection of the multiplication by a smooth scalar `h`, as a linear map between
degree graphs of orders `t ≥ 2s + 1` and `k`, given the degree comparison. -/
def multiplierGraphLinearOfComparison (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s+1 ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) : G m t →ₗ[ℝ] G m k :=
  multiplierGraphLinearOfComparisonNoLoss hm s t k (by omega) hcmp h

/-- The Hardy projection of `h f` in the degree graph of order `s`, for `f` in the graph of order
`2s + 2`. -/
def multiplierGraphValue (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : G m (2*s+2)) : G m s :=
  multiplierGraphValueOfComparison hm s (2*s+2) s (by omega)
    (fun d v => norm_degree_smul_le_casimir_smul hm s d v) h f

theorem multiplierGraphValue_first (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : G m (2*s+2)) :
    (multiplierGraphValue hm s h f).1.1 =
      hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) := rfl

/-- A single graph norm estimate for all admissible Casimir comparisons.
The output graph is characterized by its actual first component. -/
theorem exists_multiplierGraph_norm_bound_of_comparison_no_loss (hm : 3 ≤ m)
    (s t k : ℕ) (hst : 2*s ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : G m t) (p : G m k),
      p.1.1 = hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) →
      ‖p‖ ≤ C*‖f‖ := by
  obtain ⟨C,hC,hmajor⟩ := exists_smoothMultiplier_casimir_majorant_no_loss hm s t hst h
  refine ⟨C,hC,?_⟩
  intro f p hp
  obtain ⟨Q,hQ,hQproj⟩ := hmajor f.1.1 f.1.2 f.2.2.1 f.2.1
  have hpQ : ‖p.1.2‖ ≤ ‖Q‖ := by
    apply norm_le_of_projection_norm_le
    intro j
    rw [(graph_spec p).2, hp]
    exact norm_weighted_hardyProjection_le_of_majorant k
      (scalarMultiplier (scalarBoundary h) f.1.1) Q
      (fun d => (1+(d : ℝ)*(d+m-2))^s) hcmp hQproj j
  rw [norm_graph_eq_second p, norm_graph_eq_second f]
  exact hpQ.trans hQ

/-- The previous graph-bound statement is a specialization. -/
theorem exists_multiplierGraph_norm_bound_of_comparison (hm : 3 ≤ m)
    (s t k : ℕ) (hst : 2*s+1 ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : G m t) (p : G m k),
      p.1.1 = hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) →
      ‖p‖ ≤ C*‖f‖ := by
  exact exists_multiplierGraph_norm_bound_of_comparison_no_loss hm s t k (by omega) hcmp h

theorem multiplierGraphValue_norm_bound (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : G m (2*s+2), ‖multiplierGraphValue hm s h f‖ ≤ C*‖f‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_multiplierGraph_norm_bound_of_comparison hm s
    (2*s+2) s (by omega) (fun d v => norm_degree_smul_le_casimir_smul hm s d v) h
  exact ⟨C,hC,fun f => hbound f (multiplierGraphValue hm s h f)
    (multiplierGraphValue_first hm s h f)⟩

/-- The Hardy projection of the multiplication by a smooth scalar `h`, as a linear map from the
degree graph of order `2s + 2` to that of order `s`. -/
def multiplierGraphLinear (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    G m (2*s+2) →ₗ[ℝ] G m s :=
  multiplierGraphLinearOfComparison hm s (2*s+2) s (by omega)
    (fun d v => norm_degree_smul_le_casimir_smul hm s d v) h

/-- Actual continuous projected multiplier. Its continuity is
derived from the uniform estimate, not declared as a hypothesis. -/
def multiplierGraph (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    G m (2*s+2) →L[ℝ] G m s :=
  (multiplierGraphLinear hm s h).mkContinuous
    (Classical.choose (multiplierGraphValue_norm_bound hm s h))
    (Classical.choose_spec (multiplierGraphValue_norm_bound hm s h)).2

theorem multiplierGraph_first (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : G m (2*s+2)) :
    (multiplierGraph hm s h f).1.1 =
      hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) := rfl

/-- Continuity follows from the same quantitative majorant for every
admissible comparison of input and output weights. -/
def multiplierGraphOfComparisonNoLoss (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) : G m t →L[ℝ] G m k :=
  let hb := exists_multiplierGraph_norm_bound_of_comparison_no_loss hm s t k hst hcmp h
  (multiplierGraphLinearOfComparisonNoLoss hm s t k hst hcmp h).mkContinuous
    (Classical.choose hb) (fun f =>
      (Classical.choose_spec hb).2 f
        (multiplierGraphValueOfComparisonNoLoss hm s t k hst hcmp h f) rfl)

/-- The earlier comparison operator is the restriction to its
previously used degree hypothesis. -/
def multiplierGraphOfComparison (hm : 3 ≤ m) (s t k : ℕ)
    (hst : 2*s+1 ≤ t)
    (hcmp : ∀ (d : ℕ) (v : Sph m),
      ‖(1+(d : ℝ))^k • v‖ ≤ ‖(1+(d : ℝ)*(d+m-2))^s • v‖)
    (h : SmoothFn m ℝ) : G m t →L[ℝ] G m k :=
  multiplierGraphOfComparisonNoLoss hm s t k (by omega) hcmp h

/-- On every even degree level the actual smooth multiplier is bounded
without losing any spectral degree in dimensions at least four. -/
def multiplierGraphEvenNoLoss (hm : 4 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    G m (2*s) →L[ℝ] G m (2*s) :=
  multiplierGraphOfComparisonNoLoss (by omega) s (2*s) (2*s) le_rfl
    (fun d v => norm_even_degree_smul_le_casimir_smul hm s d v) h

theorem multiplierGraphEvenNoLoss_first (hm : 4 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : G m (2*s)) :
    (multiplierGraphEvenNoLoss hm s h f).1.1 =
      hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) := rfl

/-- Almost lossless continuous multiplier between even degree levels. -/
def multiplierGraphEven (hm : 4 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    G m (2*s+1) →L[ℝ] G m (2*s) :=
  multiplierGraphOfComparison (by omega) s (2*s+1) (2*s) le_rfl
    (fun d v => norm_even_degree_smul_le_casimir_smul hm s d v) h

theorem multiplierGraphEven_first (hm : 4 ≤ m) (s : ℕ) (h : SmoothFn m ℝ)
    (f : G m (2*s+1)) :
    (multiplierGraphEven hm s h f).1.1 =
      hardyProjection m (scalarMultiplier (scalarBoundary h) f.1.1) := rfl

end CliffordAnalysis.SzegoDiagonals.ExistingQuantitativeHardyMultiplier

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingQuantitativeHardyMultiplier ExistingAbelRegularity
open ExistingDegreeScale ExistingSmoothMultiplierDegree ExistingSmoothMultiplierCasimir
open ExistingEulerianTransportCorrection


/-- The projected multiplier by the `i`-th cap profile of `Pprof`, as a continuous linear map from
the degree graph of order `2s + 2` to that of order `s`. -/
def capGraph (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (s : ℕ) :
    G (n+1) (2*s+2) →L[ℝ] G (n+1) s :=
  multiplierGraph (by omega) s
    ⟨(Pprof).bump i,(Pprof).smooth i⟩

theorem capGraph_first (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (s : ℕ)
    (f : G (n+1) (2*s+2)) :
    (capGraph n hm Pprof i s f).1.1 = projectedCapMultiplier n hm Pprof i f.1.1 := rfl

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingQuantitativeHardyMultiplier

open ExistingAbelRegularity ExistingDegreeScale
open ExistingSmoothMultiplierDegree ExistingSmoothMultiplierCasimir
open ExistingSphereGradientIBP ExistingEulerianTransportCorrection
open ExistingMonogenicReproduction ExistingLocalizedFamilies

/-- The projected multiplier by the `i`-th plateau cap profile of width index `k`, as a continuous
linear map from the degree graph of order `2s + 2` to that of order `s`. -/
def capGraph (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (s : ℕ) :
    G (n+1) (2*s+2) →L[ℝ] G (n+1) s :=
  multiplierGraph (by omega) s
    ⟨(profiles (n+1) hm k).bump i,(profiles (n+1) hm k).smooth i⟩

theorem capGraph_first (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (s : ℕ)
    (f : G (n+1) (2*s+2)) :
    (capGraph n hm k i s f).1.1 = projectedCapMultiplier n hm k i f.1.1 := rfl

end CliffordAnalysis.SzegoDiagonals.ExistingQuantitativeHardyMultiplier
