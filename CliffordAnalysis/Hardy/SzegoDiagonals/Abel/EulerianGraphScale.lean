/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.QuantitativeHardyMultiplier
public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianSubsetRecurrence

@[expose] public section

/-!
# Genuine Eulerian operators between finite Hardy graph levels

Use the non-sharp smooth multiplier bound T_i : H_(2s+2) -> H_s.
The degree operator costs one weight, so every actual Eulerian
L_i = N T_i + T_i N + n T_i acts continuously H_(2s+4) -> H_s.
The graph embeddings and first components are explicitly identified.
On the common rapid Hardy domain this is exactly the earlier L_i,
not an independently defined model.

Source candidates; compilation and axiom inspection required.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianGraphScale

open ExistingQuantitativeHardyMultiplier ExistingAbelRegularity ExistingDegreeScale
open ExistingEulerianTransportCorrection ExistingEulerianDegreeRecurrence
open ExistingSmoothMultiplierDegree ExistingEulerianSubsetRecurrence

theorem degreeWeight_mono (m : ℕ) {s t : ℕ} (hst : s ≤ t) (j : ℕ ⊕ ℕ) :
    degreeWeight m s j ≤ degreeWeight m t j := by
  unfold degreeWeight
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (sphericalDiracEigenvalue m j)]) hst

/-- Lowering a nonnegative spectral degree weight contracts each mode. -/
theorem norm_degreeWeight_smul_mono {m s t : ℕ} (hst : s ≤ t)
    (j : ℕ ⊕ ℕ) (v : Sph m) :
    ‖degreeWeight m s j • v‖ ≤ ‖degreeWeight m t j • v‖ := by
  have hs := (zero_le_one).trans (degreeWeight_one_le m s j)
  have ht := (zero_le_one).trans (degreeWeight_one_le m t j)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (degreeWeight_mono m hst j) (norm_nonneg _)

theorem mem_degreeDomain_of_le {m s t : ℕ} (hst : s ≤ t) {f : Sph m}
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m t)) :
    f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s) := by
  exact mem_diagonalDomain_of_weighted_projection_norm_le
    (degreeWeight m s) (degreeWeight m t) hf
    (fun j => norm_degreeWeight_smul_mono hst j _)

/-- Restriction of a vector of Hardy graph level `t` to the lower graph level `s ≤ t`. -/
def graphDropValue {m s t : ℕ} (hst : s ≤ t) (f : G m t) : G m s :=
  liftGraph (m := m) s f.1.1 f.2.2.1
    (mem_degreeDomain_of_le (m := m) (s := s) (t := t) hst
      (graph_spec (m := m) (s := t) f).1)

theorem graphDropValue_first {m s t : ℕ} (hst : s ≤ t) (f : G m t) :
    (graphDropValue (m := m) (s := s) (t := t) hst f).1.1 = f.1.1 := by
  unfold graphDropValue
  exact liftGraph_first (m := m) s f.1.1 f.2.2.1
    (mem_degreeDomain_of_le (m := m) (s := s) (t := t) hst
      (graph_spec (m := m) (s := t) f).1)

theorem norm_graphDropValue_le {m s t : ℕ} (hst : s ≤ t) (f : G m t) :
    ‖graphDropValue (m := m) (s := s) (t := t) hst f‖ ≤ ‖f‖ := by
  let g : G m s := graphDropValue (m := m) (s := s) (t := t) hst f
  change ‖g‖ ≤ ‖f‖
  rw [norm_graph_eq_second g, norm_graph_eq_second f]
  apply norm_le_of_projection_norm_le (m := m)
  intro j
  rw [(graph_spec g).2, (graph_spec f).2,
    show g.1.1 = f.1.1 from graphDropValue_first hst f]
  exact norm_degreeWeight_smul_mono hst j _

/-- Restriction from Hardy graph level `t` to level `s ≤ t`, as a linear map. -/
def graphDropLinear {m s t : ℕ} (hst : s ≤ t) : G m t →ₗ[ℝ] G m s where
  toFun := graphDropValue (m := m) (s := s) (t := t) hst
  map_add' := graphValue_map_add_of_first
    (graphDropValue (m := m) (s := s) (t := t) hst) (LinearMap.id)
    (graphDropValue_first hst)
  map_smul' := graphValue_map_smul_of_first
    (graphDropValue (m := m) (s := s) (t := t) hst) (LinearMap.id)
    (graphDropValue_first hst)

/-- Continuous graph embedding dropping any finite number of weights. -/
def graphDrop {m s t : ℕ} (hst : s ≤ t) : G m t →L[ℝ] G m s :=
  (graphDropLinear (m := m) (s := s) (t := t) hst).mkContinuous
    1 (fun f => by
      change ‖graphDropValue (m := m) (s := s) (t := t) hst f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_graphDropValue_le (m := m) (s := s) (t := t) hst f)

theorem graphDrop_first {m s t : ℕ} (hst : s ≤ t) (f : G m t) :
    (graphDrop (m := m) (s := s) (t := t) hst f).1.1 = f.1.1 := by
  change (graphDropValue (m := m) (s := s) (t := t) hst f).1.1 = f.1.1
  exact graphDropValue_first (m := m) (s := s) (t := t) hst f

/-- The first component of the released graph degree map is
the same unbounded spectral degree used by eulerianL. -/
theorem degreeLowering_first (m s : ℕ) (f : G m (s+1))
    (hf : f.1.1 ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    (degreeLowering m s f).1.1 = shiftedDegree 0 f.1.1 hf := by
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  rw [starProjection_shiftedDegree, starProjection_degreeLowering_first]
  simp [shiftCoeff]

/-- A convenient common input level for all three terms in L_i.
It is definitionally 2s+4, not an optimal derivative-loss claim. -/
abbrev eulerianInputLevel (s : ℕ) : ℕ := 2*(s+1)+2

/-- The Eulerian operator `L_i = N T_i + T_i N + n T_i` of the localized cap `i`, with `N` the
degree operator and `T_i` the projected cap multiplier, from graph level `2s + 4` to `s`. -/
def eulerianGraph (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (s : ℕ) :
    G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
  let L₁ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (degreeLowering (n+1) s).comp (capGraph n hm k i (s+1))
  let L₂ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (capGraph n hm k i s).comp
      ((degreeLowering (n+1) (2*s+2)).comp
        (graphDrop (m := n+1) (s := (2*s+2)+1) (t := eulerianInputLevel s)
          (by unfold eulerianInputLevel; omega)))
  let L₃ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (capGraph n hm k i s).comp
      (graphDrop (m := n+1) (s := 2*s+2) (t := eulerianInputLevel s)
        (by unfold eulerianInputLevel; omega))
  L₁ + L₂ + (n : ℝ) • L₃

/-- A rapidly decreasing Hardy vector as an element of the Hardy graph space of level `s`. -/
def rapidGraph (s : ℕ) (f : Rapid m) : G m s :=
  liftGraph (m := m) s f.1 (rapid_mem f).1 ((rapid_mem f).2 s)

theorem rapidGraph_first (s : ℕ) (f : Rapid m) : (rapidGraph s f).1.1 = f.1 := by
  unfold rapidGraph
  exact liftGraph_first (m := m) s f.1 (rapid_mem f).1 ((rapid_mem f).2 s)

theorem graphDrop_rapidGraph {m s t : ℕ} (hst : s ≤ t) (f : Rapid m) :
    graphDrop (m := m) (s := s) (t := t) hst (rapidGraph t f) = rapidGraph s f := by
  apply graph_ext_first (m := m) (s := s)
  rw [graphDrop_first (m := m) (s := s) (t := t), rapidGraph_first, rapidGraph_first]

/-- The degree operator `N` on rapidly decreasing Hardy vectors. -/
def rapidDegree (f : Rapid m) : Rapid m :=
  ⟨shiftedDegree 0 f.1 ((rapid_mem f).2 1),rapidHardy_shiftedDegree_zero f.1 (rapid_mem f)⟩

/-- The Hardy-projected multiplier by the localized cap `i` on rapidly decreasing Hardy vectors. -/
def rapidCap (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (f : Rapid (n+1)) : Rapid (n+1) :=
  ⟨projectedCapMultiplier n hm k i f.1,
    rapidHardy_projectedCapMultiplier n hm k i f.1 (rapid_mem f)⟩

theorem degreeLowering_rapidGraph (s : ℕ) (f : Rapid m) :
    degreeLowering m s (rapidGraph (s+1) f) = rapidGraph s (rapidDegree f) := by
  apply graph_ext_first (m := m) (s := s)
  rw [rapidGraph_first]
  have hf : (rapidGraph (s+1) f).1.1 ∈
      diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1) := by
    rw [rapidGraph_first]
    exact (rapid_mem f).2 1
  have hd := degreeLowering_first m s (rapidGraph (s+1) f) hf
  rw [hd]
  change shiftedDegree 0 (rapidGraph (s+1) f).1.1 hf =
    shiftedDegree 0 f.1 ((rapid_mem f).2 1)
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  rw [starProjection_shiftedDegree, starProjection_shiftedDegree, rapidGraph_first]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianGraphScale

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingQuantitativeHardyMultiplier ExistingAbelRegularity
open ExistingDegreeScale ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianTransportCorrection ExistingEulerianDegreeRecurrence
open ExistingSmoothMultiplierDegree ExistingSmoothMultiplierCasimir


/-- The Eulerian operator `L_i = N T_i + T_i N + n T_i` of the cap `i` of the radial profiles,
with `N` the degree operator and `T_i` the projected cap multiplier, from graph level `2s + 4`
to `s`. -/
def eulerianGraph (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (s : ℕ) :
    G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
  let L₁ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (degreeLowering (n+1) s).comp (capGraph n hm Pprof i (s+1))
  let L₂ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (capGraph n hm Pprof i s).comp
      ((degreeLowering (n+1) (2*s+2)).comp
        (graphDrop (m := n+1) (s := (2*s+2)+1) (t := eulerianInputLevel s)
          (by unfold eulerianInputLevel; omega)))
  let L₃ : G (n+1) (eulerianInputLevel s) →L[ℝ] G (n+1) s :=
    (capGraph n hm Pprof i s).comp
      (graphDrop (m := n+1) (s := 2*s+2) (t := eulerianInputLevel s)
        (by unfold eulerianInputLevel; omega))
  L₁ + L₂ + (n : ℝ) • L₃

/-- The Hardy-projected multiplier by the cap `i` of the radial profiles on rapidly decreasing
Hardy vectors. -/
def rapidCap (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (f : Rapid (n+1)) : Rapid (n+1) :=
  ⟨projectedCapMultiplier n hm Pprof i f.1,
    rapidHardy_projectedCapMultiplier n hm Pprof i f.1 (rapid_mem f)⟩

theorem capGraph_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (s : ℕ) (f : Rapid (n+1)) :
    capGraph n hm Pprof i s (rapidGraph (2*s+2) f) =
      rapidGraph s (rapidCap n hm Pprof i f) := by
  apply graph_ext_first (m := n+1) (s := s)
  rw [capGraph_first n hm Pprof i s (rapidGraph (2*s+2) f),
    rapidGraph_first, rapidGraph_first] ; rfl

/-- A graph realization of each of the three Eulerian summands
suffices to realize their sum. The argument is independent of the
choice of admissible input level and of the multiplier estimate. -/
theorem eulerianGraph_sum_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4)
    (s t : ℕ) (f : Rapid (n+1))
    (L₁ L₂ L₃ : G (n+1) t →L[ℝ] G (n+1) s)
    (h₁ : L₁ (rapidGraph t f) = rapidGraph s (rapidDegree (rapidCap n hm Pprof i f)))
    (h₂ : L₂ (rapidGraph t f) = rapidGraph s (rapidCap n hm Pprof i (rapidDegree f)))
    (h₃ : L₃ (rapidGraph t f) = rapidGraph s (rapidCap n hm Pprof i f)) :
    (L₁ + L₂ + (n : ℝ) • L₃) (rapidGraph t f) =
      rapidGraph s (rapidEulerianL n hm Pprof i f) := by
  apply graph_ext_first (m := n+1) (s := s)
  simp only [add_apply, smul_apply, h₁, h₂, h₃]
  change (rapidGraph s (rapidDegree (rapidCap n hm Pprof i f))).1.1 +
    (rapidGraph s (rapidCap n hm Pprof i (rapidDegree f))).1.1 +
    (n : ℝ) • (rapidGraph s (rapidCap n hm Pprof i f)).1.1 =
      (rapidGraph s (rapidEulerianL n hm Pprof i f)).1.1
  simp only [rapidGraph_first]
  rfl

/-- Both constructions are identical as graph vectors, since their
first components are the same actual Eulerian expression. -/
theorem eulerianGraph_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (s : ℕ) (f : Rapid (n+1)) :
    eulerianGraph n hm Pprof i s (rapidGraph (eulerianInputLevel s) f) =
      rapidGraph s (rapidEulerianL n hm Pprof i f) := by
  unfold eulerianGraph
  refine eulerianGraph_sum_rapidGraph n hm Pprof i s _ f _ _ _ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, graphDrop_rapidGraph,
      capGraph_rapidGraph, degreeLowering_rapidGraph]

/-- Round the requested output level up to the next even level.
The sharper multiplier estimate then costs at most two weights,
uniformly for both parities. -/
def capGraphLowLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) (s : ℕ) : G (n+1) (s+2) →L[ℝ] G (n+1) s :=
  (graphDrop (m := n+1) (s := s) (t := 2*((s+1)/2)) (by omega)).comp
    ((multiplierGraphEven hm ((s+1)/2)
      ⟨Pprof.bump i,Pprof.smooth i⟩).comp
      (graphDrop (m := n+1) (s := 2*((s+1)/2)+1) (t := s+2) (by omega)))

theorem capGraphLowLoss_first (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : G (n+1) (s+2)) :
    (capGraphLowLoss n hm Pprof i s f).1.1 =
      projectedCapMultiplier n hm Pprof i f.1.1 := by
  simp only [capGraphLowLoss,ContinuousLinearMap.comp_apply,graphDrop_first,
    multiplierGraphEven_first]
  rfl

theorem capGraphLowLoss_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : Rapid (n+1)) :
    capGraphLowLoss n hm Pprof i s (rapidGraph (s+2) f) =
      rapidGraph s (rapidCap n hm Pprof i f) := by
  apply graph_ext_first (m := n+1) (s := s)
  rw [capGraphLowLoss_first,rapidGraph_first,rapidGraph_first] ; rfl

/-- The actual Eulerian expression loses at most three degree weights:
two for the multiplier and one for the degree operator. -/
def eulerianGraphLowLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) (s : ℕ) : G (n+1) (s+3) →L[ℝ] G (n+1) s :=
  (degreeLowering (n+1) s).comp (capGraphLowLoss n hm Pprof i (s+1)) +
  (capGraphLowLoss n hm Pprof i s).comp (degreeLowering (n+1) (s+2)) +
  (n : ℝ) • ((capGraphLowLoss n hm Pprof i s).comp
    (graphDrop (m := n+1) (s := s+2) (t := s+3) (by omega)))

theorem eulerianGraphLowLoss_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : Rapid (n+1)) :
    eulerianGraphLowLoss n hm Pprof i s (rapidGraph (s+3) f) =
      rapidGraph s (rapidEulerianL n hm Pprof i f) := by
  unfold eulerianGraphLowLoss
  refine eulerianGraph_sum_rapidGraph n hm Pprof i s _ f _ _ _ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, graphDrop_rapidGraph,
      capGraphLowLoss_rapidGraph, degreeLowering_rapidGraph]

/-- Round the requested output level up to the next even level.
The lossless even-level estimate then costs at most one weight,
uniformly for both parities. -/
def capGraphOneLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) (s : ℕ) : G (n+1) (s+1) →L[ℝ] G (n+1) s :=
  (graphDrop (m := n+1) (s := s) (t := 2*((s+1)/2)) (by omega)).comp
    ((multiplierGraphEvenNoLoss hm ((s+1)/2)
      ⟨Pprof.bump i,Pprof.smooth i⟩).comp
      (graphDrop (m := n+1) (s := 2*((s+1)/2)) (t := s+1) (by omega)))

theorem capGraphOneLoss_first (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : G (n+1) (s+1)) :
    (capGraphOneLoss n hm Pprof i s f).1.1 =
      projectedCapMultiplier n hm Pprof i f.1.1 := by
  simp only [capGraphOneLoss,ContinuousLinearMap.comp_apply,graphDrop_first,
    multiplierGraphEvenNoLoss_first]
  rfl

theorem capGraphOneLoss_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : Rapid (n+1)) :
    capGraphOneLoss n hm Pprof i s (rapidGraph (s+1) f) =
      rapidGraph s (rapidCap n hm Pprof i f) := by
  apply graph_ext_first (m := n+1) (s := s)
  rw [capGraphOneLoss_first,rapidGraph_first,rapidGraph_first] ; rfl

/-- The actual Eulerian expression loses at most two degree weights:
one for the multiplier and one for the degree operator. -/
def eulerianGraphTwoLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n+1))
    (i : Fin 4) (s : ℕ) : G (n+1) (s+2) →L[ℝ] G (n+1) s :=
  (degreeLowering (n+1) s).comp (capGraphOneLoss n hm Pprof i (s+1)) +
  (capGraphOneLoss n hm Pprof i s).comp (degreeLowering (n+1) (s+1)) +
  (n : ℝ) • ((capGraphOneLoss n hm Pprof i s).comp
    (graphDrop (m := n+1) (s := s+1) (t := s+2) (by omega)))

theorem eulerianGraphTwoLoss_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n+1)) (i : Fin 4) (s : ℕ) (f : Rapid (n+1)) :
    eulerianGraphTwoLoss n hm Pprof i s (rapidGraph (s+2) f) =
      rapidGraph s (rapidEulerianL n hm Pprof i f) := by
  unfold eulerianGraphTwoLoss
  refine eulerianGraph_sum_rapidGraph n hm Pprof i s _ f _ _ _ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, graphDrop_rapidGraph,
      capGraphOneLoss_rapidGraph, degreeLowering_rapidGraph]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianGraphScale

open ExistingQuantitativeHardyMultiplier ExistingAbelRegularity ExistingDegreeScale
open ExistingEulerianTransportCorrection ExistingEulerianDegreeRecurrence
open ExistingSmoothMultiplierDegree ExistingEulerianSubsetRecurrence

theorem capGraph_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (s : ℕ) (f : Rapid (n+1)) :
    capGraph n hm k i s (rapidGraph (2*s+2) f) =
      rapidGraph s (rapidCap n hm k i f) :=
  ExistingGeneralRadial.capGraph_rapidGraph n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i s f

/-- Both constructions are identical as graph vectors, since their
first components are the same actual Eulerian expression. -/
theorem eulerianGraph_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (s : ℕ) (f : Rapid (n+1)) :
    eulerianGraph n hm k i s (rapidGraph (eulerianInputLevel s) f) =
      rapidGraph s (rapidEulerianL n hm k i f) :=
  ExistingGeneralRadial.eulerianGraph_rapidGraph n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i s f

/-- Actual spectral Abel regularization on the rapid intersection. -/
def rapidAbel (m : ℕ) (r : ℝ) (f : Rapid m) : Rapid m :=
  ⟨sphereAbelL2 m r f.1,
    ⟨sphereAbelL2_mem_hardyL2 r (rapid_mem f).1,
      fun s => sphereAbelL2_mem_diagonalDomain (degreeWeight m s) r ((rapid_mem f).2 s)⟩⟩

/-- The first component of the Abel-regularized graph vector, by rewriting through
`LinearMap.mkContinuous` rather than by `rfl`. With a closing `rfl`, `hardyDegreeAbel_rapidGraph`
took `leanchecker` past 45 GB (2026-12-07). Proved through these rewrites, it replays in
52 s and 0.8 GB. -/
theorem hardyGraphAbel_apply_fst (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ) (f : hardyDiagonalGraph m μ) :
    (hardyGraphAbel m μ r f).1.1 = sphereAbelL2 m r f.1.1 := by
  simp only [hardyGraphAbel, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem rapidAbel_val (r : ℝ) (f : Rapid m) : (rapidAbel m r f).1 = sphereAbelL2 m r f.1 := by
  simp only [rapidAbel]

theorem hardyDegreeAbel_rapidGraph (s : ℕ) (r : ℝ) (f : Rapid m) :
    hardyDegreeAbel m s r (rapidGraph s f) = rapidGraph s (rapidAbel m r f) := by
  apply graph_ext_first
  rw [hardyGraphAbel_apply_fst, rapidGraph_first, rapidGraph_first, rapidAbel_val]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianGraphScale
