/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.OrderedCapTerms
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.LocalizedFamilies

/-!
# Separated cap-tube integrability and reversal

This module contains the genuine Abel integral results only; the KS
comparison estimates remain in their historical import module.
-/

@[expose] public section

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingOrderedCapIntegrability

open ExistingOrderedCapComparison ExistingChainCoefficient
open ExistingChainIntegral ExistingCapIntegral ExistingRadialFamily
open ExistingCenters ExistingLocalizedFamilies
open CapCoefficient FiniteCoefficient

/-- A fixed-radius closed neighborhood of the four distinct
manuscript centers. Its radius is strictly less than one half
of the minimum center separation. -/
def capTube (n : ℕ) (hm : 4 ≤ n + 1) :
    Set (Fin 4 → unitSphere (n + 1)) :=
  {u | ∀ i : Fin 4,
    dist (u i) (sphereInDimension (n + 1) hm i) ≤ (1 / 8 : ℝ)}

/-- The cap-tube support is closed in the compact finite sphere
product, even though the full ordered Abel coefficient may have
singularities elsewhere. -/
theorem isClosed_capTube (n : ℕ) (hm : 4 ≤ n + 1) :
    IsClosed (capTube n hm) := by
  have hset : capTube n hm =
      ⋂ i : Fin 4, {u : Fin 4 → unitSphere (n + 1) |
        dist (u i) (sphereInDimension (n + 1) hm i) ≤ (1 / 8 : ℝ)} := by
    ext u
    simp only [capTube, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  apply isClosed_iInter
  intro i
  exact isClosed_le
    ((continuous_apply i).dist continuous_const) continuous_const

/-- All four actual normalized cap marginals lie in the cap tube
almost everywhere, uniformly for every prescribed cap width. -/
theorem ae_capTube (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    ∀ᵐ u ∂Measure.pi
      (capMeasures (sphereInDimension (n + 1) hm) k),
      u ∈ capTube n hm := by
  let v := sphereInDimension (n + 1) hm
  let : ∀ i : Fin 4, IsProbabilityMeasure (capMeasures v k i) :=
    capMeasures_isProbabilityMeasure v k
  have hcoord : ∀ i : Fin 4,
      ∀ᵐ u ∂Measure.pi (capMeasures v k),
        dist (u i) (v i) ≤ (1 / 8 : ℝ) := by
    intro i
    have hi :=
      (Measure.tendsto_eval_ae_ae (μ := capMeasures v k) (i := i)).eventually
        (ae_capMeasures_dist_le v k i)
    filter_upwards [hi] with u hu
    have hw := capWidth_le k
    linarith
  filter_upwards [Filter.eventually_all.mpr hcoord] with u hu
  exact hu

/-- The minimum center separation 1 and tube radius 1/8
give injectivity of each tube configuration. The proof uses
the actual Euclidean metric, not sup-norm coordinates. -/
theorem capTube_injective
    (n : ℕ) (hm : 4 ≤ n + 1)
    (u : Fin 4 → unitSphere (n + 1))
    (hu : u ∈ capTube n hm) :
    Function.Injective u := by
  let v := sphereInDimension (n + 1) hm
  intro i j hij
  by_contra hne
  have hsep : 1 ≤ dist (v i) (v j) :=
    sphereInDimension_separation (n + 1) hm hne
  have htri1 := dist_triangle (v i) (u i) (v j)
  have hi : dist (u i) (v i) ≤ (1 / 8 : ℝ) := hu i
  have hj : dist (u j) (v j) ≤ (1 / 8 : ℝ) := hu j
  have he : dist (u i) (v j) = dist (u j) (v j) :=
    congrArg (fun x : unitSphere (n + 1) => dist x (v j)) hij
  rw [dist_comm (v i) (u i), he] at htri1
  linarith

/-- The explicit four-point scalar coefficient of a single
manuscript-ordered three-edge Abel chain. This is the formula
proved equal to the true differentiated Abel expression at
pairwise distinct unit vectors. -/
def explicitOrderedCapCoefficient
    (n : ℕ) (hm : 4 ≤ n + 1) (σ : ℝ)
    (o : Order4) (u : Fin 4 → unitSphere (n + 1)) : ℝ :=
  (firstMinor hm (configuration u)).det *
    ((orderSign o : ℝ) *
      chainCoefficient (n + 1)
        (distanceSq (configuration u) o.1 o.2.1)
        (distanceSq (configuration u) o.2.1 o.2.2.1)
        (distanceSq (configuration u) o.2.2.1 o.2.2.2)) / σ ^ 5

/-- The genuine four-Euler-differentiated ordered Abel coefficient
equals its explicit scalar distance formula on the actual tube. -/
theorem orderedCapCoefficient_eq_explicit_on_tube
    (n : ℕ) (hm : 4 ≤ n + 1) (σ : ℝ)
    (o : Order4) (ho : o ∈ orders)
    (u : Fin 4 → unitSphere (n + 1))
    (hu : u ∈ capTube n hm) :
    orderedChainCoefficient hm σ (configuration u) o =
      explicitOrderedCapCoefficient n hm σ o u := by
  have hconfig : Function.Injective (configuration u) :=
    configuration_injective_of_injective (capTube_injective n hm u hu)
  have hnorm (i : Fin 4) :
      euclideanNormSq (configuration u i) = 1 :=
    euclideanNormSq_euclideanSpaceEquiv (u i)
  exact orderedChainCoefficient_eq hm σ
    (configuration u) hnorm hconfig ho

/-- The ordered coefficient is continuous at any separated sphere
configuration, independently of the chosen cap tube. -/
theorem continuousAt_explicitOrderedCapCoefficient_of_injective
    (n : ℕ) (hm : 4 ≤ n + 1) (σ : ℝ)
    (o : Order4) (ho : o ∈ orders)
    (u : Fin 4 → unitSphere (n + 1))
    (hu : Function.Injective u) :
    ContinuousAt (explicitOrderedCapCoefficient n hm σ o) u := by
  let q : Configuration (n + 1) := configuration u
  have hinj : Function.Injective q :=
    configuration_injective_of_injective hu
  obtain ⟨h01, h12, h23⟩ := orders_adjacent_ne o ho
  have hchain : ContinuousAt
      (fun v : Configuration (n + 1) =>
        chainCoefficient (n + 1)
          (distanceSq v o.1 o.2.1)
          (distanceSq v o.2.1 o.2.2.1)
          (distanceSq v o.2.2.1 o.2.2.2)) q :=
    continuousAt_chain o.1 o.2.1 o.2.2.1 o.2.2.2
      (hinj.ne h01) (hinj.ne h12) (hinj.ne h23)
  have hdet : ContinuousAt
      (fun v : Configuration (n + 1) => (firstMinor hm v).det) q :=
    (continuous_minor_det hm).continuousAt
  have hformula : ContinuousAt
      (fun v : Configuration (n + 1) =>
        (firstMinor hm v).det *
          ((orderSign o : ℝ) *
            chainCoefficient (n + 1)
              (distanceSq v o.1 o.2.1)
              (distanceSq v o.2.1 o.2.2.1)
              (distanceSq v o.2.2.1 o.2.2.2)) / σ ^ 5) q :=
    (hdet.mul (continuousAt_const.mul hchain)).div_const _
  exact hformula.comp
    (ExistingCenters.continuous_configuration (n + 1)).continuousAt

/-- Each explicit Abel coefficient is continuous on the closed
tube, because all three relevant denominators are nonzero
at every point of the tube. -/
theorem continuousOn_explicitOrderedCapCoefficient
    (n : ℕ) (hm : 4 ≤ n + 1) (σ : ℝ)
    (o : Order4) (ho : o ∈ orders) :
    ContinuousOn (explicitOrderedCapCoefficient n hm σ o)
      (capTube n hm) := by
  intro u hu
  exact (continuousAt_explicitOrderedCapCoefficient_of_injective n hm σ o ho u
    (capTube_injective n hm u hu)).continuousWithinAt

/-- Continuity of the *actual* differentiated Abel coefficient on
the tube follows from its exact explicit formula there. -/
theorem continuousOn_orderedCapCoefficient
    (n : ℕ) (hm : 4 ≤ n + 1) (σ : ℝ)
    (o : Order4) (ho : o ∈ orders) :
    ContinuousOn
      (fun u : Fin 4 → unitSphere (n + 1) =>
        orderedChainCoefficient hm σ (configuration u) o)
      (capTube n hm) := by
  apply (continuousOn_explicitOrderedCapCoefficient n hm σ o ho).congr
  intro u hu
  exact orderedCapCoefficient_eq_explicit_on_tube
    n hm σ o ho u hu

/-- Every ONE of the 24 explicit ordered Abel coefficients is
Bochner integrable against the actual FOUR normalized cap
probability marginals, without an extra hypothesis. -/
theorem integrable_orderedCapCoefficient
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (o : Order4) (ho : o ∈ orders) :
    Integrable
      (fun u : Fin 4 → unitSphere (n + 1) =>
        orderedChainCoefficient hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (configuration u) o)
      (Measure.pi (capMeasures (sphereInDimension (n + 1) hm) k)) := by
  let v := sphereInDimension (n + 1) hm
  let : ∀ i : Fin 4, IsProbabilityMeasure (capMeasures v k i) :=
    capMeasures_isProbabilityMeasure v k
  let μ := Measure.pi (capMeasures v k)
  let S := capTube n hm
  let f : (Fin 4 → unitSphere (n + 1)) → ℝ :=
    fun u => orderedChainCoefficient hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (configuration u) o
  have hclosed : IsClosed S := isClosed_capTube n hm
  have hcompact : IsCompact S := hclosed.isCompact
  have hcont : ContinuousOn f S :=
    continuousOn_orderedCapCoefficient n hm
      ((sphereMeasure (n + 1)).real Set.univ) o ho
  have hint : IntegrableOn f S μ :=
    hcont.integrableOn_compact hcompact
  have hIndicator : Integrable (S.indicator f) μ :=
    (integrable_indicator_iff hclosed.measurableSet).mpr hint
  have hEq : S.indicator f =ᵐ[μ] f := by
    filter_upwards [ae_capTube n hm k] with u hu
    exact Set.indicator_of_mem hu _
  exact hIndicator.congr hEq

/-- Discharge the previously conditional 24-term integrability
obligation under the genuine normalized cap product measure. -/
theorem hasIntegrableOrderedCapTerms
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    HasIntegrableOrderedCapTerms n hm k := by
  intro o ho
  exact integrable_orderedCapCoefficient n hm k o ho

/-- The positive explicit cap integral equals the sum of all
24 individually integrable ordered Abel cap coefficients,
unconditionally at every prescribed cap width. -/
theorem localizedCapIntegral_eq_orderedCapTerm_sum
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k =
      (orders.map (orderedCapTerm n hm k)).sum := by
  exact ExistingOrderedCapComparison.localizedCapIntegral_eq_orderedCapTerm_sum
    n hm k (hasIntegrableOrderedCapTerms n hm k)

/-- Opposite orientations give equal individual cap integrals.
Only the almost-everywhere separated tube is used; no diagonal
regularity of the differentiated kernel is needed. -/
theorem orderedCapTerm_reverse (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (o : Order4) (ho : o ∈ orders) :
    orderedCapTerm n hm k (reverseOrder o) = orderedCapTerm n hm k o := by
  unfold orderedCapTerm
  apply integral_congr_ae
  filter_upwards [ae_capTube n hm k] with u hu
  exact orderedChainCoefficient_reverse hm _
    (configuration u) (fun i => euclideanNormSq_euclideanSpaceEquiv (u i))
    (configuration_injective_of_injective (capTube_injective n hm u hu)) ho

/-- The actual localized scalar integral can be computed from just twelve
ordered integrals, retaining the exact multiplicity of the original sum. -/
theorem localizedCapIntegral_eq_half_orderedCapTerm_sum
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k =
      2 * (halfOrders.map (orderedCapTerm n hm k)).sum := by
  rw [localizedCapIntegral_eq_orderedCapTerm_sum n hm k,
    sum_orders_of_reverse_invariant (orderedCapTerm n hm k)
      (orderedCapTerm_reverse n hm k)]
  ring

end CliffordAnalysis.SzegoDiagonals.ExistingOrderedCapIntegrability
