/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelPointwiseCoefficient

@[expose] public section

/-!
# Reindex the exact ordered nested cap product to the original cap labels

The four-point path integral uses the order of the actual noncommuting
operator composition, while the manuscript uses a finite pi measure
indexed by the original cap labels. First turn the nested product into
the pi measure in path-position order, then apply the actual permutation
associated with the ordered chain. This is an exact measurable
equivalence preserving the four measures, not a relabeling of integrands
without their marginals.

Together with the separated support and pointwise Euler identity,
this gives the exact mixed coefficient/cap integral theorem.
The final declaration was compiled and passed the enforced transitive
axiom audit in workflow run 45441445925 on 24 November 2026, depending
only on propext, Classical.choice, and Quot.sound. The historical
declaration name ending in _candidate is retained for compatibility.
See lean/verification/2026-11-24/record.json.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelOrderedMeasure

open ExistingAbelPointwiseCoefficient ExistingAbelSeparatedLimit ExistingAbelCapFubini
open ExistingOrderedCapIntegrability ExistingOrderedCapComparison
open ExistingChainCoefficient ExistingCenters ExistingCapIntegral
open ExistingLocalizedFamilies ExistingClifford FiniteCoefficient

section QuadMeasure

variable {Y : Type*} [MeasurableSpace Y]

/-- Nested fourfold products and Fin 4-indexed products have the
same actual rectangular measurable sets. -/
def quadPiEquiv (Y : Type*) [MeasurableSpace Y] :
    (Y × Y × Y × Y) ≃ᵐ (Fin 4 → Y) where
  toEquiv :=
    { toFun := fun q => ![q.1,q.2.1,q.2.2.1,q.2.2.2]
      invFun := fun u => (u 0,u 1,u 2,u 3)
      left_inv := by intro q; rcases q with ⟨x,y,z,t⟩; rfl
      right_inv := by intro u; funext i; fin_cases i <;> rfl }
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd.fst
    · exact measurable_snd.snd.fst
    · exact measurable_snd.snd.snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk
      ((measurable_pi_apply 1).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))

theorem quadPiEquiv_apply_zero (q : Y × Y × Y × Y) :
    quadPiEquiv Y q 0 = q.1 := rfl

theorem quadPiEquiv_apply_one (q : Y × Y × Y × Y) :
    quadPiEquiv Y q 1 = q.2.1 := rfl

theorem quadPiEquiv_apply_two (q : Y × Y × Y × Y) :
    quadPiEquiv Y q 2 = q.2.2.1 := rfl

theorem quadPiEquiv_apply_three (q : Y × Y × Y × Y) :
    quadPiEquiv Y q 3 = q.2.2.2 := rfl

theorem quadPiEquiv_preimage_rectangle (s : Fin 4 → Set Y) :
    quadPiEquiv Y ⁻¹' Set.pi Set.univ s =
      s 0 ×ˢ (s 1 ×ˢ (s 2 ×ˢ s 3)) := by
  ext q
  change (∀ i ∈ (Set.univ : Set (Fin 4)), quadPiEquiv Y q i ∈ s i) ↔
    q.1 ∈ s 0 ∧ q.2.1 ∈ s 1 ∧ q.2.2.1 ∈ s 2 ∧ q.2.2.2 ∈ s 3
  constructor
  · intro h
    exact ⟨h 0 (Set.mem_univ _),h 1 (Set.mem_univ _),
      h 2 (Set.mem_univ _),h 3 (Set.mem_univ _)⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i hi
    fin_cases i <;> assumption

/-- The nested-to-pi conversion is measure preserving for the four
given marginals, not merely for a common uniform measure. -/
theorem measurePreserving_quadPiEquiv (ν : Fin 4 → Measure Y)
    [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (quadPiEquiv Y)
      ((ν 0).prod ((ν 1).prod ((ν 2).prod (ν 3)))) (Measure.pi ν) := by
  refine ⟨(quadPiEquiv Y).measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (quadPiEquiv Y).measurable (MeasurableSet.univ_pi hs),
    quadPiEquiv_preimage_rectangle,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,
    Fin.prod_univ_four] ; ac_rfl

/-- Explicit nondependent reindexing of the four labels. Both directions
are ordinary precomposition; no dependent-family transports occur. -/
def labelPiEquiv (Y : Type*) [MeasurableSpace Y] (e : Fin 4 ≃ Fin 4) :
    (Fin 4 → Y) ≃ᵐ (Fin 4 → Y) where
  toEquiv :=
    { toFun := fun u j => u (e.symm j)
      invFun := fun u i => u (e i)
      left_inv := by intro u; funext i; exact congrArg u (e.symm_apply_apply i)
      right_inv := by intro u; funext j; exact congrArg u (e.apply_symm_apply j) }
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply (e.symm j)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply (e i)

theorem labelPiEquiv_preimage_rectangle (e : Fin 4 ≃ Fin 4) (s : Fin 4 → Set Y) :
    labelPiEquiv Y e ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => s (e i)) := by
  ext u
  change (∀ j ∈ (Set.univ : Set (Fin 4)), u (e.symm j) ∈ s j) ↔
    (∀ i ∈ (Set.univ : Set (Fin 4)), u i ∈ s (e i))
  constructor
  · intro h i hi
    simpa only [e.symm_apply_apply] using h (e i) (Set.mem_univ _)
  · intro h j hj
    simpa only [e.apply_symm_apply] using h (e.symm j) (Set.mem_univ _)

/-- The actual labeled marginals are preserved by Mathlib's general
measure-preserving permutation of finite dependent products. -/
theorem measurePreserving_labelPiEquiv (ν : Fin 4 → Measure Y)
    [∀ i, SigmaFinite (ν i)] (e : Fin 4 ≃ Fin 4) :
    MeasurePreserving (labelPiEquiv Y e)
      (Measure.pi (fun i => ν (e i))) (Measure.pi ν) := by
  have he : (labelPiEquiv Y e : (Fin 4 → Y) → (Fin 4 → Y)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => Y) e := by
    funext u j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact congrArg u (e.symm_apply_apply i)
  rw [he]
  exact measurePreserving_piCongrLeft (α := fun _ : Fin 4 => Y) ν e

end QuadMeasure

/-- First identify path positions 0,...,3, then transfer them to
the original cap labels by the actual permutation. -/
def orderedQuadEquiv (m : ℕ) (o : Order4) :
    Quad m ≃ᵐ (Fin 4 → unitSphere m) :=
  (quadPiEquiv (unitSphere m)).trans (labelPiEquiv (unitSphere m) (orderPerm o))

theorem orderedQuadEquiv_apply_order (m : ℕ) (o : Order4) (ho : o ∈ orders)
    (q : Quad m) (i : Fin 4) :
    orderedQuadEquiv m o q (orderFunction o i) = quadPiEquiv (unitSphere m) q i := by
  have hi : (orderPerm o).symm (orderFunction o i) = i := by
    rw [← orderPerm_apply o ho i, Equiv.symm_apply_apply]
  change quadPiEquiv (unitSphere m) q ((orderPerm o).symm (orderFunction o i)) =
    quadPiEquiv (unitSphere m) q i
  rw [hi]

theorem measurePreserving_orderedQuadEquiv (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (o : Order4) (ho : o ∈ orders) :
    MeasurePreserving (orderedQuadEquiv (n+1) o) (orderedQuadMeasure n hm k o)
      (Measure.pi (capMeasures (sphereInDimension (n+1) hm) k)) := by
  let ν : Fin 4 → Measure (unitSphere (n+1)) :=
    capMeasures (sphereInDimension (n+1) hm) k
  let : ∀ i, IsProbabilityMeasure (ν i) := capMeasures_isProbabilityMeasure _ _
  let ν' : Fin 4 → Measure (unitSphere (n+1)) := fun i => ν (orderPerm o i)
  let : ∀ i, IsProbabilityMeasure (ν' i) := fun i => inferInstance
  have h₁ := measurePreserving_quadPiEquiv ν'
  have h₂ := measurePreserving_labelPiEquiv ν (orderPerm o)
  have h := h₂.comp h₁
  change MeasurePreserving
    (orderedQuadEquiv (n+1) o)
    ((ν' 0).prod ((ν' 1).prod ((ν' 2).prod (ν' 3)))) (Measure.pi ν) at h
  simpa [ν',ν,orderPerm_apply o ho,orderFunction,orderedQuadMeasure,capMarginal] using h

theorem quadConfiguration_eq_orderedConfiguration (m : ℕ) (o : Order4)
    (ho : o ∈ orders) (q : Quad m) :
    quadConfiguration q =
      orderedConfiguration (configuration (orderedQuadEquiv m o q)) o := by
  funext i
  change euclideanSpaceEquiv m ((quadPiEquiv (unitSphere m) q i).1) =
    euclideanSpaceEquiv m ((orderedQuadEquiv m o q (orderFunction o i)).1)
  rw [orderedQuadEquiv_apply_order m o ho q i]

/-- Match a single weighted boundary integral to its original
ordered cap term. Distinctness is obtained almost everywhere from
the actual separated cap tube. The reindexing preserves the measure
including the assignment of each normalized cap to its own label. -/
theorem boundaryQuadIntegral_eq_orderedCapTerm
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (o : Order4) (ho : o ∈ orders) :
    boundaryQuadIntegral n hm k (firstFourBlade (n+1) hm) o =
      orderedCapTerm n hm k o := by
  let m := n+1
  let σ := (sphereMeasure m).real Set.univ
  let F := fun u : Fin 4 → unitSphere m => orderedChainCoefficient hm σ (configuration u) o
  let e := orderedQuadEquiv m o
  have he := measurePreserving_orderedQuadEquiv n hm k o ho
  change (∫ q, ambientRegularizedQuadScalar n (firstFourBlade m hm) (1,1,1) q
      ∂orderedQuadMeasure n hm k o) =
    ∫ u, F u ∂Measure.pi (capMeasures (sphereInDimension m hm) k)
  rw [← he.integral_comp' F]
  apply integral_congr_ae
  filter_upwards [ae_orderedQuadTube n hm k o] with q hq
  obtain ⟨h₁,h₂,h₃⟩ := orderedQuadTube_adjacent_ne n hm o ho q hq
  rw [ambientBoundaryQuadScalar_eq_fourOperator n hm q h₁ h₂ h₃,
    quadConfiguration_eq_orderedConfiguration m o ho q] ; rfl

/-- Verified exact fourth variation identity for every cap index in the
actual normalized plateau-profile sequence.

It factors through the actual moving kernel, rapid Eulerian recurrence,
joint Abel limit, nonsingular weighted integral representation, and the
exact ordered measure reindexing. No assumed shape formula remains in
the statement or proof. This declaration passed the final transitive
axiom gate on 24 November 2026. Its historical name is retained. -/
theorem fourthVariation_integral_identity (n : ℕ) (hm : 4 ≤ n+1) :
    HasFourthVariationIntegralIdentity n hm := by
  intro k
  rw [mixedCoefficient_eq_boundaryQuadIntegral_sum,
    ExistingOrderedCapIntegrability.localizedCapIntegral_eq_orderedCapTerm_sum]
  congr 1
  apply List.map_congr_left
  intro o ho
  exact boundaryQuadIntegral_eq_orderedCapTerm n hm k o ho

end CliffordAnalysis.SzegoDiagonals.ExistingAbelOrderedMeasure
