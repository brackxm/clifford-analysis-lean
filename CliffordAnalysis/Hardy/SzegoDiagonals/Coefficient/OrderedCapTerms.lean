/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.ChainIntegral

/-!
# Ordered Abel cap integrals

The scalar cap integrals and their finite-sum identity are independent of
the earlier Kerzman--Stein comparison criteria. Their original qualified
names are retained.
-/

@[expose] public section

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingOrderedCapComparison

open ExistingChainIntegral ExistingCapIntegral ExistingCenters ExistingChainCoefficient
open FiniteCoefficient

/-- One ordered actual Abel chain coefficient integrated against all
four concrete normalized cap marginals. -/
def orderedCapTerm
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (o : Order4) : ℝ :=
  ∫ u : Fin 4 → unitSphere (n + 1),
    orderedChainCoefficient hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (ExistingCenters.configuration u) o
    ∂Measure.pi
      (capMeasures (sphereInDimension (n + 1) hm) k)

/-- The precise, finite integrability obligation for the 24 ordered
explicit Abel-chain coefficients. It is separate from the proved
integrability of their total alternating sum. -/
def HasIntegrableOrderedCapTerms
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) : Prop :=
  ∀ o ∈ orders,
    Integrable
      (fun u : Fin 4 → unitSphere (n + 1) =>
        orderedChainCoefficient hm
          ((sphereMeasure (n + 1)).real Set.univ)
          (ExistingCenters.configuration u) o)
      (Measure.pi (capMeasures (sphereInDimension (n + 1) hm) k))

/-- The sum of a finite list of integrable real functions remains
integrable. -/
private theorem integrable_list_sum
    {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : β → α → ℝ)
    (l : List β) (h : ∀ b ∈ l, Integrable (f b) μ) :
    Integrable (fun x => (l.map (fun b => f b x)).sum) μ := by
  induction l with
  | nil =>
      change Integrable (0 : α → ℝ) μ
      exact integrable_zero _ _ μ
  | cons b bs ih =>
      have hb : Integrable (f b) μ := h b List.mem_cons_self
      have htail : ∀ a ∈ bs, Integrable (f a) μ := by
        intro a ha
        exact h a (List.mem_cons_of_mem b ha)
      change Integrable (f b + fun x => (bs.map (fun a => f a x)).sum) μ
      exact hb.add (ih htail)

/-- Integration commutes with a finite sum of *individually*
integrable real functions, preserving duplicate terms. -/
private theorem integral_list_sum
    {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : β → α → ℝ)
    (l : List β) (h : ∀ b ∈ l, Integrable (f b) μ) :
    (∫ x, (l.map (fun b => f b x)).sum ∂μ) =
      (l.map (fun b => ∫ x, f b x ∂μ)).sum := by
  induction l with
  | nil =>
      simp
  | cons b bs ih =>
      have hb : Integrable (f b) μ := h b List.mem_cons_self
      have htail : ∀ a ∈ bs, Integrable (f a) μ := by
        intro a ha
        exact h a (List.mem_cons_of_mem b ha)
      have hsum := integrable_list_sum μ f bs htail
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add hb hsum, ih htail]

/-- With the explicitly stated per-order integrability condition,
the separately verified cap integral is exactly the sum of the 24
ordered Abel-chain integrals in manuscript order. -/
theorem localizedCapIntegral_eq_orderedCapTerm_sum
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (hint : HasIntegrableOrderedCapTerms n hm k) :
    localizedCapIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k =
      (orders.map (orderedCapTerm n hm k)).sum := by
  rw [← ExistingChainIntegral.localizedChainIntegral_eq_capIntegral
    hm ((sphereMeasure (n + 1)).real Set.univ) k]
  unfold ExistingChainIntegral.localizedChainIntegral orderedCapTerm
  exact integral_list_sum
    (Measure.pi (capMeasures (sphereInDimension (n + 1) hm) k))
    (fun o u => orderedChainCoefficient hm
      ((sphereMeasure (n + 1)).real Set.univ)
      (ExistingCenters.configuration u) o)
    orders hint

end CliffordAnalysis.SzegoDiagonals.ExistingOrderedCapComparison
