/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

/-!
# Convergence of regularized chains on a scale of normed spaces

The spaces below may be distinct Sobolev levels of the Hardy space. Each fixed
operator is continuous between its indicated levels, so loss of one derivative
does not force a false boundedness assertion on a single L² space.

The input `StrongApproximation` asks for pointwise strong convergence to the
identity and an eventual uniform operator-norm bound. These are precisely the
properties supplied by Abel contractions on each chosen Sobolev level.
This file proves the passage from those properties to convergence of a chain;
it does not establish the properties for the concrete spherical Abel operators.

The parameter index and filter are arbitrary, allowing three independent Abel
parameters with their product filter, rather than requiring a single parameter.
-/

noncomputable section

open Filter
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.AbelChain

variable {α E F : Type*} {l : Filter α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Strong convergence plus an eventual uniform norm bound permits a varying
input vector. This is the essential step in composing Abel-regularized chains. -/
theorem tendsto_apply_of_uniform_bound
    (A : α → E →L[ℝ] F) (A₀ : E →L[ℝ] F) (C : ℝ)
    (hbound : ∀ᶠ a in l, ‖A a‖ ≤ C)
    (hstrong : ∀ v : E, Tendsto (fun a => A a v) l (𝓝 (A₀ v)))
    {x : α → E} {x₀ : E} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => A a (x a)) l (𝓝 (A₀ x₀)) := by
  have hnorm : Tendsto (fun a => C * ‖x a - x₀‖) l (𝓝 0) := by
    have hc : Tendsto (fun _ : α => x₀) l (𝓝 x₀) := tendsto_const_nhds
    simpa using ((hx.sub hc).norm.const_mul C)
  have hzero : Tendsto (fun a => A a (x a - x₀)) l (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hnorm
    exact hbound.mono fun a ha =>
      ((A a).le_opNorm (x a - x₀)).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using hzero.add (hstrong x₀)

/-- The two analytic inputs expected from a family of Abel contractions on a
fixed normed Hardy/Sobolev space. No convergence assertion is hidden in a `sorry`. -/
structure StrongApproximation (A : α → E →L[ℝ] E) (l : Filter α) : Prop where
  bounded : ∃ C : ℝ, ∀ᶠ a in l, ‖A a‖ ≤ C
  strong : ∀ v : E, Tendsto (fun a => A a v) l (𝓝 v)

theorem StrongApproximation.apply_tendsto
    {A : α → E →L[ℝ] E} (hA : StrongApproximation A l)
    {x : α → E} {x₀ : E} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => A a (x a)) l (𝓝 x₀) := by
  obtain ⟨C, hC⟩ := hA.bounded
  exact tendsto_apply_of_uniform_bound A (ContinuousLinearMap.id ℝ E) C hC hA.strong hx

section Scale

variable {E₀ E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]

/-- Four fixed operators and three strongly convergent uniformly bounded
regularizers compose correctly across five separate regularity levels.

For the manuscript, take Eᵢ to be the Hardy subspace of H^(s+i), so each Lᵢ
loses one derivative. The specific Sobolev mapping properties and concrete Abel
approximation statements must be supplied when this theorem is instantiated. -/
theorem tendsto_fourfold_regularized_chain
    (L₁ : E₁ →L[ℝ] E₀) (L₂ : E₂ →L[ℝ] E₁)
    (L₃ : E₃ →L[ℝ] E₂) (L₄ : E₄ →L[ℝ] E₃)
    (A₁ : α → E₁ →L[ℝ] E₁) (A₂ : α → E₂ →L[ℝ] E₂)
    (A₃ : α → E₃ →L[ℝ] E₃)
    (hA₁ : StrongApproximation A₁ l) (hA₂ : StrongApproximation A₂ l)
    (hA₃ : StrongApproximation A₃ l) (v : E₄) :
    Tendsto
      (fun a => L₁ (A₁ a (L₂ (A₂ a (L₃ (A₃ a (L₄ v))))))) l
      (𝓝 (L₁ (L₂ (L₃ (L₄ v))))) := by
  have h₃ := (L₃.continuous.tendsto (L₄ v)).comp (hA₃.strong (L₄ v))
  have h₂ := (L₂.continuous.tendsto (L₃ (L₄ v))).comp (hA₂.apply_tendsto h₃)
  exact (L₁.continuous.tendsto (L₂ (L₃ (L₄ v)))).comp (hA₁.apply_tendsto h₂)

end Scale

end ClassicalAnalysis.SzegoDiagonals.AbelChain
