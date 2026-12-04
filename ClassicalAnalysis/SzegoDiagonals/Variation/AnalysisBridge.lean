/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
# From a mixed derivative to an actual non-scalar value

This file supplies the elementary calculus and logical bridge used by the
counterexample.  It contains no `sorry` and no Szegő-specific analytic assumptions.

`mixedDirectional` uses Mathlib's actual derivative, rather than an abstract
operator supplied by an axiom.  Its nonvanishing forces a nonzero value in the
same open parameter set.  An integration theorem then transfers that witness to
an abstract domain/kernel API supplied by the user's existing development.

Proving the nonzero mixed derivative of the genuine Szegő diagonal is a separate,
substantial analytic obligation.  Taking that fact as a hypothesis below does not
prove it, and does not constitute an unconditional verification of the paper.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative at zero along the affine line through `x` in direction `v`. -/
def directionalDerivative (v : E) (f : E → ℝ) (x : E) : ℝ :=
  deriv (fun t : ℝ => f (x + t • v)) 0

/-- The first listed direction is the outermost derivative. -/
def mixedDirectional : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v :: vs, f => directionalDerivative v (mixedDirectional vs f)

/-- A function vanishing on an open set has zero directional derivatives there.

No differentiability hypothesis is needed: locality and the derivative of the
zero function suffice.  In particular, this does not use any shape-regularity
assertion about the Szegő kernel.
-/
theorem directionalDerivative_zero_on
    {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ∀ x ∈ U, f x = 0) (v : E) :
    ∀ x ∈ U, directionalDerivative v f x = 0 := by
  intro x hx
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto (0 : ℝ)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U :=
    ht (hU.mem_nhds hx)
  have heq : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) :=
    hmem.mono fun t ht => hf (x + t • v) ht
  simpa [directionalDerivative] using heq.deriv_eq

/-- Vanishing on an open set is preserved by any finite iterated directional
derivative, including the four coordinate derivatives in the manuscript. -/
theorem mixedDirectional_zero_on
    {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ∀ x ∈ U, f x = 0) (vs : List E) :
    ∀ x ∈ U, mixedDirectional vs f x = 0 := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
      exact directionalDerivative_zero_on hU ih v

/-- A nonzero iterated derivative at an interior parameter gives a nonzero
function value inside that same open set.  Consequently the eventual domain
witness cannot accidentally lie outside the admissible parameter region. -/
theorem exists_ne_zero_of_mixedDirectional_ne_zero
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {f : E → ℝ} (vs : List E)
    (hmixed : mixedDirectional vs f x₀ ≠ 0) :
    ∃ x ∈ U, f x ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ x ∈ U, f x = 0 := by
    intro x hx
    by_contra hfx
    exact h ⟨x, hx, hfx⟩
  exact hmixed (mixedDirectional_zero_on hU hz vs x₀ hx₀)

/-- Integration with an existing domain/Clifford/kernel development.

`diagonal Ω` must be instantiated with the actual Szegő diagonal from that
development.  `scalar` is its real-scalar embedding and `coeff` is a grade-four
coefficient.  The only algebraic fact used here is that `coeff` vanishes on real
scalars.  `admissible` should include all hypotheses of the assertion being
refuted, and `hfamily` must establish them for every parameter in `U`.

This is an explicitly conditional theorem: proving `hmixed` for the actual
kernel remains the analytic part of the counterexample.
-/
theorem exists_nonscalar_diagonal_of_mixedDirectional_ne_zero
    {Domain Value : Type*}
    (admissible : Domain → Prop)
    (diagonal : Domain → Value)
    (scalar : ℝ → Value)
    (coeff : Value → ℝ)
    (hcoeff_scalar : ∀ r : ℝ, coeff (scalar r) = 0)
    (family : E → Domain)
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hfamily : ∀ t ∈ U, admissible (family t))
    (vs : List E)
    (hmixed : mixedDirectional vs (fun t => coeff (diagonal (family t))) x₀ ≠ 0) :
    ∃ Ω : Domain, admissible Ω ∧ ∀ r : ℝ, diagonal Ω ≠ scalar r := by
  obtain ⟨t, ht, hnonzero⟩ :=
    exists_ne_zero_of_mixedDirectional_ne_zero hU hx₀ vs hmixed
  refine ⟨family t, hfamily t ht, ?_⟩
  intro r hscalar
  apply hnonzero
  rw [hscalar, hcoeff_scalar]

/-- Once the analytic factorization `g(t) = t^n H(t)` is established, positivity
of its continuous coefficient at zero gives positivity for small positive `t`.
The factorization is a visible hypothesis; it is not asserted by this file. -/
theorem eventually_pos_of_factorization
    {g H : ℝ → ℝ} (n : ℕ)
    (hH : ContinuousAt H 0) (hH0 : 0 < H 0)
    (hfactor : ∀ᶠ t : ℝ in 𝓝 0, g t = t ^ n * H t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < H t :=
    hH (Ioi_mem_nhds hH0)
  filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds,
    hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hfac hp ht
  rw [hfac]
  exact mul_pos (pow_pos ht n) hp

end ClassicalAnalysis.SzegoDiagonals
