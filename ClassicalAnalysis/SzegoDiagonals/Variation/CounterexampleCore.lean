/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.AnalysisBridge
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.GeneralDimension

@[expose] public section

/-!
# Conditional counterexample theorem, with no admitted proofs

This file is an integration layer for an existing Clifford/Szegő library. It
does not replace that library's definitions. `KernelAPI` records the precise
operations needed here; `LocalizedFamilies` records admissible parameter families.

The crucial analytic limit is an EXPLICIT hypothesis of the main theorem.
Its identification with the actual Szegő kernel is not proved by this file.
The concrete kernel construction and the analytic limit are supplied by
`CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.PlateauCounterexample`.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals

/-- The fields should be aliases/wrappers around the user's existing
definitions. In the concrete instantiation, the domain type supplies smoothness
and boundedness, while `admissible Ω` asserts `0 ∈ Ω`; `diagonalAtOrigin` is the
actual full Clifford-valued Szegő diagonal. Further geometric restrictions may
be added by an adapter. None of those meanings follows just from this abstract
record: the adapter is responsible for that identification. -/
structure KernelAPI (m : ℕ) where
  /-- The type of admissible smooth domains. -/
  Domain : Type
  /-- The algebra in which the kernel takes its values. -/
  Value : Type
  /-- The domains on which the kernel diagonal is defined. -/
  admissible : Domain → Prop
  /-- The kernel diagonal `S(0, 0)` at the origin. -/
  diagonalAtOrigin : Domain → Value
  /-- The real scalars `r ↦ r · 1` in the value algebra. -/
  scalar : ℝ → Value
  /-- The grade-four coordinate of a value. -/
  grade4 : Value → ℝ
  grade4_scalar : ∀ r : ℝ, grade4 (scalar r) = 0
  /-- The area of the unit sphere. -/
  sphereArea : ℝ
  sphereArea_pos : 0 < sphereArea

/-- The four bump amplitudes `t = (t₀, t₁, t₂, t₃)`. -/
abbrev Parameters := Fin 4 → ℝ

/-- The coordinate directions of the four bump amplitudes. -/
def coordinateDirection (i : Fin 4) : Parameters :=
  fun j => if j = i then 1 else 0

/-- The four coordinate directions of the amplitudes, in order. -/
def fourDirections : List Parameters :=
  [coordinateDirection 0, coordinateDirection 1,
   coordinateDirection 2, coordinateDirection 3]

/-- A sequence of localized four-bump families, with cap widths tending to
zero. The sequence of widths need not be exposed by the interface; the analytic
limit hypothesis below states exactly what is needed about the sequence.

The admissible amplitude radius may depend on the cap index. No uniform radius
as caps shrink is asserted or needed. -/
structure LocalizedFamilies {m : ℕ} (K : KernelAPI m) where
  /-- The `n`-th four-bump family of domains, indexed by the amplitudes. -/
  domain : ℕ → Parameters → K.Domain
  /-- The cap width of the `n`-th family. -/
  radius : ℕ → ℝ
  radius_pos : ∀ n, 0 < radius n
  admissible_family : ∀ n t,
    t ∈ Metric.ball (0 : Parameters) (radius n) → K.admissible (domain n t)

/-- The grade-four coefficient of the diagonal at the origin of the `n`-th localized domain, as a
function of the amplitudes. -/
def diagonalCoefficient {m : ℕ} (K : KernelAPI m)
    (F : LocalizedFamilies K) (n : ℕ) : Parameters → ℝ :=
  fun t => K.grade4 (K.diagonalAtOrigin (F.domain n t))

/-- The fourth mixed derivative `∂₀∂₁∂₂∂₃` at `t = 0` of the grade-four diagonal coefficient. -/
def mixedCoefficient {m : ℕ} (K : KernelAPI m)
    (F : LocalizedFamilies K) (n : ℕ) : ℝ :=
  mixedDirectional fourDirections (diagonalCoefficient K F n) 0

/-- The finite coefficient positivity and the actual analytic limit together
give an admissible domain with a non-real-scalar diagonal.

This proof uses a nonzero mixed derivative to obtain a witness inside the same
open admissible parameter ball. It does not require a formalization of the
stronger equal-amplitude asymptotic or a quantitative choice of cap width.
-/
theorem counterexample_of_variation_limit
    {m : ℕ} (hm : 4 ≤ m) (K : KernelAPI m) (F : LocalizedFamilies K)
    (hlimit : Tendsto (mixedCoefficient K F) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient m K.sphereArea))) :
    ∃ Ω : K.Domain, K.admissible Ω ∧
      ∀ r : ℝ, K.diagonalAtOrigin Ω ≠ K.scalar r := by
  have hpositive :=
    GeneralDimension.normalizedCenterCoefficient_pos hm K.sphereArea_pos
  have heventually : ∀ᶠ n : ℕ in atTop, 0 < mixedCoefficient K F n :=
    hlimit (Ioi_mem_nhds hpositive)
  obtain ⟨n, hn⟩ := heventually.exists
  have hzero : (0 : Parameters) ∈ Metric.ball 0 (F.radius n) := by
    simpa using F.radius_pos n
  exact exists_nonscalar_diagonal_of_mixedDirectional_ne_zero
    K.admissible K.diagonalAtOrigin K.scalar K.grade4 K.grade4_scalar
    (F.domain n) Metric.isOpen_ball hzero (F.admissible_family n)
    fourDirections (ne_of_gt hn)

/-- The universal real-scalar interpretation fails under the same explicit
analytic hypothesis. No conclusion is placed in a `sorry` in this file. -/
theorem not_universally_scalar_of_variation_limit
    {m : ℕ} (hm : 4 ≤ m) (K : KernelAPI m) (F : LocalizedFamilies K)
    (hlimit : Tendsto (mixedCoefficient K F) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient m K.sphereArea))) :
    ¬ (∀ Ω : K.Domain, K.admissible Ω →
      ∃ r : ℝ, K.diagonalAtOrigin Ω = K.scalar r) := by
  obtain ⟨Ω, hΩ, hnonscalar⟩ := counterexample_of_variation_limit hm K F hlimit
  intro hscalar
  obtain ⟨r, hr⟩ := hscalar Ω hΩ
  exact hnonscalar r hr

end ClassicalAnalysis.SzegoDiagonals
