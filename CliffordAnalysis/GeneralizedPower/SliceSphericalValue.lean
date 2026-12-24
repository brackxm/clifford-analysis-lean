/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceFueterSce
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal

/-!
# Slice regular functions on paravectors: spherical value, spherical derivative, splitting

[ADW21, §1.1.2, pp. 3–4, and §4, pp. 14–16], in the paravector model of
`GeneralizedPower/SliceMonogenic.lean`: a point `x₀ + x` of `ℝ^{n+1}` is a pair
`(x₀, x) : ℝ × ℝⁿ`, the circularization of `D ⊆ ℂ` is `Ω_D = axialSliceDomain D`, and values are
in `Cl_{0,n}`.

* `sliceFunction`, `IsHolomorphicStem`, `IsSliceRegularOn`, `IsSlicePreservingOn` —
  **Definition 1.1** (p. 4): a holomorphic stem function `F = F₁ + ıF₂ : D → ℝₙ ⊗ ℂ` is, in the
  basis `e_A` of `Cl_{0,n}`, a family `F_A = α_A + iβ_A` of holomorphic `F_A : D → ℂ` with
  `F_A(z̄) = conj F_A(z)` (`F₁ = ∑ α_A e_A` even and `F₂ = ∑ β_A e_A` odd in `β`), and
  `I(F)(α + Iβ) = F₁ + I F₂ = ∑_A S_C[F_A] e_A`. `f` is slice preserving when `F₁`, `F₂` are real,
  `f = S_C[F]`. For `D` open, connected, symmetric and meeting `ℝ`, slice regularity is slice
  monogenicity (`isSliceRegularOn_iff_isSliceMonogenicOn`, [DDG23, Theorem 2.6]).
* `sphericalValue`, `sphericalDerivative` — **Definition 4.1** (p. 15):
  `f°_s(x) = ½ (f(x) + f(xᶜ))` and `f'_s(x) = (x − xᶜ)⁻¹ (f(x) − f(xᶜ))` off the real axis
  (`sphericalDerivative_eq_ring_inverse`); on the axis `f'_s` is given the value `∂f/∂x₀`.
  For `f = I(F)`: `f°_s = I(F₁)` (`sphericalValue_eq_sum_re`), `f'_s = I(F₂/Im z)` off the axis
  (`sphericalDerivative_eq_sum_im`), and `f'_s = ∑_A b_A(x₀, |x|²) e_A` on all of `Ω_D`, axis
  included, with the smooth coefficient `b = holB F_A` (`sphericalDerivative_eq_sum_holB`): so the
  value on the axis is the extension by continuity (`contDiffOn_sphericalDerivative`). Both are
  constant on the spheres `{α + Jβ : J ∈ S}` (`sphericalValue_eq_of_euclideanNorm_eq`,
  `sphericalDerivative_eq_of_euclideanNorm_eq`).
* `sphericalValue_eq_cliffordScalarCoord` — **Remark 4.2**: for `f` slice preserving,
  `f°_s = (f)₀`.
* `eq_sphericalValue_add_mul_sphericalDerivative` — `f(x₀ + x) = f°_s + x f'_s` (p. 15).
* `bijective_splittingMap`, `bijective_splittingMap_splittingBasis` — **Lemma 4.3** (the
  Splitting Lemma, p. 15): `(f_ℓ)_ℓ ↦ ∑_ℓ f_ℓ b_ℓ` is a bijection from `S_R(Ω_D)^{2ⁿ}` onto
  `S(Ω_D)`, for every real basis `(b_ℓ)` of `ℝₙ`, in particular a splitting basis
  `{1, J, J₁, JJ₁, …, J_h, JJ_h}`. Functions on `Ω_D` are compared on `Ω_D` only.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Slice functions -/

/-- **The slice function `I(F)`** of the stem function `F = ∑_A F_A e_A` [ADW21, Definition 1.1,
p. 4]: `I(F)(α + Iβ) = F₁(α + iβ) + I F₂(α + iβ)` with `F₁ = ∑_A Re F_A e_A`,
`F₂ = ∑_A Im F_A e_A`, that is `∑_A S_C[F_A] e_A`. -/
def sliceFunction (F : Finset (Fin n) → ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ∑ A, sliceExtension (F A) p * euclideanCliffordBasis n A

/-- **A holomorphic stem function on `D`** [ADW21, §1.1.2, p. 3]: `F_A(z̄) = conj F_A(z)`, i.e.
`F₁` even and `F₂` odd in `β`, and every `F_A` holomorphic on `D`. -/
def IsHolomorphicStem (F : Finset (Fin n) → ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ A, DifferentiableOn ℂ (F A) D ∧ ∀ z ∈ D, F A (conj z) = conj (F A z)

/-- **Slice regular functions on `Ω_D`** [ADW21, Definition 1.1, p. 4]: `f = I(F)` on `Ω_D` for a
holomorphic stem function `F` on `D`. -/
def IsSliceRegularOn (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (D : Set ℂ) :
    Prop :=
  ∃ F, IsHolomorphicStem F D ∧ EqOn f (sliceFunction F) (axialSliceDomain D)

/-- **Slice preserving regular functions on `Ω_D`** [ADW21, Definition 1.1, p. 4]: the stem has
real `F₁`, `F₂`, so `f = S_C[F]` with `F` intrinsic holomorphic on `D`. -/
def IsSlicePreservingOn (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (D : Set ℂ) :
    Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z ∈ D, F (conj z) = conj (F z)) ∧
    EqOn f (sliceExtension F) (axialSliceDomain D)

private theorem isCauchyRiemannAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E →L[ℝ] E} {ι : Type*} (s : Finset ι) {g : ι → ℂ → E} {z : ℂ}
    (hg : ∀ i ∈ s, IsCauchyRiemannAt J (g i) z) :
    IsCauchyRiemannAt J (fun w => ∑ i ∈ s, g i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨differentiableAt_const _, ?_⟩
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- `I(F)` is slice monogenic on `Ω_D` for a holomorphic stem `F` on an open symmetric `D`. -/
theorem isSliceMonogenicOn_sliceFunction {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {F : Finset (Fin n) → ℂ → ℂ} (hF : IsHolomorphicStem F D) :
    IsSliceMonogenicOn (sliceFunction F) (axialSliceDomain D) := by
  intro η z hz
  have heq : sliceCoord (sliceFunction F) η = fun w => ∑ A, sliceCoord
      (fun p => sliceExtension (F A) p * euclideanCliffordBasis n A) η w := by
    funext w
    simp [sliceCoord, sliceFunction, map_sum]
  rw [heq]
  exact isCauchyRiemannAt_sum _ fun A _ =>
    isSliceMonogenicOn_sliceExtension_mul hD hsymm (hF A).2 (hF A).1 _ η z hz

private theorem continuous_slicePoint (η : unitSphere n) : Continuous (slicePoint η) := by
  unfold slicePoint
  fun_prop

/-- **Slice regular functions are slice monogenic** on `Ω_D`, `D` open and symmetric. -/
theorem IsSliceRegularOn.isSliceMonogenicOn {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceRegularOn f D) : IsSliceMonogenicOn f (axialSliceDomain D) := by
  obtain ⟨F, hF, hfF⟩ := hf
  intro η z hz
  refine (isSliceMonogenicOn_sliceFunction hD hsymm hF η z hz).congr_of_eventuallyEq ?_
  have hV : IsOpen (axialSliceDomain (n := n) D) := isOpen_axialSliceDomain hD hsymm
  filter_upwards [(continuous_slicePoint η).continuousAt.preimage_mem_nhds (hV.mem_nhds hz)]
    with w hw
  simp only [sliceCoord, hfF hw]

/-- **Slice regular = slice monogenic** [ADW21, Definition 1.1, p. 4; DDG23, Theorem 2.6, p. 6]:
on `Ω_D`, `D` open, connected, symmetric and meeting `ℝ`, `n ≥ 1` (a unit vector `η₀` exists). -/
theorem isSliceRegularOn_iff_isSliceMonogenicOn {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    (η₀ : unitSphere n) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    IsSliceRegularOn f D ↔ IsSliceMonogenicOn f (axialSliceDomain D) :=
  ⟨fun hf => hf.isSliceMonogenicOn hD hsymm, fun hf =>
    ⟨fun A => sliceComponent f η₀ A,
      fun A => ⟨differentiableOn_sliceComponent hsymm hf η₀ A,
        fun z _ => sliceComponent_conj f η₀ A z⟩,
      fun _ hp => eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ hp⟩⟩

/-! ## Spherical value and spherical derivative -/

/-- `xᶜ = (x₀, −x)`. -/
theorem ckConjMap_apply (p : ℝ × EuclideanPoint n) : ckConjMap p = (p.1, -p.2) := rfl

/-- **The spherical value** `f°_s(x) = ½ (f(x) + f(xᶜ))` [ADW21, Definition 4.1, p. 15],
`xᶜ = x₀ − x`. -/
def sphericalValue (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (f p + f (ckConjMap p))

/-- **The spherical derivative** `f'_s(x) = (x − xᶜ)⁻¹ (f(x) − f(xᶜ))` [ADW21, Definition 4.1,
p. 15] off the real axis, where `(x − xᶜ)⁻¹ = (2x)⁻¹ = −x/(2|x|²)`
(`sphericalDerivative_eq_ring_inverse`); on the axis, where the source extends it by continuity,
the value `∂f/∂x₀` (`sphericalDerivative_eq_sum_holB`, `contDiffOn_sphericalDerivative`). -/
def sphericalDerivative (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if p.2 = 0 then smoothCKTimeDerivative f p
  else (-(2 * euclideanNormSq p.2)⁻¹) • (ιₙ p.2 * (f p - f (ckConjMap p)))

/-- `f'_s` off the axis. -/
theorem sphericalDerivative_of_ne (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) :
    sphericalDerivative f p =
      (-(2 * euclideanNormSq p.2)⁻¹) • (ιₙ p.2 * (f p - f (ckConjMap p))) := by
  simp only [sphericalDerivative, hp, ↓reduceIte]

/-- `f'_s = ∂f/∂x₀` on the axis. -/
theorem sphericalDerivative_of_eq_zero (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    {p : ℝ × EuclideanPoint n} (hp : p.2 = 0) :
    sphericalDerivative f p = smoothCKTimeDerivative f p := by
  simp only [sphericalDerivative, hp, ↓reduceIte]

/-- Off the axis, `f'_s(x) = (x − xᶜ)⁻¹ (f(x) − f(xᶜ))` with the inverse in `Cl_{0,n}`. -/
theorem sphericalDerivative_eq_ring_inverse
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    sphericalDerivative f p =
      Ring.inverse (ckParavector p - ckParavector (ckConjMap p)) * (f p - f (ckConjMap p)) := by
  have hs : euclideanNormSq p.2 ≠ 0 := (euclideanNormSq_pos hp).ne'
  have hsub : ckParavector p - ckParavector (ckConjMap p) = (2 : ℝ) • ιₙ p.2 := by
    simp only [ckParavector, ckConjMap_apply, map_neg]
    rw [two_smul]
    abel
  have h1 : (2 : ℝ) • ιₙ p.2 * ((-(2 * euclideanNormSq p.2)⁻¹) • ιₙ p.2) = 1 := by
    rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul]
    rw [show 2 * -(2 * euclideanNormSq p.2)⁻¹ * -euclideanNormSq p.2 = 1 by field_simp, one_smul]
  have h2 : (-(2 * euclideanNormSq p.2)⁻¹) • ιₙ p.2 * ((2 : ℝ) • ιₙ p.2) = 1 := by
    rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul]
    rw [show -(2 * euclideanNormSq p.2)⁻¹ * 2 * -euclideanNormSq p.2 = 1 by field_simp, one_smul]
  set u : (EuclideanCliffordAlgebra n)ˣ := ⟨_, _, h1, h2⟩
  rw [hsub, show (2 : ℝ) • ιₙ p.2 = (u : EuclideanCliffordAlgebra n) from rfl, Ring.inverse_unit,
    sphericalDerivative_of_ne f hp]
  show _ = ((-(2 * euclideanNormSq p.2)⁻¹) • ιₙ p.2) * _
  rw [smul_mul_assoc]

/-- **`f(x₀ + x) = f°_s(x₀ + x) + x f'_s(x₀ + x)`** [ADW21, p. 15], at every point. -/
theorem eq_sphericalValue_add_mul_sphericalDerivative
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    f p = sphericalValue f p + ιₙ p.2 * sphericalDerivative f p := by
  by_cases hp : p.2 = 0
  · have hc : ckConjMap p = p := by rw [ckConjMap_apply, hp, neg_zero, ← hp]
    rw [sphericalValue, hc, hp, map_zero, zero_mul, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  · have hs : euclideanNormSq p.2 ≠ 0 := (euclideanNormSq_pos hp).ne'
    rw [sphericalValue, sphericalDerivative_of_ne f hp, mul_smul_comm, ← mul_assoc, ι_mul_ι_self,
      smul_mul_assoc, one_mul, smul_smul]
    rw [show -(2 * euclideanNormSq p.2)⁻¹ * -euclideanNormSq p.2 = 1 / 2 by field_simp]
    module

/-! ### Values from a decomposition `∑ᵢ (αᵢ + βᵢ x) cᵢ` -/

/-- The spherical value of `f` with `f(x) = ∑ᵢ (αᵢ + βᵢ x) cᵢ`, `f(xᶜ) = ∑ᵢ (αᵢ − βᵢ x) cᵢ`. -/
theorem sphericalValue_of_eq {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (c : ι → EuclideanCliffordAlgebra n) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n}
    (h₁ : f p = ∑ i ∈ s, (α i • (1 : EuclideanCliffordAlgebra n) + β i • ιₙ p.2) * c i)
    (h₂ : f (ckConjMap p) =
      ∑ i ∈ s, (α i • (1 : EuclideanCliffordAlgebra n) - β i • ιₙ p.2) * c i) :
    sphericalValue f p = ∑ i ∈ s, α i • c i := by
  rw [sphericalValue, h₁, h₂, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]
  module

/-- The spherical derivative of `f` with `f(x) = ∑ᵢ (αᵢ + βᵢ x) cᵢ`,
`f(xᶜ) = ∑ᵢ (αᵢ − βᵢ x) cᵢ`, off the axis. -/
theorem sphericalDerivative_of_eq {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (c : ι → EuclideanCliffordAlgebra n) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0)
    (h₁ : f p = ∑ i ∈ s, (α i • (1 : EuclideanCliffordAlgebra n) + β i • ιₙ p.2) * c i)
    (h₂ : f (ckConjMap p) =
      ∑ i ∈ s, (α i • (1 : EuclideanCliffordAlgebra n) - β i • ιₙ p.2) * c i) :
    sphericalDerivative f p = ∑ i ∈ s, β i • c i := by
  have hs : euclideanNormSq p.2 ≠ 0 := (euclideanNormSq_pos hp).ne'
  have hd : f p - f (ckConjMap p) = (2 : ℝ) • (ιₙ p.2 * ∑ i ∈ s, β i • c i) := by
    rw [h₁, h₂, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm]
    module
  rw [sphericalDerivative_of_ne f hp, hd, mul_smul_comm, ← mul_assoc, ι_mul_ι_self, smul_mul_assoc,
    one_mul, smul_smul, smul_smul]
  rw [show -(2 * euclideanNormSq p.2)⁻¹ * 2 * -euclideanNormSq p.2 = 1 by field_simp, one_smul]

private theorem sliceExtension_apply (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension F p = (F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • 1 +
      ((F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im / euclideanNorm p.2) • ιₙ p.2 := by
  rw [sliceExtension, Algebra.algebraMap_eq_smul_one, div_eq_mul_inv]

private theorem sliceExtension_ckConjMap (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension F (ckConjMap p) = (F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • 1 -
      ((F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im / euclideanNorm p.2) • ιₙ p.2 := by
  rw [sliceExtension_apply, ckConjMap_apply]
  simp only [euclideanNorm_neg, map_neg, smul_neg, sub_eq_add_neg]

/-- `(a + x b)(xᶜ) = a − x b`. -/
theorem smoothAxial_ckConjMap (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b (ckConjMap p) =
      a (p.1, euclideanNormSq p.2) • 1 - b (p.1, euclideanNormSq p.2) • ιₙ p.2 := by
  simp only [smoothAxial, ckConjMap_apply, euclideanNormSq_neg, map_neg, smul_neg,
    sub_eq_add_neg]

/-- `Ω_D` is closed under `x ↦ xᶜ`. -/
theorem ckConjMap_mem_axialSliceDomain {D : Set ℂ} {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) : ckConjMap p ∈ axialSliceDomain D := by
  simpa [axialSliceDomain, ckConjMap_apply, euclideanNorm_neg] using hp

/-! ### The slice functions of a stem -/

section Stem

variable {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
  {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- **`f°_s = I(F₁)`** [ADW21, Definition 4.1, p. 15]: for `f = I(F)` on `Ω_D`,
`f°_s(x₀ + x) = ∑_A Re F_A(x₀ + i|x|) e_A`. -/
theorem sphericalValue_eq_sum_re (hf : EqOn f (sliceFunction F) (axialSliceDomain D))
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) :
    sphericalValue f p = ∑ A, (F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re •
      euclideanCliffordBasis n A := by
  refine sphericalValue_of_eq _ _
    (fun A => (F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im / euclideanNorm p.2) _ ?_ ?_
  · rw [hf hp, sliceFunction]
    exact Finset.sum_congr rfl fun A _ => by rw [sliceExtension_apply]
  · rw [hf (ckConjMap_mem_axialSliceDomain hp), sliceFunction]
    exact Finset.sum_congr rfl fun A _ => by rw [sliceExtension_ckConjMap]

/-- **`f'_s = I(F₂/Im z)`** off the real axis [ADW21, Definition 4.1, p. 15]: for `f = I(F)` on
`Ω_D`, `f'_s(x₀ + x) = ∑_A (Im F_A(x₀ + i|x|)/|x|) e_A`. -/
theorem sphericalDerivative_eq_sum_im (hf : EqOn f (sliceFunction F) (axialSliceDomain D))
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    sphericalDerivative f p = ∑ A, ((F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im /
      euclideanNorm p.2) • euclideanCliffordBasis n A := by
  refine sphericalDerivative_of_eq _
    (fun A => (F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re) _ _ hp2 ?_ ?_
  · rw [hf hp, sliceFunction]
    exact Finset.sum_congr rfl fun A _ => by rw [sliceExtension_apply]
  · rw [hf (ckConjMap_mem_axialSliceDomain hp), sliceFunction]
    exact Finset.sum_congr rfl fun A _ => by rw [sliceExtension_ckConjMap]

/-- `f = ∑_A (a_A(x₀, |x|²) + x b_A(x₀, |x|²)) e_A` on `Ω_D`, `a_A = holA F_A`, `b_A = holB F_A`. -/
theorem eqOn_sum_smoothAxial (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    EqOn f (fun p => ∑ A, smoothAxial n (holA (F A)) (holB (F A)) p * euclideanCliffordBasis n A)
      (axialSliceDomain D) := by
  intro p hp
  rw [hf hp, sliceFunction]
  exact Finset.sum_congr rfl fun A _ => by
    rw [sliceExtension_eq_smoothAxial (hF A).2 hp]

end Stem

/-! ### Across the axis -/

/-- `∑ᵢ Gᵢ cᵢ` is smooth where the `Gᵢ` are. -/
theorem contDiffOn_ckCoordinates_sum_mul_const {ι : Type*} [Fintype ι]
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {V : Set (ℝ × EuclideanPoint n)} (hG : ∀ i, ContDiffOn ℝ ∞ (ckCoordinates (G i)) V) :
    ContDiffOn ℝ ∞ (ckCoordinates fun q => ∑ i, G i q * c i) V := by
  have hcoord : ckCoordinates (fun q => ∑ i, G i q * c i) =
      fun q => ∑ i, cliffordCoordMulRight (c i) (ckCoordinates (G i) q) := by
    funext q
    simp [cliffordCoordMulRight_eq, ckCoordinates, map_sum]
  rw [hcoord]
  exact ContDiffOn.sum fun i _ => (cliffordCoordMulRight (c i)).contDiff.comp_contDiffOn (hG i)

/-- `∂₀ (∑ᵢ (aᵢ + x bᵢ) cᵢ) = ∑ᵢ (∂₀aᵢ + x ∂₀bᵢ) cᵢ` on `axialDomain n U`. -/
theorem smoothCKTimeDerivative_eqOn_sum {ι : Type*} [Fintype ι] {U : Set (ℝ × ℝ)}
    {a b : ι → ℝ × ℝ → ℝ} (c : ι → EuclideanCliffordAlgebra n) (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : EqOn g (fun p => ∑ i, smoothAxial n (a i) (b i) p * c i) (axialDomain n U)) :
    EqOn (smoothCKTimeDerivative g)
      (fun p => ∑ i, smoothAxial n (axialTimeDeriv (a i)) (axialTimeDeriv (b i)) p * c i)
      (axialDomain n U) := by
  have hV := isOpen_axialDomain (n := n) hU
  intro p hp
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq (hg.eventuallyEq_of_mem (hV.mem_nhds hp)),
    smoothCKTimeDerivative_sum_mul_const _ _ fun i _ =>
      ((contDiffOn_ckCoordinates_smoothAxial (ha i) (hb i)).contDiffAt
        (hV.mem_nhds hp)).differentiableAt (by simp)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smoothCKTimeDerivative_smoothAxial_of_mem hU (ha i) (hb i) hp]

/-- `∑ᵢ aᵢ(x₀, |x|²) cᵢ = ∑ᵢ (aᵢ + x 0) cᵢ`. -/
theorem sum_smul_eq_sum_smoothAxial {ι : Type*} [Fintype ι] (a : ι → ℝ × ℝ → ℝ)
    (c : ι → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    ∑ i, a i (p.1, euclideanNormSq p.2) • c i =
      ∑ i, smoothAxial n (a i) (fun _ => 0) p * c i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smoothAxial]

section Stem

variable {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
  {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- **`f°_s = ∑_A a_A(x₀, |x|²) e_A`** on `Ω_D`, `a_A = holA F_A`. -/
theorem sphericalValue_eq_sum_holA (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) :
    sphericalValue f p =
      ∑ A, holA (F A) (p.1, euclideanNormSq p.2) • euclideanCliffordBasis n A :=
  sphericalValue_of_eq _ _ (fun A => holB (F A) (p.1, euclideanNormSq p.2)) _
    (by rw [eqOn_sum_smoothAxial hF hf hp]; rfl)
    (by
      rw [eqOn_sum_smoothAxial hF hf (ckConjMap_mem_axialSliceDomain hp)]
      exact Finset.sum_congr rfl fun A _ => by rw [smoothAxial_ckConjMap])

/-- **The spherical derivative across the axis** [ADW21, Definition 4.1 and the remark after it,
p. 15]: on `Ω_D`, axis included, `f'_s = ∑_A b_A(x₀, |x|²) e_A` with `b_A = holB F_A` smooth
across the axis (`contDiffOn_holA_holB`); on the axis `∂f/∂x₀ = ∑_A b_A(x₀, 0) e_A`. -/
theorem sphericalDerivative_eq_sum_holB (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hF : IsHolomorphicStem F D) (hf : EqOn f (sliceFunction F) (axialSliceDomain D))
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) :
    sphericalDerivative f p =
      ∑ A, holB (F A) (p.1, euclideanNormSq p.2) • euclideanCliffordBasis n A := by
  have hfa := eqOn_sum_smoothAxial hF hf
  by_cases hp2 : p.2 = 0
  · have hVeq := axialSliceDomain_eq_axialDomain (n := n) hsymm
    have hU := isOpen_holDomain hD
    have hp' : p ∈ axialDomain n (holDomain D) := hVeq ▸ hp
    rw [sphericalDerivative_of_eq_zero f hp2,
      smoothCKTimeDerivative_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).1)
        (fun A => (contDiffOn_holA_holB hD (hF A).1).2) (hVeq ▸ hfa) hp']
    refine Finset.sum_congr rfl fun A _ => ?_
    have hCR := (holA_holB_cauchyRiemann hD (hF A).1 (hF A).2 hp').1
    have h0 : euclideanNormSq (0 : EuclideanPoint n) = 0 := euclideanNormSq_eq_zero_iff.2 rfl
    simp only [smoothAxial, hp2, map_zero, smul_zero, add_zero] at hCR ⊢
    rw [hCR, h0, mul_zero, zero_mul, add_zero, smul_mul_assoc, one_mul]
  · refine sphericalDerivative_of_eq _ (fun A => holA (F A) (p.1, euclideanNormSq p.2)) _ _ hp2
      (by rw [hfa hp]; rfl) ?_
    rw [hfa (ckConjMap_mem_axialSliceDomain hp)]
    exact Finset.sum_congr rfl fun A _ => by rw [smoothAxial_ckConjMap]

/-- **The spherical value is smooth** on `Ω_D`. -/
theorem contDiffOn_sphericalValue (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hF : IsHolomorphicStem F D) (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    ContDiffOn ℝ ∞ (ckCoordinates (sphericalValue f)) (axialSliceDomain D) := by
  have h := contDiffOn_ckCoordinates_sum_mul_const (euclideanCliffordBasis n) fun A =>
    contDiffOn_ckCoordinates_smoothAxial (n := n) (contDiffOn_holA_holB hD (hF A).1).1
      (contDiffOn_const (c := (0 : ℝ)))
  rw [← axialSliceDomain_eq_axialDomain hsymm] at h
  refine h.congr fun p hp => ?_
  simp only [ckCoordinates]
  rw [sphericalValue_eq_sum_holA hF hf hp, sum_smul_eq_sum_smoothAxial]

/-- **The spherical derivative extends smoothly across the axis** [ADW21, p. 15]: with its value
`∂f/∂x₀` on the axis it is smooth on `Ω_D`. -/
theorem contDiffOn_sphericalDerivative (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hF : IsHolomorphicStem F D) (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    ContDiffOn ℝ ∞ (ckCoordinates (sphericalDerivative f)) (axialSliceDomain D) := by
  have h := contDiffOn_ckCoordinates_sum_mul_const (euclideanCliffordBasis n) fun A =>
    contDiffOn_ckCoordinates_smoothAxial (n := n) (contDiffOn_holA_holB hD (hF A).1).2
      (contDiffOn_const (c := (0 : ℝ)))
  rw [← axialSliceDomain_eq_axialDomain hsymm] at h
  refine h.congr fun p hp => ?_
  simp only [ckCoordinates]
  rw [sphericalDerivative_eq_sum_holB hD hsymm hF hf hp, sum_smul_eq_sum_smoothAxial]

/-- **The spherical value is constant on the spheres `{α + Jβ : J ∈ S}`** [ADW21, p. 15]. -/
theorem sphericalValue_eq_of_euclideanNorm_eq
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p q : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hq : q ∈ axialSliceDomain D) (h₁ : p.1 = q.1)
    (h₂ : euclideanNorm p.2 = euclideanNorm q.2) : sphericalValue f p = sphericalValue f q := by
  rw [sphericalValue_eq_sum_re hf hp, sphericalValue_eq_sum_re hf hq, h₁, h₂]

/-- **The spherical derivative is constant on the spheres `{α + Jβ : J ∈ S}`** [ADW21, p. 15],
the axis included. -/
theorem sphericalDerivative_eq_of_euclideanNorm_eq (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p q : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hq : q ∈ axialSliceDomain D) (h₁ : p.1 = q.1)
    (h₂ : euclideanNorm p.2 = euclideanNorm q.2) :
    sphericalDerivative f p = sphericalDerivative f q := by
  rw [sphericalDerivative_eq_sum_holB hD hsymm hF hf hp,
    sphericalDerivative_eq_sum_holB hD hsymm hF hf hq, h₁, ← sq_euclideanNorm, h₂,
    sq_euclideanNorm]

end Stem

/-- **Remark 4.2** [ADW21, p. 15]: the spherical value of a slice preserving function is its
real part, `f°_s = (f)₀`, on `Ω_D`. -/
theorem sphericalValue_eq_cliffordScalarCoord {D : Set ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSlicePreservingOn f D)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) :
    sphericalValue f p = cliffordScalarCoord n (f p) • 1 := by
  obtain ⟨F, -, -, hfF⟩ := hf
  rw [sphericalValue, hfF hp, hfF (ckConjMap_mem_axialSliceDomain hp), sliceExtension_apply,
    sliceExtension_ckConjMap]
  simp only [map_add, map_smul, cliffordScalarCoord_one, cliffordScalarCoord_ι, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  module

/-! ## The Splitting Lemma -/

/-- `S_R(Ω_D)` [ADW21, Definition 1.1, p. 4]: the slice preserving regular functions, as
functions on `Ω_D`. -/
def slicePreservingFunctions (D : Set ℂ) :
    Set (axialSliceDomain (n := n) D → EuclideanCliffordAlgebra n) :=
  {g | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z ∈ D, F (conj z) = conj (F z)) ∧
    ∀ p, g p = sliceExtension F p}

/-- `S(Ω_D)` [ADW21, Definition 1.1, p. 4]: the slice regular functions, as functions on
`Ω_D`. -/
def sliceRegularFunctions (D : Set ℂ) :
    Set (axialSliceDomain (n := n) D → EuclideanCliffordAlgebra n) :=
  {g | ∃ F, IsHolomorphicStem F D ∧ ∀ p, g p = sliceFunction F p}

/-- `S_C` is real linear: `S_C[∑ᵢ rᵢ Gᵢ] = ∑ᵢ rᵢ S_C[Gᵢ]`. -/
private theorem sliceExtension_sum_smul {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (G : ι → ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension (fun z => ∑ i ∈ s, (r i : ℂ) * G i z) p =
      ∑ i ∈ s, r i • sliceExtension (G i) p := by
  simp only [sliceExtension_apply, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Finset.sum_smul, Finset.sum_div, smul_add, Finset.sum_add_distrib,
    smul_smul, mul_div_assoc]

private theorem sum_sliceExtension_mul_eq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (G : ι → ℂ → ℂ) (c : ι → EuclideanCliffordAlgebra n) (d : κ → EuclideanCliffordAlgebra n)
    (r : ι → κ → ℝ) (hc : ∀ i ∈ s, c i = ∑ j ∈ t, r i j • d j) (p : ℝ × EuclideanPoint n) :
    ∑ i ∈ s, sliceExtension (G i) p * c i =
      ∑ j ∈ t, sliceExtension (fun z => ∑ i ∈ s, (r i j : ℂ) * G i z) p * d j := by
  simp_rw [sliceExtension_sum_smul, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]

private theorem stem_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) {G : ι → ℂ → ℂ} {D : Set ℂ}
    (hG : ∀ i ∈ s, DifferentiableOn ℂ (G i) D ∧ ∀ z ∈ D, G i (conj z) = conj (G i z)) :
    DifferentiableOn ℂ (fun z => ∑ i ∈ s, (r i : ℂ) * G i z) D ∧
      ∀ z ∈ D, (fun z => ∑ i ∈ s, (r i : ℂ) * G i z) (conj z) =
        conj ((fun z => ∑ i ∈ s, (r i : ℂ) * G i z) z) :=
  ⟨DifferentiableOn.fun_sum fun i hi => (differentiableOn_const _).mul (hG i hi).1,
    fun z hz => by
      simp only [map_sum, map_mul, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i hi => by rw [(hG i hi).2 z hz]⟩

/-- **The splitting map** `(f_ℓ)_ℓ ↦ ∑_ℓ f_ℓ b_ℓ` of [ADW21, Lemma 4.3, p. 15], for constants
`b_ℓ ∈ ℝₙ`, on functions on `Ω_D`. -/
def splittingMap {D : Set ℂ} {ι : Type*} [Fintype ι] (b : ι → EuclideanCliffordAlgebra n)
    (g : ι → slicePreservingFunctions (n := n) D) :
    axialSliceDomain (n := n) D → EuclideanCliffordAlgebra n :=
  fun p => ∑ i, (g i).1 p * b i

/-- `∑_ℓ f_ℓ b_ℓ` is slice regular: `S_R(Ω_D) · ℝₙ ⊆ S(Ω_D)`. -/
theorem splittingMap_mem {D : Set ℂ} {ι : Type*} [Fintype ι] (b : ι → EuclideanCliffordAlgebra n)
    (g : ι → slicePreservingFunctions (n := n) D) :
    splittingMap b g ∈ sliceRegularFunctions D := by
  choose G hGd hGi hG using fun i => (g i).2
  refine ⟨fun A z => ∑ i, ((𝔈 (b i) A : ℝ) : ℂ) * G i z,
    fun A => stem_sum _ _ fun i _ => ⟨hGd i, hGi i⟩, fun p => ?_⟩
  simp only [splittingMap, hG, sliceFunction]
  exact sum_sliceExtension_mul_eq _ _ G b (euclideanCliffordBasis n) (fun i A => 𝔈 (b i) A)
    (fun i _ => (sum_coord_smul_basis (b i)).symm) p

private theorem sum_add_smul_mul {ι : Type*} [Fintype ι] (x : EuclideanPoint n) (α β : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra n) (σ : ℝ) :
    ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) + (σ * β i) • ιₙ x) * b i =
      ∑ i, α i • b i + σ • (ιₙ x * ∑ i, β i • b i) := by
  rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]

private theorem eq_of_sum_mul_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n)) (x : EuclideanPoint n)
    (α β α' β' : ι → ℝ)
    (h₁ : ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) + β i • ιₙ x) * b i =
      ∑ i, (α' i • (1 : EuclideanCliffordAlgebra n) + β' i • ιₙ x) * b i)
    (h₂ : ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) - β i • ιₙ x) * b i =
      ∑ i, (α' i • (1 : EuclideanCliffordAlgebra n) - β' i • ιₙ x) * b i) (i : ι) :
    α i • (1 : EuclideanCliffordAlgebra n) + β i • ιₙ x =
      α' i • (1 : EuclideanCliffordAlgebra n) + β' i • ιₙ x := by
  have hm : ∀ (α β : ι → ℝ), ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) - β i • ιₙ x) * b i =
      ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) + (-1 * β i) • ιₙ x) * b i := fun α β =>
    Finset.sum_congr rfl fun i _ => by rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  have hp : ∀ (α β : ι → ℝ), ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) + β i • ιₙ x) * b i =
      ∑ i, (α i • (1 : EuclideanCliffordAlgebra n) + (1 * β i) • ιₙ x) * b i := fun α β =>
    Finset.sum_congr rfl fun i _ => by rw [one_mul]
  rw [hp, hp α', sum_add_smul_mul, sum_add_smul_mul] at h₁
  rw [hm, hm α', sum_add_smul_mul, sum_add_smul_mul] at h₂
  have hα : ∑ i, α i • b i = ∑ i, α' i • b i := by
    have h' : (2 : ℝ) • ∑ i, α i • b i = (2 : ℝ) • ∑ i, α' i • b i := by
      have h := congrArg₂ (· + ·) h₁ h₂
      simp only [one_smul, neg_one_smul] at h
      rw [two_smul, two_smul]
      calc _ = (∑ i, α i • b i + ιₙ x * ∑ i, β i • b i) +
            (∑ i, α i • b i + -(ιₙ x * ∑ i, β i • b i)) := by abel
        _ = (∑ i, α' i • b i + ιₙ x * ∑ i, β' i • b i) +
            (∑ i, α' i • b i + -(ιₙ x * ∑ i, β' i • b i)) := h
        _ = _ := by abel
    exact smul_right_injective _ two_ne_zero h'
  have hα' : α = α' := by
    have := congrArg (fun v => ⇑(b.repr v)) hα
    simpa only [b.repr_sum_self] using this
  subst hα'
  by_cases hx : x = 0
  · simp [hx]
  have hX : ιₙ x * ∑ i, β i • b i = ιₙ x * ∑ i, β' i • b i := by
    rw [one_smul, one_smul] at h₁
    exact add_left_cancel h₁
  have hs : -euclideanNormSq x ≠ 0 := neg_ne_zero.2 (euclideanNormSq_pos hx).ne'
  have hβ : ∑ i, β i • b i = ∑ i, β' i • b i := by
    have h := congrArg (ιₙ x * ·) hX
    simp only [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul] at h
    exact smul_right_injective _ hs h
  have hβ' : β = β' := by
    have := congrArg (fun v => ⇑(b.repr v)) hβ
    simpa only [b.repr_sum_self] using this
  rw [hβ']

/-- **The Splitting Lemma** [ADW21, Lemma 4.3, p. 15], for any real basis `(b_ℓ)` of `ℝₙ`: the
map `(f_ℓ)_ℓ ↦ ∑_ℓ f_ℓ b_ℓ` from `S_R(Ω_D)^{2ⁿ}` to `S(Ω_D)` is bijective. -/
theorem bijective_splittingMap {D : Set ℂ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n)) :
    Function.Bijective fun g : ι → slicePreservingFunctions (n := n) D =>
      (⟨splittingMap b g, splittingMap_mem b g⟩ : sliceRegularFunctions (n := n) D) := by
  constructor
  · intro g g' hgg'
    have h := congrArg Subtype.val hgg'
    simp only at h
    choose G hGd hGi hG using fun i => (g i).2
    choose G' hGd' hGi' hG' using fun i => (g' i).2
    funext i
    apply Subtype.ext
    funext p
    have hpc : ckConjMap (p : ℝ × EuclideanPoint n) ∈ axialSliceDomain D :=
      ckConjMap_mem_axialSliceDomain p.2
    have h₁ := congrFun h p
    have h₂ := congrFun h ⟨_, hpc⟩
    simp only [splittingMap, hG, hG', sliceExtension_apply] at h₁
    simp only [splittingMap, hG, hG', sliceExtension_ckConjMap] at h₂
    rw [hG, hG', sliceExtension_apply, sliceExtension_apply]
    exact eq_of_sum_mul_basis b _ _ _ _ _ h₁ h₂ i
  · rintro ⟨g, F, hF, hg⟩
    refine ⟨fun i => ⟨fun p => sliceExtension (fun z => ∑ A, ((b.repr
        (euclideanCliffordBasis n A) i : ℝ) : ℂ) * F A z) p,
      _, (stem_sum _ _ fun A _ => hF A).1, (stem_sum _ _ fun A _ => hF A).2, fun _ => rfl⟩, ?_⟩
    apply Subtype.ext
    funext p
    simp only [splittingMap]
    rw [hg, sliceFunction]
    exact (sum_sliceExtension_mul_eq _ _ F _ b (fun A i => b.repr (euclideanCliffordBasis n A) i)
      (fun A _ => (b.sum_repr _).symm) p).symm

/-- The splitting-basis form of the splitting map. -/
theorem splittingBasis_sum {D : Set ℂ} (J : unitSphere n) {h : ℕ}
    (Jl : Fin (h + 1) → EuclideanCliffordAlgebra n)
    (b : Module.Basis (Fin (h + 1) × Fin 2) ℝ (EuclideanCliffordAlgebra n))
    (hb₀ : ∀ ℓ, b (ℓ, 0) = Jl ℓ) (hb₁ : ∀ ℓ, b (ℓ, 1) = sliceUnit J * Jl ℓ)
    (g : Fin (h + 1) → Fin 2 → slicePreservingFunctions (n := n) D) :
    (fun p => ∑ ℓ, ((g ℓ 0).1 p * Jl ℓ + (g ℓ 1).1 p * (sliceUnit J * Jl ℓ))) =
      splittingMap b fun x => g x.1 x.2 := by
  funext p
  simp only [splittingMap, Fintype.sum_prod_type, Fin.sum_univ_two, hb₀, hb₁]

/-- **The Splitting Lemma for a splitting basis** [ADW21, Lemma 4.3, p. 15]: for `J ∈ S` and
`J₀, …, J_h` with `{J_ℓ, J J_ℓ}_ℓ` a real basis of `ℝₙ` (so `h + 1 = 2ⁿ⁻¹`), the map
`(f_{1,ℓ}, f_{2,ℓ})_ℓ ↦ ∑_ℓ (f_{1,ℓ} J_ℓ + f_{2,ℓ} J J_ℓ)` from `S_R(Ω_D)^{2ⁿ}` to `S(Ω_D)` is
bijective. The source's `J₀ = 1` is not needed. -/
theorem bijective_splittingMap_splittingBasis {D : Set ℂ} (J : unitSphere n) {h : ℕ}
    (Jl : Fin (h + 1) → EuclideanCliffordAlgebra n)
    (b : Module.Basis (Fin (h + 1) × Fin 2) ℝ (EuclideanCliffordAlgebra n))
    (hb₀ : ∀ ℓ, b (ℓ, 0) = Jl ℓ) (hb₁ : ∀ ℓ, b (ℓ, 1) = sliceUnit J * Jl ℓ) :
    Function.Bijective fun g : Fin (h + 1) → Fin 2 → slicePreservingFunctions (n := n) D =>
      (⟨fun p => ∑ ℓ, ((g ℓ 0).1 p * Jl ℓ + (g ℓ 1).1 p * (sliceUnit J * Jl ℓ)),
        splittingBasis_sum J Jl b hb₀ hb₁ g ▸ splittingMap_mem b fun x => g x.1 x.2⟩ :
        sliceRegularFunctions (n := n) D) := by
  have hmap : (fun g : Fin (h + 1) → Fin 2 → slicePreservingFunctions (n := n) D =>
      (⟨fun p => ∑ ℓ, ((g ℓ 0).1 p * Jl ℓ + (g ℓ 1).1 p * (sliceUnit J * Jl ℓ)),
        splittingBasis_sum J Jl b hb₀ hb₁ g ▸ splittingMap_mem b fun x => g x.1 x.2⟩ :
        sliceRegularFunctions (n := n) D)) =
      (fun g => (⟨splittingMap b g, splittingMap_mem b g⟩ : sliceRegularFunctions (n := n) D)) ∘
        (Equiv.curry (Fin (h + 1)) (Fin 2) (slicePreservingFunctions (n := n) D)).symm := by
    funext g
    apply Subtype.ext
    exact splittingBasis_sum J Jl b hb₀ hb₁ g
  rw [hmap]
  exact (bijective_splittingMap b).comp (Equiv.bijective _)

end CliffordAnalysis
