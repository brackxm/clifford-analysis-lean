/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCauchy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A multi-valued monogenic function

[BPst, §5]: on `ℝ^{n+1}`, with the complex planes `w_i = x₀ + xᵢ₊₁ i` embedded in `Cl_{0,n}` as
`span{1, eᵢ}` (`ckPlaneEmbed`), the function
`f(x) = ∑ᵢ (ln|wᵢ| + eᵢ arg wᵢ) = e₀ ln √(∏ᵢ (x₀² + xᵢ₊₁²)) + ∑ᵢ eᵢ arg zᵢ`
(`ckLogFunction`) is monogenic off the cuts `{xᵢ₊₁ = 0, x₀ ≤ 0}` (`ckPointDirac_ckLogFunction`):
each term is the complex logarithm of `wᵢ`, annihilated by `∂₀ + eᵢ∂ᵢ₊₁` because `eᵢ` acts on
`span{1, eᵢ}` as `i` does (`ι_mul_ckPlaneEmbed`). Continued across the cuts it is multi-valued,
the reason [BPst, §5] gives for the definition of a domain of biregularity.

The paper's own statements: `Literature/BrackxPincket1986BiregularSpecialTopics.lean`.
-/

@[expose] public section

noncomputable section

open Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The plane `ℂ ≅ span{1, eᵢ}`, `a + bi ↦ a + b eᵢ`. -/
def ckPlaneEmbed (i : Fin n) : ℂ →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (Algebra.linearMap ℝ _).comp reLm + (imLm).smulRight (ιₙ (standardBasisVector i))

theorem ckPlaneEmbed_apply (i : Fin n) (c : ℂ) :
    ckPlaneEmbed i c = algebraMap ℝ _ c.re + c.im • ιₙ (standardBasisVector i) :=
  rfl

/-- `eᵢ` acts on `span{1, eᵢ}` as `i` does. -/
theorem ι_mul_ckPlaneEmbed (i : Fin n) (c : ℂ) :
    ιₙ (standardBasisVector i) * ckPlaneEmbed i c = ckPlaneEmbed i (I * c) := by
  have hsq : ιₙ (standardBasisVector i) * ιₙ (standardBasisVector i) = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp [euclideanQuadraticForm_apply, standardBasisVector, euclideanNormSq,
      Pi.single_apply]
  simp only [ckPlaneEmbed_apply, mul_add, mul_smul_comm, hsq, I_mul_re, I_mul_im,
    Algebra.algebraMap_eq_smul_one, mul_one]
  module

/-- The point `wᵢ = x₀ + xᵢ₊₁ i` of the `i`-th plane. -/
def ckPlanePoint (i : Fin n) : EuclideanPoint (n + 1) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    (I • ofRealCLM).comp (ContinuousLinearMap.proj i.succ)

theorem ckPlanePoint_apply (i : Fin n) (x : EuclideanPoint (n + 1)) :
    ckPlanePoint i x = (x 0 : ℂ) + I * (x i.succ : ℂ) := by
  simp [ckPlanePoint]

/-- **The multi-valued example** of [BPst, §5]:
`f(x) = ∑ᵢ (ln|wᵢ| + eᵢ arg wᵢ)`, `wᵢ = x₀ + xᵢ₊₁ i`. -/
def ckLogFunction (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ∑ i, ckPlaneEmbed i (log (ckPlanePoint i x))

/-- The plane embedding in coordinates. -/
def ckPlaneEmbedCoord (i : Fin n) : ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ ckPlaneEmbed i)

theorem hasFDerivAt_ckLogFunction {x : EuclideanPoint (n + 1)}
    (hx : ∀ i, ckPlanePoint i x ∈ slitPlane) :
    HasFDerivAt (fun y => 𝔈 n (ckLogFunction y))
      (∑ i, (ckPlaneEmbedCoord i).comp
        (((ckPlanePoint i x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp (ckPlanePoint i))) x := by
  have h : ∀ i, HasFDerivAt (fun y => ckPlaneEmbedCoord i (log (ckPlanePoint i y)))
      ((ckPlaneEmbedCoord i).comp
        (((ckPlanePoint i x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp (ckPlanePoint i))) x := fun i =>
    (ckPlaneEmbedCoord i).hasFDerivAt.comp x
      ((hasStrictFDerivAt_log_real (hx i)).hasFDerivAt.comp x (ckPlanePoint i).hasFDerivAt)
  have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ => h i
  refine hs.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [ckLogFunction, ckPlaneEmbedCoord, map_sum]

theorem ckPlanePoint_standardBasisVector_zero (i : Fin n) :
    ckPlanePoint i (standardBasisVector 0) = 1 := by
  simp [ckPlanePoint_apply, standardBasisVector, Fin.succ_ne_zero]

theorem ckPlanePoint_standardBasisVector_succ (i k : Fin n) :
    ckPlanePoint i (standardBasisVector k.succ) = if k = i then I else 0 := by
  by_cases h : k = i
  · subst h; simp [ckPlanePoint_apply, standardBasisVector, Fin.succ_ne_zero]
  · simp [ckPlanePoint_apply, standardBasisVector, Fin.succ_ne_zero, h,
      (Fin.succ_injective _).ne (Ne.symm h)]

theorem ckPartial_ckLogFunction {x : EuclideanPoint (n + 1)}
    (hx : ∀ i, ckPlanePoint i x ∈ slitPlane) (j : Fin (n + 1)) :
    ckPartial j ckLogFunction x =
      ∑ i, ckPlaneEmbed i ((ckPlanePoint i x)⁻¹ * ckPlanePoint i (standardBasisVector j)) := by
  apply (𝔈 n).injective
  rw [coords_ckPartial, (hasFDerivAt_ckLogFunction hx).fderiv, map_sum]
  simp [ckPlaneEmbedCoord]

/-- **[BPst, §5]**: `f = ∑ᵢ (ln|wᵢ| + eᵢ arg wᵢ)` is left monogenic off the cuts
`{xᵢ₊₁ = 0, x₀ ≤ 0}`. -/
theorem ckPointDirac_ckLogFunction {x : EuclideanPoint (n + 1)}
    (hx : ∀ i, ckPlanePoint i x ∈ slitPlane) : ckPointDirac ckLogFunction x = 0 := by
  have hinner : ∀ k : Fin n, ∑ i, ckPlaneEmbed i ((ckPlanePoint i x)⁻¹ *
      ckPlanePoint i (standardBasisVector k.succ)) = ckPlaneEmbed k ((ckPlanePoint k x)⁻¹ * I) := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [ckPlanePoint_standardBasisVector_succ, ite_eq_left rfl]
    · intro i _ hik
      rw [ckPlanePoint_standardBasisVector_succ, ite_eq_right (Ne.symm hik), mul_zero, map_zero]
    · simp
  simp only [ckPointDirac, ckPartial_ckLogFunction hx, ckPlanePoint_standardBasisVector_zero,
    mul_one, hinner, ι_mul_ckPlaneEmbed, ← Finset.sum_add_distrib, ← map_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (ckPlanePoint i x)⁻¹ + I * ((ckPlanePoint i x)⁻¹ * I) = 0 by
    rw [mul_comm _ I, ← mul_assoc, I_mul_I]; ring, map_zero]

/-- `f(x) = e₀ ∑ᵢ ln √(x₀² + xᵢ₊₁²) + ∑ᵢ eᵢ arg wᵢ`, the paper's
`e₀ ln √((x₀² + x₁²)(x₀² + x₂²)) + e₁ arg z₁ + e₂ arg z₂` for `n = 2`. -/
theorem ckLogFunction_eq (x : EuclideanPoint (n + 1)) :
    ckLogFunction x = algebraMap ℝ _ (∑ i : Fin n, Real.log √(x 0 ^ 2 + x i.succ ^ 2)) +
      ∑ i : Fin n, arg (ckPlanePoint i x) • ιₙ (standardBasisVector i) := by
  have hnorm : ∀ i : Fin n, ‖ckPlanePoint i x‖ = √(x 0 ^ 2 + x i.succ ^ 2) := fun i => by
    rw [ckPlanePoint_apply, norm_eq_sqrt_sq_add_sq]
    simp
  simp only [ckLogFunction, ckPlaneEmbed_apply, log_re, log_im, hnorm, Finset.sum_add_distrib,
    map_sum]

end CliffordAnalysis
