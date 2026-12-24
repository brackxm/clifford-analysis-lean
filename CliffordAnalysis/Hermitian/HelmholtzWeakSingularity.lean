/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzOutgoingPompeiu
public import CliffordAnalysis.Hardy.DiracEigenOrigin

/-!
# The weak singularity of the Helmholtz kernel

[ABBDeSS12b, (7)–(8)]: near the origin the Helmholtz kernel differs from the Hermitean Cauchy kernel
`𝓔` by a weakly singular term, `𝓔_K − 𝓔 = O(|X|^{2−2n})` in `ℝ^{2n}`, `n ≥ 2` (the library's
`n + 1 ≥ 2`), one order below `|𝓔| ~ |X|^{1−2n}`; this is the part of the asymptotics (7)–(8) that
the theory of the weakly singular part `W = ∫_Γ (𝓔_K − 𝓔) N ·` uses.

* For every profile with the singular specification, `E_k − E = O(|X|^{2−2n})`
  (`exists_norm_helmFundOf_sub_le`), `E` the fundamental solution of `∂_X`, from
  `Hardy/DiracEigenOrigin.lean`.
* For the outgoing kernel, `E_im = O(|X|^{2−2n})` (`exists_norm_helmFundOf_im_le`), and both
  parts of `𝓔_K − 𝓔 ∈ ℂ_{2n}` are `O(|X|^{2−2n})` (`exists_norm_helmKernelOut_sub_hermKernel_le`;
  `𝓔_K − 𝓔 = cplx(−(E_re − E) + E|_im, −(E|_re − E|) − E_im)`, `helmKernelOut_sub_hermKernel`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ

/-- **`E_k − E = O(|X|^{2−2n})`** near the origin, for every profile with the singular
specification, in `ℝ^{2n}`, `n ≥ 2` (the library's `n ≥ 1`). -/
theorem exists_norm_helmFundOf_sub_le (hn : 1 ≤ n) {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}
    (hp : IsHelmProfile n k p) :
    ∃ C, ∀ x : 𝔼, x ≠ 0 → euclideanNorm x ≤ 1 →
      ‖𝔈 (helmFundOf n k p x - fundamentalSolution _ x)‖ ≤ C * (euclideanNorm x ^ (2 * n))⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_eigenKernel_add_cauchyKernel_le (n := n + 1 + n) (μ := k)
    (by omega) hp.1 hp.2.1
  refine ⟨|σₕ⁻¹| * C, fun x hx hx1 => ?_⟩
  have e : helmFundOf n k p x - fundamentalSolution _ x =
      σₕ⁻¹ • (eigenKernel k p.1 p.2 x + cauchyKernel _ x) := by
    rw [helmFundOf, fundamentalSolution, smul_add, neg_smul, sub_neg_eq_add]
  have hpow : n + 1 + n - 1 = 2 * n := by omega
  have h := hC x hx hx1
  rw [hpow] at h
  rw [e, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **`E_im = O(|X|^{2−2n})`**: the kernel of the regular imaginary part of the outgoing profile. -/
theorem exists_norm_helmFundOf_im_le (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, ∀ x : 𝔼, x ≠ 0 → euclideanNorm x ≤ 1 →
      ‖𝔈 (helmFundOf n k (helmProfileIm n k) x)‖ ≤ C * (euclideanNorm x ^ (2 * n))⁻¹ := by
  obtain ⟨C₁, h₁⟩ := exists_norm_helmFundOf_sub_le hn (isHelmProfile_helmProfileReIm (n := n) hk)
  obtain ⟨C₂, h₂⟩ := exists_norm_helmFundOf_sub_le hn (isHelmProfile_helmProfileRe (n := n) hk)
  refine ⟨C₁ + C₂, fun x hx hx1 => ?_⟩
  have e : helmFundOf n k (helmProfileIm n k) x =
      (helmFundOf n k (helmProfileReIm n k) x - fundamentalSolution _ x) -
        (helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x) := by
    rw [helmFundOf_im]; abel
  rw [e, map_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₁ x hx hx1) (h₂ x hx hx1))

/-- **`𝓔_K − 𝓔` by its parts**: with `E` the fundamental solution of `∂_X` and `J = s_J · s̄_J`,
`𝓔_K − 𝓔 = cplx(−(E_re − E) + J E_im, −J(E_re − E) − E_im)`. -/
theorem helmKernelOut_sub_hermKernel (k : ℝ) (x : 𝔼) :
    helmKernelOut n k x - hermKernel x =
      cplx (-(helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x) +
          spinAd (sJSpin n) (helmFundOf n k (helmProfileIm n k) x))
        (-spinAd (sJSpin n) (helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x) -
          helmFundOf n k (helmProfileIm n k) x) := by
  simp only [helmKernelOut, helmKernelOf, hermKernel, rotFundamentalSolution, cplx, map_sub,
    TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    smul_add, smul_sub, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- **[ABBDeSS12b, (7)–(8)], the part the theory uses**: both parts of `𝓔_K − 𝓔` for the outgoing
kernel are `O(|X|^{2−2n})` near the origin, in `ℝ^{2n}`, `n ≥ 2` (the library's `n ≥ 1`). -/
theorem exists_norm_helmKernelOut_sub_hermKernel_le (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, ∀ x : 𝔼, x ≠ 0 → euclideanNorm x ≤ 1 →
      ‖𝔈 (complexifyRe (helmKernelOut n k x - hermKernel x))‖ ≤
          C * (euclideanNorm x ^ (2 * n))⁻¹ ∧
        ‖𝔈 (complexifyIm (helmKernelOut n k x - hermKernel x))‖ ≤
          C * (euclideanNorm x ^ (2 * n))⁻¹ := by
  obtain ⟨C₁, h₁⟩ := exists_norm_helmFundOf_sub_le hn (isHelmProfile_helmProfileRe (n := n) hk)
  obtain ⟨C₂, h₂⟩ := exists_norm_helmFundOf_im_le (n := n) hn hk
  set S := ‖(spinAdCoord (sJSpin n)).toContinuousLinearMap‖
  have hJ : ∀ a : ℛ, ‖𝔈 (spinAd (sJSpin n) a)‖ ≤ S * ‖𝔈 a‖ := fun a => by
    rw [← spinAdCoord_apply]; exact (spinAdCoord (sJSpin n)).toContinuousLinearMap.le_opNorm _
  have hS : 0 ≤ S := norm_nonneg _
  refine ⟨(1 + S) * (|C₁| + |C₂|), fun x hx hx1 => ?_⟩
  have a₁ := h₁ x hx hx1
  have a₂ := h₂ x hx hx1
  have hX : 0 ≤ (euclideanNorm x ^ (2 * n))⁻¹ := by positivity
  have b₁ : ‖𝔈 (spinAd (sJSpin n) (helmFundOf n k (helmProfileRe n k) x -
      fundamentalSolution _ x))‖ ≤ S * (C₁ * (euclideanNorm x ^ (2 * n))⁻¹) :=
    (hJ _).trans (mul_le_mul_of_nonneg_left a₁ hS)
  have b₂ : ‖𝔈 (spinAd (sJSpin n) (helmFundOf n k (helmProfileIm n k) x))‖ ≤
      S * (C₂ * (euclideanNorm x ^ (2 * n))⁻¹) :=
    (hJ _).trans (mul_le_mul_of_nonneg_left a₂ hS)
  have c₁ : C₁ * (euclideanNorm x ^ (2 * n))⁻¹ ≤ |C₁| * (euclideanNorm x ^ (2 * n))⁻¹ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hX
  have c₂ : C₂ * (euclideanNorm x ^ (2 * n))⁻¹ ≤ |C₂| * (euclideanNorm x ^ (2 * n))⁻¹ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hX
  have n₁ := (norm_nonneg _).trans a₁
  have n₂ := (norm_nonneg _).trans a₂
  rw [helmKernelOut_sub_hermKernel, complexifyRe_cplx, complexifyIm_cplx]
  constructor
  · rw [map_add, map_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_left c₂ hS, mul_le_mul_of_nonneg_left c₁ hS,
      mul_nonneg hS (mul_nonneg (abs_nonneg C₁) hX), mul_nonneg (abs_nonneg C₂) hX,
      mul_nonneg (abs_nonneg C₁) hX, mul_nonneg hS (mul_nonneg (abs_nonneg C₂) hX)]
  · rw [map_sub, map_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_left c₂ hS, mul_le_mul_of_nonneg_left c₁ hS,
      mul_nonneg hS (mul_nonneg (abs_nonneg C₁) hX), mul_nonneg (abs_nonneg C₂) hX,
      mul_nonneg (abs_nonneg C₁) hX, mul_nonneg hS (mul_nonneg (abs_nonneg C₂) hX)]

end CliffordAnalysis
