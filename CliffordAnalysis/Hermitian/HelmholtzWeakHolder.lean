/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HolderMatrixPrivalov

/-!
# The weakly singular part `W` as a compact operator on `C^{0,ν}(S)`

[ABBDeSS12b, §4]: the weakly singular part `W[G₁₂] = ∫_Γ −(𝓔_K − 𝓔)(Y − Z) dΣ G₁₂` of the
outgoing Helmholtz Cauchy integral (`helmWeakOut`, `Hermitian/HelmholtzHolderCauchy.lean`) gains
Hölder order on the unit sphere `S` of `ℝ^{2n}`, `n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`, so it is
a compact operator on `C^{0,ν}(S)`, `0 < ν < 1` — the field `Wb_compact` of
`ClassicalAnalysis.RiemannCalculus`, which the paper takes from the theory of weakly singular
integral operators.

* **The Lipschitz bound of the kernel** (`exists_cnorm_helmWeakKernel_sub_le`): both entries of the
  kernel `−(𝓔_K − 𝓔)`, `−(𝓔*_K − 𝓔†)` are `O(|X|^{2−2n})` and, for `|X − X'| ≤ |X|/2`,
  `|X| ≤ 2`, change by at most `C|X − X'||X|^{1−2n}`: one order below the Cauchy kernel, from the
  radial profile (`Hardy/DiracEigenOrigin.lean`, `exists_norm_eigenKernel_add_cauchyKernel_sub_le`).
* **The Hölder gain** (`exists_isHolderBound_helmWeakOut_sphereHolder`): for `G₁₂ ∈ C^{0,ν}(S)` both
  entries of `W[G₁₂]` are `α`-Hölder and bounded on `S` with constant `C‖G₁₂‖`, for every
  `0 < α < 1` (`ClassicalAnalysis.SmoothDomain.exists_holder_integral_of_weaklySingular`).
* **`W` on `C^{0,ν}(S)`** (`sphereHolderW`): a continuous linear operator, linear through the
  integrability of its integrands, with first row `W[G₁₂]` (`row_sphereHolderW`), and **compact**
  (`isCompactOperator_sphereHolderW`): it maps into `C^{0,α}(S)`, `ν < α < 1`, boundedly, and
  balls of `C^{0,α}(S)` are compact in `C^{0,ν}(S)` (`ClassicalAnalysis.HolderSpace.isCompactOperator_of_holderWith`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1 + n + 1)
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊ₛ" => Metric.sphere (0 : 𝔼₂) 1

/-! ## The Lipschitz bound of the kernel -/

section Kernel

/-- `E_k − E` and its Lipschitz bound at scale `|X|`, `0 < |X| ≤ 2`, for a profile with the singular
specification. -/
private theorem exists_helmFundOf_sub_lip (hn : 1 ≤ n) {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}
    (hp : IsHelmProfile n k p) :
    ∃ C, 0 ≤ C ∧ ∀ x x' : 𝔼, x ≠ 0 → euclideanNorm x ≤ 2 →
      euclideanNorm (x - x') ≤ euclideanNorm x / 2 →
      ‖𝔈 (helmFundOf n k p x - fundamentalSolution _ x)‖ ≤ C * (euclideanNorm x ^ (2 * n))⁻¹ ∧
      ‖𝔈 ((helmFundOf n k p x - fundamentalSolution _ x) -
          (helmFundOf n k p x' - fundamentalSolution _ x'))‖ ≤
        C * euclideanNorm (x - x') * (euclideanNorm x ^ (n + 1 + n))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_eigenKernel_add_cauchyKernel_sub_le (n := n + 1 + n) (μ := k)
    (by omega) hp.1 hp.2.1 2
  have e : ∀ y : 𝔼, helmFundOf n k p y - fundamentalSolution _ y =
      σₕ⁻¹ • (eigenKernel k p.1 p.2 y + cauchyKernel _ y) := fun y => by
    rw [helmFundOf, fundamentalSolution, smul_add, neg_smul, sub_neg_eq_add]
  have h1 : n + 1 + n - 1 = 2 * n := by omega
  refine ⟨|σₕ⁻¹| * C, by positivity, fun x x' hx hx2 hxx => ?_⟩
  obtain ⟨b, l⟩ := hC x x' hx hx2 hxx
  rw [h1] at b
  constructor
  · rw [e x, map_smul, norm_smul, Real.norm_eq_abs]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left b (abs_nonneg _)) (by ring)
  · rw [e x, e x', ← smul_sub, map_smul, norm_smul, Real.norm_eq_abs]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left l (abs_nonneg _)) (by ring)

/-- `E_im` and its Lipschitz bound at scale `|X|`, `0 < |X| ≤ 2`. -/
private theorem exists_helmFundOf_im_lip (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ x x' : 𝔼, x ≠ 0 → euclideanNorm x ≤ 2 →
      euclideanNorm (x - x') ≤ euclideanNorm x / 2 →
      ‖𝔈 (helmFundOf n k (helmProfileIm n k) x)‖ ≤ C * (euclideanNorm x ^ (2 * n))⁻¹ ∧
      ‖𝔈 (helmFundOf n k (helmProfileIm n k) x - helmFundOf n k (helmProfileIm n k) x')‖ ≤
        C * euclideanNorm (x - x') * (euclideanNorm x ^ (n + 1 + n))⁻¹ := by
  obtain ⟨C₁, h₁0, h₁⟩ := exists_helmFundOf_sub_lip hn (isHelmProfile_helmProfileReIm (n := n) hk)
  obtain ⟨C₂, h₂0, h₂⟩ := exists_helmFundOf_sub_lip hn (isHelmProfile_helmProfileRe (n := n) hk)
  refine ⟨C₁ + C₂, by positivity, fun x x' hx hx2 hxx => ?_⟩
  obtain ⟨a₁, b₁⟩ := h₁ x x' hx hx2 hxx
  obtain ⟨a₂, b₂⟩ := h₂ x x' hx hx2 hxx
  have e : ∀ y, helmFundOf n k (helmProfileIm n k) y =
      (helmFundOf n k (helmProfileReIm n k) y - fundamentalSolution _ y) -
        (helmFundOf n k (helmProfileRe n k) y - fundamentalSolution _ y) := fun y => by
    rw [helmFundOf_im]; abel
  constructor
  · rw [e, map_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add a₁ a₂)
  · rw [e x, e x', sub_sub_sub_comm, map_sub, add_mul, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add b₁ b₂)

/-- The kernel of `W` from `a = E_re − E` and `b = E_im`. -/
private def wkOf (a b : ℛ) : 𝔸 × 𝔸 :=
  (-cplx (-a + spinAd (sJSpin n) b) (-spinAd (sJSpin n) a - b),
    -cplx (a + spinAd (sJSpin n) b) (b - spinAd (sJSpin n) a))

private theorem helmWeakKernel_eq_wkOf (k : ℝ) (x : 𝔼) :
    helmWeakKernel n k x = wkOf (helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x)
      (helmFundOf n k (helmProfileIm n k) x) := by
  simp only [helmWeakKernel, helmKernelOut_sub_hermKernel, helmKernelStarOut_sub_hermKernelDagger,
    wkOf]

private theorem wkOf_sub (a b a' b' : ℛ) : wkOf a b - wkOf a' b' = wkOf (a - a') (b - b') := by
  refine Prod.ext ?_ ?_ <;>
    simp only [wkOf, Prod.fst_sub, Prod.snd_sub, map_sub, cplx, TensorProduct.tmul_sub,
      TensorProduct.tmul_add, TensorProduct.tmul_neg, smul_sub, smul_neg] <;> abel

private theorem cnorm_wkOf_le (a b : ℛ) :
    cnorm (wkOf a b).1 + cnorm (wkOf a b).2 ≤
      2 * (1 + ‖(spinAdCoord (sJSpin n)).toContinuousLinearMap‖) * (‖𝔈 a‖ + ‖𝔈 b‖) := by
  set S := ‖(spinAdCoord (sJSpin n)).toContinuousLinearMap‖
  have hJ : ∀ a : ℛ, ‖𝔈 (spinAd (sJSpin n) a)‖ ≤ S * ‖𝔈 a‖ := fun a => by
    rw [← spinAdCoord_apply]; exact (spinAdCoord (sJSpin n)).toContinuousLinearMap.le_opNorm _
  have hS : 0 ≤ S := norm_nonneg _
  have c₁ := hJ a
  have c₂ := hJ b
  have n₁ : ‖𝔈 (-a + spinAd (sJSpin n) b)‖ ≤ ‖𝔈 a‖ + S * ‖𝔈 b‖ := by
    rw [map_add, map_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  have n₂ : ‖𝔈 (-spinAd (sJSpin n) a - b)‖ ≤ S * ‖𝔈 a‖ + ‖𝔈 b‖ := by
    rw [map_sub, map_neg]; exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
  have n₃ : ‖𝔈 (a + spinAd (sJSpin n) b)‖ ≤ ‖𝔈 a‖ + S * ‖𝔈 b‖ := by
    rw [map_add]; exact (norm_add_le _ _).trans (by linarith)
  have n₄ : ‖𝔈 (b - spinAd (sJSpin n) a)‖ ≤ ‖𝔈 b‖ + S * ‖𝔈 a‖ := by
    rw [map_sub]; exact (norm_sub_le _ _).trans (by linarith)
  simp only [wkOf, cnorm_neg, cnorm_cplx]
  have e₁ : 0 ≤ ‖𝔈 a‖ := norm_nonneg _
  have e₂ : 0 ≤ ‖𝔈 b‖ := norm_nonneg _
  nlinarith

/-- **The weak singularity and the Lipschitz bound of the kernel of `W`**: for `0 < |X| ≤ 2` both
entries of `−(𝓔_K − 𝓔)`, `−(𝓔*_K − 𝓔†)` are `O(|X|^{2−2n})`, and for `|X − X'| ≤ |X|/2` they change
by at most `C|X − X'||X|^{1−2n}`, `n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`. -/
theorem exists_cnorm_helmWeakKernel_sub_le (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ x x' : 𝔼, x ≠ 0 → euclideanNorm x ≤ 2 →
      euclideanNorm (x - x') ≤ euclideanNorm x / 2 →
      cnorm (helmWeakKernel n k x).1 + cnorm (helmWeakKernel n k x).2 ≤
        C * (euclideanNorm x ^ (2 * n))⁻¹ ∧
      cnorm (helmWeakKernel n k x - helmWeakKernel n k x').1 +
          cnorm (helmWeakKernel n k x - helmWeakKernel n k x').2 ≤
        C * euclideanNorm (x - x') * (euclideanNorm x ^ (n + 1 + n))⁻¹ := by
  obtain ⟨C₁, h₁0, h₁⟩ := exists_helmFundOf_sub_lip hn (isHelmProfile_helmProfileRe (n := n) hk)
  obtain ⟨C₂, h₂0, h₂⟩ := exists_helmFundOf_im_lip (n := n) hn hk
  set S := ‖(spinAdCoord (sJSpin n)).toContinuousLinearMap‖
  have hS : 0 ≤ 2 * (1 + S) := by positivity
  refine ⟨2 * (1 + S) * (C₁ + C₂), by positivity, fun x x' hx hx2 hxx => ?_⟩
  obtain ⟨a₁, b₁⟩ := h₁ x x' hx hx2 hxx
  obtain ⟨a₂, b₂⟩ := h₂ x x' hx hx2 hxx
  rw [helmWeakKernel_eq_wkOf k x, helmWeakKernel_eq_wkOf k x', wkOf_sub]
  constructor
  · refine (cnorm_wkOf_le _ _).trans ?_
    calc _ ≤ 2 * (1 + S) * (C₁ * (euclideanNorm x ^ (2 * n))⁻¹ +
          C₂ * (euclideanNorm x ^ (2 * n))⁻¹) := mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) hS
      _ = _ := by ring
  · refine (cnorm_wkOf_le _ _).trans ?_
    calc _ ≤ 2 * (1 + S) * (C₁ * euclideanNorm (x - x') * (euclideanNorm x ^ (n + 1 + n))⁻¹ +
          C₂ * euclideanNorm (x - x') * (euclideanNorm x ^ (n + 1 + n))⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) hS
      _ = _ := by ring

end Kernel

/-! ## The Hölder gain of `W` -/

section Gain

/-- Weakly singular `ℂ_{2n}`-valued integrals over `∂Γ` with a Lipschitz kernel, part by part. -/
private theorem exists_holder_cInt (D : SmoothDomain (n + 1 + n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : ∃ K, 0 ≤ K ∧ ∀ (Ψ : 𝔼₂ → 𝔼₂ → 𝔸) (A : ℝ), 0 ≤ A →
      (∀ ξ, CInt D.surfaceMeasure (Ψ ξ)) →
      (∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary, ξ ≠ ζ →
        cnorm (Ψ ξ ζ) ≤ A * ‖ξ - ζ‖ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 2))) →
      (∀ ξ ∈ D.boundary, ∀ ξ' ∈ D.boundary, ∀ ζ ∈ D.boundary, ξ ≠ ζ → ξ' ≠ ζ →
        2 * ‖ξ - ξ'‖ ≤ ‖ξ - ζ‖ →
        cnorm (Ψ ξ ζ - Ψ ξ' ζ) ≤ A * ‖ξ - ξ'‖ * ‖ξ - ζ‖ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 1))) →
      ∀ ξ ∈ D.boundary, ∀ ξ' ∈ D.boundary,
        cnorm (cInt D.surfaceMeasure (Ψ ξ)) ≤ 2 * K * A ∧
        cnorm (cInt D.surfaceMeasure (Ψ ξ) - cInt D.surfaceMeasure (Ψ ξ')) ≤
          2 * K * A * ‖ξ - ξ'‖ ^ α := by
  obtain ⟨K, hK0, hK⟩ := D.exists_holder_integral_of_weaklySingular (V := 𝔠) (by omega) hα0 hα1
  refine ⟨K, hK0, fun Ψ A hA hint hb hL ξ hξ ξ' hξ' => ?_⟩
  have hre := hK (fun ξ ζ => 𝔈 (reF (Ψ ξ) ζ)) A hA (fun ξ => (hint ξ).1)
    (fun ξ hξ ζ hζ hne => (le_add_of_nonneg_right (norm_nonneg _)).trans (hb ξ hξ ζ hζ hne))
    (fun ξ hξ ξ' hξ' ζ hζ h1 h2 h3 => by
      simp only [reF, ← map_sub]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hL ξ hξ ξ' hξ' ζ hζ h1 h2 h3))
    ξ hξ ξ' hξ'
  have him := hK (fun ξ ζ => 𝔈 (imF (Ψ ξ) ζ)) A hA (fun ξ => (hint ξ).2)
    (fun ξ hξ ζ hζ hne => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb ξ hξ ζ hζ hne))
    (fun ξ hξ ξ' hξ' ζ hζ h1 h2 h3 => by
      simp only [imF, ← map_sub]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hL ξ hξ ξ' hξ' ζ hζ h1 h2 h3))
    ξ hξ ξ' hξ'
  simp only [cInt, cplx_sub_cplx, cnorm_cplx, ← map_sub, LinearEquiv.apply_symm_apply]
  constructor <;> linarith [hre.1, hre.2, him.1, him.2]

/-- The integrand of `W` on the unit ball. -/
private def wIntegrand (k : ℝ) (g₁ g₂ : 𝔼₂ → 𝔸) (Y : 𝔼) (ζ : 𝔼₂) : 𝔸 × 𝔸 :=
  circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ)) (hermSurface 𝔹 ζ, -hermSurfaceDagger 𝔹 ζ))
    (g₁ ζ, g₂ ζ)

private theorem circMul_sub_left (a b z : 𝔸 × 𝔸) :
    circMul (a - b) z = circMul a z - circMul b z := by
  simp only [circMul, Prod.fst_sub, Prod.snd_sub, sub_mul, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

private theorem norm_sub_le_two {ξ ζ : 𝔼₂} (hξ : ξ ∈ (unitBallDomain (n + 1 + n + 1)).boundary) (hζ : ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary) :
    ‖ξ - ζ‖ ≤ 2 := by
  rw [boundary_unitBallDomain, mem_sphere_zero_iff_norm] at hξ hζ
  linarith [norm_sub_le ξ ζ]

private theorem inv_pow_two_mul_eq (t : ℝ) (ht : 0 ≤ t) :
    (t ^ (2 * n))⁻¹ = t ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 2)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg ht]; congr 1; push_cast; ring

private theorem inv_pow_odd_eq (t : ℝ) (ht : 0 ≤ t) :
    (t ^ (n + 1 + n))⁻¹ = t ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg ht]; congr 1; push_cast; ring

/-- **The Hölder gain of `W` on the unit sphere**, `0 < α < 1`: for `G₁₂ ∈ C^{0,ν}(S)`, `ν > 0`,
both entries of `W[G₁₂]` are `α`-Hölder and bounded on `S` with constant `C‖G₁₂‖`, `n ≥ 2` (the
library's `n ≥ 1`), `k ≠ 0`. -/
theorem exists_isHolderBound_helmWeakOut_sphereHolder (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0)
    {ν α : ℝ≥0} (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SphereHolder n ν,
      IsHolderBound 𝔹 α (C * ‖f‖)
          (fun ξ => (helmWeakOut n 𝔹 k (sphereRow f).1 (sphereRow f).2 (𝔢 ξ)).1) ∧
        IsHolderBound 𝔹 α (C * ‖f‖)
          (fun ξ => (helmWeakOut n 𝔹 k (sphereRow f).1 (sphereRow f).2 (𝔢 ξ)).2) := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_holder_cInt (n := n) 𝔹 (α := α) (by exact_mod_cast hα0)
    (by exact_mod_cast hα1)
  obtain ⟨CK, hCK0, hCK⟩ := exists_cnorm_helmWeakKernel_sub_le hn hk
  obtain ⟨B₁, hB₁⟩ := exists_cnorm_le_of_cCont (cCont_hermSurface_pair 𝔹).1
  obtain ⟨B₂, hB₂⟩ := exists_cnorm_le_of_cCont (cCont_hermSurface_pair 𝔹).2
  obtain ⟨Kf, hKf⟩ := exists_isHolderPair_sphereRow_le (n := n) (ν := ν)
  set Cst := ‖𝕄‖ ^ 2 * (CK * ((|B₁| + |B₂|) * (4 * Kf)))
  have hCst : 0 ≤ Cst := by positivity
  refine ⟨2 * K₀ * Cst, by positivity, fun f => ?_⟩
  obtain ⟨hp, hbd⟩ := hKf f
  set g₁ := (sphereRow f).1
  set g₂ := (sphereRow f).2
  have hg₁ : CCont (unitBallDomain (n + 1 + n + 1)).boundary g₁ := ⟨hp.re₁.continuousOn hν, hp.im₁.continuousOn hν⟩
  have hg₂ : CCont (unitBallDomain (n + 1 + n + 1)).boundary g₂ := ⟨hp.re₂.continuousOn hν, hp.im₂.continuousOn hν⟩
  obtain ⟨hint, -, -⟩ := helmWeakOut_spec hn hk hg₁ hg₂
  have hKf0 : (0 : ℝ) ≤ Kf := Kf.2
  -- the sizes of the densities and the surface element
  have hgs : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary, cnorm (g₁ ζ) + cnorm (g₂ ζ) ≤ 4 * Kf * ‖f‖ := fun ζ hζ => by
    obtain ⟨r₁, i₁, r₂, i₂⟩ := hbd ζ hζ
    simp only [cnorm, g₁, g₂]
    simp only [reF, imF] at r₁ i₁ r₂ i₂
    linarith
  have hss : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      cnorm (hermSurface 𝔹 ζ) + cnorm (-hermSurfaceDagger 𝔹 ζ) ≤ |B₁| + |B₂| := fun ζ hζ =>
    add_le_add ((hB₁ ζ hζ).trans (le_abs_self _)) ((hB₂ ζ hζ).trans (le_abs_self _))
  -- the integrand bound from the kernel bound
  have hrow : ∀ (a : 𝔸 × 𝔸) (ζ : 𝔼₂), ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary → ∀ T : ℝ,
      cnorm a.1 + cnorm a.2 ≤ T →
      cnorm (circMul (circMul a (hermSurface 𝔹 ζ, -hermSurfaceDagger 𝔹 ζ)) (g₁ ζ, g₂ ζ)).1 ≤
          ‖𝕄‖ ^ 2 * (T * ((|B₁| + |B₂|) * (4 * Kf * ‖f‖))) ∧
        cnorm (circMul (circMul a (hermSurface 𝔹 ζ, -hermSurfaceDagger 𝔹 ζ)) (g₁ ζ, g₂ ζ)).2 ≤
          ‖𝕄‖ ^ 2 * (T * ((|B₁| + |B₂|) * (4 * Kf * ‖f‖))) := by
    intro a ζ hζ T hT
    obtain ⟨r₁, r₂⟩ := cnorm_circMul_le a (hermSurface 𝔹 ζ, -hermSurfaceDagger 𝔹 ζ) (g₁ ζ, g₂ ζ)
    have ha := add_nonneg (cnorm_nonneg a.1) (cnorm_nonneg a.2)
    have hs := add_nonneg (cnorm_nonneg (hermSurface 𝔹 ζ)) (cnorm_nonneg (-hermSurfaceDagger 𝔹 ζ))
    have hg := add_nonneg (cnorm_nonneg (g₁ ζ)) (cnorm_nonneg (g₂ ζ))
    have key : (cnorm a.1 + cnorm a.2) *
        (cnorm (hermSurface 𝔹 ζ) + cnorm (-hermSurfaceDagger 𝔹 ζ)) *
          (cnorm (g₁ ζ) + cnorm (g₂ ζ)) ≤ T * ((|B₁| + |B₂|) * (4 * Kf * ‖f‖)) := by
      rw [mul_assoc]
      exact mul_le_mul hT (mul_le_mul (hss ζ hζ) (hgs ζ hζ) hg (by positivity)) (by positivity)
        (ha.trans hT)
    have hM : 0 ≤ ‖𝕄‖ ^ 2 := by positivity
    exact ⟨r₁.trans (mul_le_mul_of_nonneg_left key hM), r₂.trans (mul_le_mul_of_nonneg_left key hM)⟩
  have hnorm : ∀ ξ ζ : 𝔼₂, euclideanNorm (𝔢 ξ - 𝔢 ζ) = ‖ξ - ζ‖ := fun ξ ζ => by
    rw [← map_sub, euclideanNorm_euclideanSpaceEquiv]
  have hne : ∀ ξ ζ : 𝔼₂, ξ ≠ ζ → 𝔢 ξ - 𝔢 ζ ≠ 0 := fun ξ ζ h e =>
    h ((𝔢).injective (sub_eq_zero.1 e))
  -- the kernel bounds at boundary points
  have kb : ∀ ξ ∈ (unitBallDomain (n + 1 + n + 1)).boundary, ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary, ξ ≠ ζ →
      cnorm (helmWeakKernel n k (𝔢 ξ - 𝔢 ζ)).1 + cnorm (helmWeakKernel n k (𝔢 ξ - 𝔢 ζ)).2 ≤
        CK * ‖ξ - ζ‖ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 2)) := fun ξ hξ ζ hζ h => by
    have := (hCK _ (𝔢 ξ - 𝔢 ζ) (hne ξ ζ h) (by rw [hnorm]; exact norm_sub_le_two hξ hζ)
      (by rw [sub_self, ← (𝔢).map_zero, euclideanNorm_euclideanSpaceEquiv, norm_zero]; positivity)).1
    rwa [hnorm, inv_pow_two_mul_eq _ (norm_nonneg _)] at this
  have kl : ∀ ξ ∈ (unitBallDomain (n + 1 + n + 1)).boundary, ∀ ξ' ∈ (unitBallDomain (n + 1 + n + 1)).boundary, ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary, ξ ≠ ζ →
      2 * ‖ξ - ξ'‖ ≤ ‖ξ - ζ‖ →
      cnorm (helmWeakKernel n k (𝔢 ξ - 𝔢 ζ) - helmWeakKernel n k (𝔢 ξ' - 𝔢 ζ)).1 +
          cnorm (helmWeakKernel n k (𝔢 ξ - 𝔢 ζ) - helmWeakKernel n k (𝔢 ξ' - 𝔢 ζ)).2 ≤
        CK * ‖ξ - ξ'‖ * ‖ξ - ζ‖ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 1)) :=
    fun ξ hξ ξ' hξ' ζ hζ h h2 => by
    have e : 𝔢 ξ - 𝔢 ζ - (𝔢 ξ' - 𝔢 ζ) = 𝔢 ξ - 𝔢 ξ' := by abel
    have := (hCK _ (𝔢 ξ' - 𝔢 ζ) (hne ξ ζ h) (by rw [hnorm]; exact norm_sub_le_two hξ hζ)
      (by rw [e, hnorm, hnorm]; linarith)).2
    rwa [e, hnorm, hnorm, inv_pow_odd_eq _ (norm_nonneg _)] at this
  -- both entries
  have main : ∀ π : 𝔸 × 𝔸 → 𝔸, (∀ a b : 𝔸 × 𝔸, π (a - b) = π a - π b) →
      (∀ ξ, CInt (unitBallDomain (n + 1 + n + 1)).surfaceMeasure
        (fun ζ => π (wIntegrand k g₁ g₂ (𝔢 ξ) ζ))) →
      (∀ (a : 𝔸 × 𝔸) (ζ : 𝔼₂), ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary → ∀ T : ℝ, cnorm a.1 + cnorm a.2 ≤ T →
        cnorm (π (circMul (circMul a (hermSurface 𝔹 ζ, -hermSurfaceDagger 𝔹 ζ))
          (g₁ ζ, g₂ ζ))) ≤ ‖𝕄‖ ^ 2 * (T * ((|B₁| + |B₂|) * (4 * Kf * ‖f‖)))) →
      IsHolderBound 𝔹 α (2 * K₀ * Cst * ‖f‖)
        (fun ξ => cInt (unitBallDomain (n + 1 + n + 1)).surfaceMeasure
          (fun ζ => π (wIntegrand k g₁ g₂ (𝔢 ξ) ζ))) := by
    intro π hπ hint' hrow'
    have hA : 0 ≤ Cst * ‖f‖ := by positivity
    have h := hK₀ (fun ξ ζ => π (wIntegrand k g₁ g₂ (𝔢 ξ) ζ)) (Cst * ‖f‖) hA hint'
      (fun ξ hξ ζ hζ h => by
        refine (hrow' _ ζ hζ _ (kb ξ hξ ζ hζ h)).trans (le_of_eq ?_)
        simp only [Cst]; ring)
      (fun ξ hξ ξ' hξ' ζ hζ h _ h2 => by
        simp only [wIntegrand]
        rw [← hπ, ← circMul_sub_left, ← circMul_sub_left]
        refine (hrow' _ ζ hζ _ (kl ξ hξ ξ' hξ' ζ hζ h h2)).trans (le_of_eq ?_)
        simp only [Cst]; ring)
    intro ξ hξ η hη
    obtain ⟨b₁, b₂⟩ := h ξ hξ η hη
    have e : 2 * K₀ * (Cst * ‖f‖) = 2 * K₀ * Cst * ‖f‖ := by ring
    rw [e] at b₁ b₂
    exact ⟨b₂, b₁⟩
  have hπ₁ : ∀ a b : 𝔸 × 𝔸, (a - b).1 = a.1 - b.1 := fun _ _ => rfl
  have hπ₂ : ∀ a b : 𝔸 × 𝔸, (a - b).2 = a.2 - b.2 := fun _ _ => rfl
  exact ⟨main Prod.fst hπ₁ (fun ξ => (hint (𝔢 ξ)).1) fun a ζ hζ T hT => (hrow a ζ hζ T hT).1,
    main Prod.snd hπ₂ (fun ξ => (hint (𝔢 ξ)).2) fun a ζ hζ T hT => (hrow a ζ hζ T hT).2⟩

end Gain

/-! ## `W` as an operator on `C^{0,ν}(S)` -/

section Operator

variable {ν : ℝ≥0} {k : ℝ}

/-- **`W` is complex-linear in continuous densities**, through the integrability of its integrands
(`helmWeakOut_spec`), `n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`. -/
theorem helmWeakOut_add_smul (hn : 1 ≤ n) {D : SmoothDomain (n + 1 + n + 1)} (hk : k ≠ 0)
    {g₁ g₂ h₁ h₂ : 𝔼₂ → 𝔸} (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂)
    (hh₁ : CCont D.boundary h₁) (hh₂ : CCont D.boundary h₂) (z : ℂ) (Y : 𝔼) :
    helmWeakOut n D k (fun ζ => g₁ ζ + z • h₁ ζ) (fun ζ => g₂ ζ + z • h₂ ζ) Y =
      helmWeakOut n D k g₁ g₂ Y + z • helmWeakOut n D k h₁ h₂ Y := by
  obtain ⟨hg, -, -⟩ := helmWeakOut_spec hn hk hg₁ hg₂
  obtain ⟨hh, -, -⟩ := helmWeakOut_spec hn hk hh₁ hh₂
  have e : ∀ ζ, circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ + z • h₁ ζ, g₂ ζ + z • h₂ ζ) =
      circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ) +
      z • circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (h₁ ζ, h₂ ζ) := fun ζ => by
    rw [← circMul_add_smul_right]; rfl
  simp only [helmWeakOut, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    hIntegral_eq_cInt]
  rw [cInt_add (hg Y).1 ((hh Y).1.smul z), cInt_smul z (hh Y).1, cInt_add (hg Y).2 ((hh Y).2.smul z),
    cInt_smul z (hh Y).2]
  rfl

/-- The first row of `G₁₂ ∈ C^{0,ν}(S)` has continuous parts on `∂B`. -/
theorem cCont_sphereRow (hν : 0 < ν) (f : SphereHolder n ν) :
    CCont (unitBallDomain (n + 1 + n + 1)).boundary (sphereRow f).1 ∧
      CCont (unitBallDomain (n + 1 + n + 1)).boundary (sphereRow f).2 := by
  obtain ⟨L, h⟩ := exists_isHolderPair_sphereRow f
  exact ⟨⟨h.re₁.continuousOn hν, h.im₁.continuousOn hν⟩,
    ⟨h.re₂.continuousOn hν, h.im₂.continuousOn hν⟩⟩

/-- `W` on `S` is complex-linear in `G₁₂ ∈ C^{0,ν}(S)`. -/
theorem sphereBV_helmWeakOut_add_smul (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν)
    (f g : SphereHolder n ν) (z : ℂ) (U : 𝕊ₛ) :
    sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) (f + z • g) U =
      sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) f U +
        z • sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) g U := by
  obtain ⟨e₁, e₂⟩ := sphereRow_add_smul f g z
  simp only [sphereBV, e₁, e₂]
  rw [helmWeakOut_add_smul hn hk (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2
    (cCont_sphereRow hν g).1 (cCont_sphereRow hν g).2, circDiag_add_smul]

/-- **`W` on `S` gains Hölder order**: `U ↦ W[G₁₂](U)` is `α`-Hölder and bounded with constant
`C‖G₁₂‖` in the norm of `CircVal`, for every `0 < α < 1`. -/
theorem exists_sphereBV_helmWeakOut_bound (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ f : SphereHolder n ν,
      HolderWith (C * ‖f‖₊) α (sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) f) ∧
        ∀ U, ‖sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) f U‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK, h⟩ := exists_isHolderBound_helmWeakOut_sphereHolder hn hk (ν := ν) hν hα0 hα1
  exact exists_sphereBV_bound (P := fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) hK h

variable (k) in
/-- **The weakly singular part `W` on `C^{0,ν}(S)`** ([ABBDeSS12b, §4], `0 < ν < 1`): the boundary
operator `G₁₂ ↦ ∫_S −(𝓔_K − 𝓔)(U − Z) dΣ G₁₂`, a continuous linear operator, `n ≥ 2` (the library's
`n ≥ 1`), `k ≠ 0`. -/
def sphereHolderW (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) :
    SphereHolder n ν →L[ℂ] SphereHolder n ν :=
  sphereBVOp hν _ _ (exists_sphereBV_helmWeakOut_bound hn hk hν hν hν1).choose_spec
    fun f g z U => sphereBV_helmWeakOut_add_smul hn hk hν f g z U

/-- The first row of `W[G₁₂]` at `U ∈ S` is `helmWeakOut` of the first row of `G₁₂`. -/
theorem row_sphereHolderW (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) (U : 𝕊ₛ) :
    SphereHolder.row (sphereHolderW k hn hk hν hν1 f) U =
      helmWeakOut n 𝔹 k (sphereRow f).1 (sphereRow f).2 (𝔢 U) := by
  change circRow (sphereBV (fun g₁ g₂ ξ => helmWeakOut n 𝔹 k g₁ g₂ (𝔢 ξ)) f U) = _
  exact circRow_circDiag _

/-- **`W` is a compact operator on `C^{0,ν}(S)`** (the field `Wb_compact` of
`ClassicalAnalysis.RiemannCalculus`), `0 < ν < 1`: it maps `C^{0,ν}(S)` boundedly into
`C^{0,α}(S)`, `α = (ν + 1)/2`, whose balls are compact in `C^{0,ν}(S)`. -/
theorem isCompactOperator_sphereHolderW (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) :
    IsCompactOperator (sphereHolderW k hn hk hν hν1) := by
  have hν1' : (ν : ℝ) < 1 := by exact_mod_cast hν1
  have hνα : ν < (ν + 1) / 2 := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have hα1 : (ν + 1) / 2 < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  obtain ⟨C, hC⟩ := exists_sphereBV_helmWeakOut_bound hn hk hν (hν.trans hνα) hα1
  exact HolderSpace.isCompactOperator_of_holderWith hνα (C := C) fun f => ⟨(hC f).2, (hC f).1⟩

end Operator

end CliffordAnalysis
