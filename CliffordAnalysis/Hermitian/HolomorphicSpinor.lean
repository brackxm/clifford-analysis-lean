/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorValued
public import ClassicalAnalysis.DiracWeyl.HermitianSplitting

/-!
# Holomorphic and anti-holomorphic `h`-monogenic functions

[BBDeSESS07c, §1]: for a scalar `F` holomorphic in each `zⱼ` (`∂_{z̄ⱼ} F = 0`), the function
`F 𝔣₁†𝔣₁ ⋯ 𝔣ₙ†𝔣ₙ = F K` is `h`-monogenic, and for a scalar `G` anti-holomorphic (`∂_{zⱼ} G = 0`)
so is `G I = G 𝔣₁𝔣₁† ⋯ 𝔣ₙ𝔣ₙ†` (`hMonogenic_mulRight_dualIdem`, `hMonogenic_mulRight_hermIdem`). The
right multiplication by a constant commutes with the derivatives (`D_smoothPointwiseCC`), and on a
scalar function the left multiplication by `𝔣ⱼ†`, resp. `𝔣ⱼ`, is the right one, so `𝔣ⱼ† K = 0`
(`wittDagger_mul_dualIdem`) and `𝔣ⱼ I = 0` put `F K` and `G I` in the spinor degrees `n` and `0` of
[BBDeSESS07b, §5] (`hDirac_eq_zero_of_top`, `hDiracDagger_eq_zero_of_vacuum`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔈" => complexEucGens (n + n)

/-- Right multiplication by a constant commutes with the derivatives. -/
private theorem D_smoothMulRightCC (lam : 𝔸) (a : Fin (n + n)) (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).D a (smoothMulRightCC lam g) =
      smoothMulRightCC lam ((smoothDiracWeylC (n + n)).D a g) :=
  D_smoothPointwiseCC _ a g

theorem dz_smoothMulRightCC (lam : 𝔸) (j : Fin n) (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).dz j (smoothMulRightCC lam g) =
      smoothMulRightCC lam ((smoothDiracWeylC (n + n)).dz j g) := by
  simp only [dz, LinearMap.smul_apply, LinearMap.sub_apply, D_smoothMulRightCC, map_smul, map_sub]

theorem dzc_smoothMulRightCC (lam : 𝔸) (j : Fin n) (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).dzc j (smoothMulRightCC lam g) =
      smoothMulRightCC lam ((smoothDiracWeylC (n + n)).dzc j g) := by
  simp only [dzc, LinearMap.smul_apply, LinearMap.add_apply, D_smoothMulRightCC, map_smul, map_add]

/-- On a scalar function, `a · (F λ) = 0` once `a λ = 0`. -/
private theorem smoothCliffordOpCC_mulRight_eq_zero {a lam : 𝔸} (h : a * lam = 0)
    {F : cliffordSmoothFun (n + n)}
    (hF : ∀ ξ, ∃ c : ℂ, (coordEquiv (n + n)).symm (F ξ) = algebraMap ℂ 𝔸 c) :
    smoothCliffordOpCC a (smoothMulRightCC lam F) = 0 :=
  cliffordSmoothFun.ext fun ξ => by
    obtain ⟨c, hc⟩ := hF ξ
    rw [smoothCliffordOpCC_eq_smoothPointwiseCC, smoothPointwiseCC_apply, smoothMulRightCC,
      coordEquiv_symm_smoothPointwiseCC, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hc,
      ← mul_assoc, ← Algebra.commutes, mul_assoc, h, mul_zero, coordOf_zero]
    rfl

/-- **`F 𝔣₁†𝔣₁ ⋯ 𝔣ₙ†𝔣ₙ` is `h`-monogenic for a holomorphic scalar `F`** [BBDeSESS07c, §1]. -/
theorem hMonogenic_mulRight_dualIdem {F : cliffordSmoothFun (n + n)}
    (hF : ∀ ξ, ∃ c : ℂ, (coordEquiv (n + n)).symm (F ξ) = algebraMap ℂ 𝔸 c)
    (hhol : ∀ j, (smoothDiracWeylC (n + n)).dzc j F = 0) :
    (smoothDiracWeylC (n + n)).hDirac (smoothMulRightCC (𝔈).dualIdem F) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger (smoothMulRightCC (𝔈).dualIdem F) = 0 := by
  have hk : ∀ k, (smoothDiracWeylC (n + n)).wittDagger k (smoothMulRightCC (𝔈).dualIdem F) = 0 :=
    fun k => by
      rw [← smoothCliffordOpCC_wittDagger]
      exact smoothCliffordOpCC_mulRight_eq_zero ((𝔈).wittDagger_mul_dualIdem k) hF
  exact ⟨hDirac_eq_zero_of_top _ hk, (hDiracDagger_eq_zero_iff_of_top _ hk).2 fun j => by
    rw [dzc_smoothMulRightCC, hhol, map_zero]⟩

/-- **`G I = G 𝔣₁𝔣₁† ⋯ 𝔣ₙ𝔣ₙ†` is `h`-monogenic for an anti-holomorphic scalar `G`**
[BBDeSESS07c, §1]. -/
theorem hMonogenic_mulRight_hermIdem {G : cliffordSmoothFun (n + n)}
    (hG : ∀ ξ, ∃ c : ℂ, (coordEquiv (n + n)).symm (G ξ) = algebraMap ℂ 𝔸 c)
    (hanti : ∀ j, (smoothDiracWeylC (n + n)).dz j G = 0) :
    (smoothDiracWeylC (n + n)).hDirac (smoothMulRightCC (𝔈).hermIdem G) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger (smoothMulRightCC (𝔈).hermIdem G) = 0 := by
  have hk : ∀ k, (smoothDiracWeylC (n + n)).witt k (smoothMulRightCC (𝔈).hermIdem G) = 0 :=
    fun k => by
      rw [← smoothCliffordOpCC_witt]
      exact smoothCliffordOpCC_mulRight_eq_zero ((𝔈).witt_mul_hermIdem k) hG
  exact ⟨(hDirac_eq_zero_iff_of_vacuum _ hk).2 fun j => by
    rw [dz_smoothMulRightCC, hanti, map_zero], hDiracDagger_eq_zero_of_vacuum _ hk⟩

end CliffordAnalysis
