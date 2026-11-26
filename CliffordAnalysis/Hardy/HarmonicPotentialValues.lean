/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialChain
public import ClassicalAnalysis.HalfSpace.PotentialGegenbauer
public import CliffordAnalysis.Ball.HarmonicOrthonormal

/-!
# The potentials of the chain and their boundary values, in the paper's terms

[BDeBDeS14]. The members `D(k, x₀, X)` of `Hardy/HarmonicPotentialChain.lean` read in the terms of
the paper: `ℝ_{0,m+1}`-valued scalar and vector distributions (`scalarCl`, `vectorCl`), the boundary
values `a_k`, `b_k` as multiples of `T*_λ`, `U*_λ` with the constants `2/σ_{m+1}`, `1/σ_m`
(`sphereAreaHS`), and the potentials `A_k`, `B_k`, `C_k` as `ℂ_{m+1}`-valued functions from their
scalar coordinates (`ClassicalAnalysis/HalfSpace/PotentialClosedForms.lean`):

* `chainDist_a`, `chainDist_b` — `D(k, t, a)` is the scalar distribution `A_k(·, t)`, `D(k, t, b)`
  the vector distribution with coordinates `B_k⁽ʲ⁾(·, t)`;
* `chainKernel_a`, `chainKernel_vec`, `chainKernel_c_eq`, `chainKernel_e0b` — the functions
  `A_k`, `B_k`, `C_k = ½A_k + ½ē₀B_k`, `ē₀B_k`; `chainKernel_neg_one_eq` — `P` and `Q`;
* `chainDistA_neg_one_zero_eq_delta` — **`a_{−1} = δ`**; the boundary values `a_{−2}`, …, `b₁` in
  the families `T*`, `U*`; `two_div_sphereAreaHS` — `2/σ_{m+1} = c_m`;
* the rules of the chain with the indices and coefficients given, grouped as the paper states them
  (`recurrence_chainKernel`, `potential_chainKernel_c`, `hilbert_chainDist`, `szego_chainDist`, …);
* `chainDist_ne_of_one_ne`, `chainKernel_ne_of_one_ne` — distinct scalar parts give distinct
  potentials, which refutes the printed forms with the wrong coefficient;
* `chainKernelA_neg_eq_gegenbauer_gammaRatio`, `chainKernelB_neg_eq_gegenbauer_gammaRatio`,
  `chainKernelA_neg_eq_hypergeometric_gammaRatio`, `chainKernelB_neg_eq_hypergeometric_gammaRatio`
  — the downstream potentials `A_{−k}`, `B_{−k}` in Gegenbauer and `₂F₁` form with the constants of
  [BDeBDeS14, §4.3], `Γ`-ratios at the poles read as limits
  (`ClassicalAnalysis/HalfSpace/PotentialGegenbauer.lean`);
  `not_chainKernelB_neg_eq_hypergeometric_printed` — the printed `₂F₁` form of `B_{−k}` refuted.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace CliffordAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Scalar and vector distributions -/

variable (m) in
/-- **The scalar `ℝ_{0,m+1}`-valued distribution** `T`, read through `ℓ`: `ℓ(T) = ℓ(1)T`. -/
def scalarCl (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (ℓ 1 : ℂ) • T

variable (m) in
/-- **The vector `ℝ_{0,m+1}`-valued distribution** `∑ⱼ eⱼUⱼ` with coordinates `Uⱼ`, read through
`ℓ`: `ℓ(U) = ∑ⱼ ℓ(eⱼ)Uⱼ`. -/
def vectorCl (U : Fin m → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
    (standardBasisVector j.succ)) : ℂ) • U j

/-- `D(k, t, a)` is the scalar distribution `A_k(·, t)` (`a_k` for `t = 0`). -/
theorem chainDist_a (k : ℤ) (t : ℝ) :
    chainDist m k t ChainCoeff.a = scalarCl m (chainDistA k t) := by
  funext ℓ
  ext φ
  simp [chainDist, scalarCl, ChainCoeff.a]

/-- `D(k, t, b)` is the vector distribution with coordinates `B_k⁽ʲ⁾(·, t)` (`b_k` for `t = 0`). -/
theorem chainDist_b (k : ℤ) (t : ℝ) :
    chainDist m k t ChainCoeff.b = vectorCl m (chainDistB k t) := by
  funext ℓ
  ext φ
  simp [chainDist, vectorCl, ChainCoeff.b]

/-! ## The constants -/

/-- `2/σ_{m+1} = Γ((m + 1)/2)/π^{(m+1)/2} = c_m`. -/
theorem two_div_sphereAreaHS : 2 / sphereAreaHS m = poissonConst m := by
  rw [sphereAreaHS, poissonConst]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / 2 by positivity)
  have := Real.rpow_pos_of_pos Real.pi_pos (((m : ℝ) + 1) / 2)
  field_simp

/-! ## The kernels as functions -/

/-- `C(k, a)` is `A_k` times `1`. -/
theorem chainKernel_a (k : ℤ) (q : 𝔼 × ℝ) :
    chainKernel m k ChainCoeff.a q = chainKernelA k q • cliffordC (m + 1) 1 := by
  rw [chainKernel, chainKernelA, ← halfSpaceExt_smul_const]
  congr 1; funext ξ
  simp [chainCoeffC, ChainCoeff.a]

/-- `C(k, ē₀b)` is `∑ⱼ B_k⁽ʲ⁾ ē₀eⱼ`, and `C(k, b) = ∑ⱼ B_k⁽ʲ⁾ eⱼ`, for `a = 1` or `ē₀`. -/
theorem chainKernel_vec {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) (a : Cl)
    (X : ChainCoeff) (hX : ∀ ξ : 𝔼, chainCoeffC X ξ = (Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) •
      cliffordC (m + 1) (a * ι (spatialVec ξ))) :
    chainKernel m k X q =
      ∑ j : Fin m, chainKernelB k j q • cliffordC (m + 1) (a * ι (standardBasisVector j.succ)) := by
  have h : (fun ξ : 𝔼 => chainSymbol k ξ • chainCoeffC X ξ) = fun ξ => ∑ j : Fin m,
      (chainSymbol k ξ * -rieszCoordSymbol j ξ) • cliffordC (m + 1) (a * ι (standardBasisVector j.succ)) := by
    funext ξ
    rw [hX, cliffordC_mul_spatialVec, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, rieszCoordSymbol_apply]
    congr 1
    push_cast
    ring
  rw [chainKernel, h, halfSpaceExt_sum _ (fun j _ => ?_) hq]
  · exact Finset.sum_congr rfl fun j _ => halfSpaceExt_smul_const _ _ _
  · exact (isPowerSymbol_chainSymbol_riesz hk j).halfSpaceSymbol.smul_const _

/-! ## The rules of the chain with the indices and coefficients given -/

/-- **The convolution rule** `D(j, s, X) ∗ D(k, t, Y) = D(K, u, Z)` for `K = j + k + 1`,
`u = s + t`, `Z = XY`. -/
theorem isBasisConvolution_chainDist_eq (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m) (hk : k + 1 < m)
    (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s + t = u)
    {X Y Z : ChainCoeff} (hZ : X * Y = Z) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s X) (chainDist m k t Y)
      (chainDist m K u Z) := by
  subst hK hu hZ
  exact isBasisConvolution_chainDist hm hj hk (by omega) hs ht X Y

/-- **`−∂D(k, t, X) = D(k − 1, t, Z)`** for `Z = hX`. -/
theorem neg_chainDiracDist_chainDist_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {t : ℝ} (ht : 0 ≤ t) {X Z : ChainCoeff} (hZ : ChainCoeff.b * X = Z) :
    (fun ℓ => -chainDiracDist (chainDist m k t X) ℓ) = chainDist m K t Z := by
  subst hK hZ
  exact funext fun ℓ => neg_chainDiracDist_chainDist hm hk ht X ℓ

/-- **`−ē₀∂D(k, t, X) = D(k − 1, t, Z)`** for `Z = ē₀hX`. -/
theorem neg_conjGenZero_chainDiracDist_chainDist_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {t : ℝ} (ht : 0 ≤ t) {X Z : ChainCoeff}
    (hZ : ChainCoeff.e0 * (ChainCoeff.b * X) = Z) :
    cliffordMulLeftDist (conjGenZero m) (fun ℓ => -chainDiracDist (chainDist m k t X) ℓ) =
      chainDist m K t Z := by
  subst hK hZ
  funext ℓ
  simp only [cliffordMulLeftDist]
  rw [neg_chainDiracDist_chainDist hm hk ht X]
  exact cliffordMulLeftDist_chainDist (by omega) ht _ ℓ

/-- **`−∂C(k, X) = C(k − 1, Z)`** for `Z = hX`. -/
theorem neg_spatialDiracHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {X Z : ChainCoeff} (hZ : ChainCoeff.b * X = Z) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    -spatialDiracHS (chainKernel m k X) q = chainKernel m K Z q := by
  subst hK hZ
  rw [spatialDiracHS_chainKernel hm hk X hq, neg_neg]

/-- **`D̄C(k, X) = C(k − 1, Z)`** for `Z = cX`. -/
theorem cauchyRiemannConjHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : ChainCoeff.c * X = Z) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m k X) q = chainKernel m K Z q := by
  subst hK hZ
  exact cauchyRiemannConjHS_chainKernel hm hk X hq

/-- **`∂_{x₀}C(k, X) = C(k − 1, X)`**. -/
theorem fderiv_chainKernel_time_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    (X : ChainCoeff) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m k X) q (0, 1) = chainKernel m K X q := by
  subst hK
  exact fderiv_chainKernel_time hm hk X hq

/-! ## The boundary values in the families `T*`, `U*`, with the paper's constants -/

/-- `T*`-form with a real constant: `A`-coefficient `(−2π)^{−k−1}/N(−k−1)`. -/
theorem chainDistA_zero_eq_tStar_of (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {c : ℝ}
    (hc : (-(2 * π)) ^ (-k - 1) / (π ^ (((-k - 1 : ℤ) + m : ℝ) / 2) /
      Real.Gamma (((-k - 1 : ℤ) + m : ℝ) / 2)) = c) {s : ℂ} (hs : -(m : ℂ) + k + 1 = s) :
    chainDistA (m := m) k 0 = (c : ℂ) • tStar 𝔼 s := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  rw [chainDistA_zero_eq_tStar hk, ← hs, ← hc, show (((-k - 1 : ℤ) : ℂ)) = ((((-k - 1 : ℤ)) : ℝ) : ℂ)
    by push_cast; ring, radialNormalizer_ofReal, finrank_euclideanSpace_fin,
    ← Complex.ofReal_div]

/-- `U*`-form with a real constant: `B`-coefficient `−(−2π)^{−k−1}/N(−k)`. -/
theorem chainDistB_zero_eq_uStar_of (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) {c : ℝ}
    (hc : -((-(2 * π)) ^ (-k - 1) / (π ^ (((-k : ℤ) + m : ℝ) / 2) /
      Real.Gamma (((-k : ℤ) + m : ℝ) / 2))) = c) {s : ℂ} (hs : -(m : ℂ) + k + 1 = s) :
    chainDistB (m := m) k 0 j = (c : ℂ) • uStar 𝔼 (EuclideanSpace.single j 1) s := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  rw [chainDistB_zero_eq_uStar hk, ← hs, ← hc, show (((-k : ℤ) : ℂ)) = ((((-k : ℤ)) : ℝ) : ℂ)
    by push_cast; ring, radialNormalizer_ofReal, finrank_euclideanSpace_fin,
    ← Complex.ofReal_div, Complex.ofReal_neg]

/-- **`a_{−1} = δ = (2/σ_m)T*_{−m}`**, `σ_m = 2π^{m/2}/Γ(m/2)`. -/
theorem chainDistA_neg_one_zero (hm : 0 < m) :
    chainDistA (m := m) (-1) 0 =
      ((2 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) : ℝ) : ℂ) •
        tStar 𝔼 (-(m : ℂ)) :=
  chainDistA_zero_eq_tStar_of (by omega) (by omega) (by simp; field_simp) (by ring)

/-- **`b_{−1} = H = −(2/σ_{m+1})U*_{−m}`**. -/
theorem chainDistB_neg_one_zero (hm : 0 < m) (j : Fin m) :
    chainDistB (m := m) (-1) 0 j =
      ((-(2 / sphereAreaHS m) : ℝ) : ℂ) • uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ)) :=
  chainDistB_zero_eq_uStar_of (by omega) (by omega) j (by
    simp only [sphereAreaHS]; push_cast; field_simp; ring_nf) (by ring)

/-- `π^{x+1}/Γ(x + 1) = (π/x) π^x/Γ(x)`. -/
theorem pi_rpow_div_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    π ^ (x + 1) / Real.Gamma (x + 1) = π / x * (π ^ x / Real.Gamma x) := by
  rw [Real.rpow_add_one Real.pi_pos.ne', Real.Gamma_add_one hx.ne']
  have := Real.Gamma_pos_of_pos hx
  field_simp

/-- **`a_{−2} = −(4π/σ_{m+1})T*_{−m−1}`**. -/
theorem chainDistA_neg_two_zero (hm : 0 < m) :
    chainDistA (m := m) (-2) 0 =
      ((-(4 * π / sphereAreaHS m) : ℝ) : ℂ) • tStar 𝔼 (-(m : ℂ) - 1) :=
  chainDistA_zero_eq_tStar_of (by omega) (by omega) (by
    simp only [sphereAreaHS]; push_cast; field_simp; ring_nf) (by ring)

/-- **`b_{−2} = (2m/σ_m)U*_{−m−1}`**. -/
theorem chainDistB_neg_two_zero (hm : 0 < m) (j : Fin m) :
    chainDistB (m := m) (-2) 0 j =
      ((2 * m / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - 1) := by
  refine chainDistB_zero_eq_uStar_of (by omega) (by omega) j ?_ (by ring)
  have h := pi_rpow_div_Gamma_add_one (x := (m : ℝ) / 2) (by positivity)
  rw [show (((-(-2) : ℤ) : ℝ) + m) / 2 = (m : ℝ) / 2 + 1 by push_cast; ring, h]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by positivity)
  have := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp

/-- **`a₀ = −(2/(m − 1))(1/σ_{m+1})T*_{−m+1}`**, `m ≥ 2`. -/
theorem chainDistA_zero_zero (hm : 2 ≤ m) :
    chainDistA (m := m) 0 0 =
      ((-(2 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) : ℝ) : ℂ) • tStar 𝔼 (-(m : ℂ) + 1) := by
  refine chainDistA_zero_eq_tStar_of (by omega) (by omega) ?_ (by ring)
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have h := pi_rpow_div_Gamma_add_one hx
  rw [show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring] at h
  rw [show (((-0 - 1 : ℤ) : ℝ) + m) / 2 = ((m : ℝ) - 1) / 2 by push_cast; ring]
  simp only [sphereAreaHS]
  have := Real.Gamma_pos_of_pos hx
  have := Real.rpow_pos_of_pos Real.pi_pos (((m : ℝ) - 1) / 2)
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [show 2 * π ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) =
    2 * (π ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) by ring, h]
  field_simp
  rw [show (-0 - 1 : ℤ) = -1 by norm_num, zpow_neg_one]
  field_simp

/-- **`b₀ = (1/π)(1/σ_m)U*_{−m+1}`**, `m ≥ 2`. -/
theorem chainDistB_zero_zero (hm : 2 ≤ m) (j : Fin m) :
    chainDistB (m := m) 0 0 j =
      ((1 / π * (1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 1) := by
  refine chainDistB_zero_eq_uStar_of (by omega) (by omega) j ?_ (by ring)
  rw [show (((-0 : ℤ) : ℝ) + m) / 2 = (m : ℝ) / 2 by push_cast; ring]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by positivity)
  have := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have := Real.pi_pos
  simp only [zpow_neg_one, Int.reduceNeg, zero_sub]
  field_simp

namespace ChainCoeff

@[simp] theorem b_mul_c : b * c = ⟨0, 1 / 2, -(1 / 2), 0⟩ := by
  ext <;> simp [mul_def, b, c]
@[simp] theorem c_mul_b : c * b = ⟨0, 1 / 2, 1 / 2, 0⟩ := by
  ext <;> simp [mul_def, b, c]
@[simp] theorem b_mul_e0b : b * e0b = ⟨0, 0, -1, 0⟩ := by
  ext <;> simp [mul_def, b, e0b]
@[simp] theorem e0b_mul_b : e0b * b = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [mul_def, b, e0b]
@[simp] theorem e0_mul_b : e0 * b = e0b := by ext <;> simp [mul_def, b, e0b, e0]
@[simp] theorem e0_mul_e0b : e0 * e0b = ⟨0, -1, 0, 0⟩ := by ext <;> simp [mul_def, e0b, e0]

end ChainCoeff

/-! ## Distinct coefficients give distinct distributions -/

/-- The scalar part of a symbol is its coefficient of `1`. -/
theorem chainCoeffEval_scalarCoord (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval (cliffordScalarCoord (m + 1)) X ξ = X.one := by
  have h1 : cliffordScalarCoord (m + 1) (conjGenZero m) = 0 := by
    rw [conjGenZero, cliffordConj_ι, map_neg, cliffordScalarCoord_ι, neg_zero]
  have h2 : cliffordScalarCoord (m + 1) (conjGenZero m * ι (spatialVec ξ)) = 0 := by
    rw [conjGenZero, cliffordConj_ι, neg_mul, map_neg, cliffordScalarCoord_ι_mul_ι]
    simp [standardBasisVector, Pi.single_apply, spatialVec_zero]
  rw [chainCoeffEval, h1, h2, cliffordScalarCoord_ι, cliffordScalarCoord_one]
  simp

/-- **Coefficients with distinct scalar parts give distinct distributions.** -/
theorem chainDist_ne_of_one_ne (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t)
    {X Y : ChainCoeff} (h : X.one ≠ Y.one) : chainDist m k t X ≠ chainDist m k t Y := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  intro heq
  have hX := isFunctionDist_fourier_chainDist hk ht X (cliffordScalarCoord (m + 1))
  have hY := isFunctionDist_fourier_chainDist hk ht Y (cliffordScalarCoord (m + 1))
  rw [heq] at hX
  have hae := hX.ae_eq hY
  obtain ⟨ξ, hξ, hξ0⟩ := (hae.and (Measure.ae_ne volume 0)).exists
  simp only [chainCoeffEval_scalarCoord] at hξ
  have he : expC t ξ * chainSymbol k ξ ≠ 0 := by
    refine mul_ne_zero (by simp [expC]) ?_
    simp only [chainSymbol, ne_eq, Complex.ofReal_eq_zero]
    refine zpow_ne_zero _ (neg_ne_zero.2 ?_)
    have := norm_pos_iff.2 hξ0; have := Real.pi_pos; positivity
  exact h (mul_left_cancel₀ he hξ)

/-- **A printed convolution with the wrong coefficients fails**: if `D(j, s, X) ∗ D(k, t, Y)`
were `D(j + k + 1, s + t, Z)` with `Z` of scalar part other than that of `XY`. -/
theorem not_isBasisConvolution_chainDist (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m)
    (hk : k + 1 < m) (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s + t = u) {X Y Z : ChainCoeff} (hZ : (X * Y).one ≠ Z.one) :
    ¬ IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s X) (chainDist m k t Y)
      (chainDist m K u Z) := fun h =>
  chainDist_ne_of_one_ne hm hK' (hu ▸ add_nonneg hs ht) hZ
    (IsBasisConvolution.unique (isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu rfl) h)

/-! ## The monogenic potential as the sum of its conjugate harmonic components -/

theorem ChainCoeff.b_mul_b_mul (X : ChainCoeff) : ChainCoeff.b * (ChainCoeff.b * X) = X := by
  ext <;> simp [ChainCoeff.mul_def, ChainCoeff.b]

/-- **`C_k = ½A_k + ½ē₀B_k`** as functions. -/
theorem chainKernel_c_eq {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k ChainCoeff.c q =
      (2⁻¹ : ℂ) • chainKernel m k ChainCoeff.a q + (2⁻¹ : ℂ) • chainKernel m k ChainCoeff.e0b q := by
  rw [ChainCoeff.c_eq, chainKernel_add hk _ _ hq, chainKernel_smul, chainKernel_smul]

/-- **`c_k = ½a_k + ½ē₀b_k`**, and the same for the distributions `C_k(·, x₀)`. -/
theorem chainDist_c (k : ℤ) (t : ℝ) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k t ChainCoeff.c ℓ =
      (2⁻¹ : ℂ) • chainDist m k t ChainCoeff.a ℓ + (2⁻¹ : ℂ) • chainDist m k t ChainCoeff.e0b ℓ := by
  ext φ
  simp [chainDist, ChainCoeff.c, ChainCoeff.a, ChainCoeff.e0b, Finset.mul_sum]
  ring_nf

/-- **The generalized Cauchy–Riemann system** of the conjugate harmonic pair `C(k, X)`,
`C(k, hX)`: `∂_{x₀}C(k, X) + ∂C(k, hX) = 0`, `∂_{x₀}C(k, hX) + ∂C(k, X) = 0`. -/
theorem cauchyRiemann_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m k X) q (0, 1) + spatialDiracHS (chainKernel m k (ChainCoeff.b * X)) q
        = 0 ∧
      fderiv ℝ (chainKernel m k (ChainCoeff.b * X)) q (0, 1) +
        spatialDiracHS (chainKernel m k X) q = 0 := by
  rw [fderiv_chainKernel_time hm hk _ hq, fderiv_chainKernel_time hm hk _ hq,
    spatialDiracHS_chainKernel hm hk _ hq, spatialDiracHS_chainKernel hm hk _ hq,
    ChainCoeff.b_mul_b_mul]
  exact ⟨add_neg_cancel _, add_neg_cancel _⟩

/-! ## More boundary values -/

/-- **`a₁ = (1/π)(1/σ_m)(1/(m − 2))T*_{−m+2}`**, `m ≥ 3`. -/
theorem chainDistA_one_zero (hm : 3 ≤ m) :
    chainDistA (m := m) 1 0 =
      ((1 / π * (1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (1 / ((m : ℝ) - 2)) :
        ℝ) : ℂ) • tStar 𝔼 (-(m : ℂ) + 2) := by
  refine chainDistA_zero_eq_tStar_of (by omega) (by omega) ?_ (by push_cast; ring)
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have h := pi_rpow_div_Gamma_add_one hx
  rw [show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring] at h
  rw [show (((-1 - 1 : ℤ) : ℝ) + m) / 2 = ((m : ℝ) - 2) / 2 by push_cast; ring]
  have := Real.Gamma_pos_of_pos hx
  have := Real.rpow_pos_of_pos Real.pi_pos (((m : ℝ) - 2) / 2)
  have := Real.pi_pos
  have h1 : (m : ℝ) - 2 ≠ 0 := by linarith
  rw [show 2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) =
    2 * (π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) by ring, h,
    show (-1 - 1 : ℤ) = -2 by norm_num, zpow_neg, zpow_two]
  field_simp

/-- **`b₁ = −(1/π)(1/σ_{m+1})(1/(m − 1))U*_{−m+2}`**, `m ≥ 3`. -/
theorem chainDistB_one_zero (hm : 3 ≤ m) (j : Fin m) :
    chainDistB (m := m) 1 0 j =
      ((-(1 / π * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1))) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2) := by
  refine chainDistB_zero_eq_uStar_of (by omega) (by omega) j ?_ (by push_cast; ring)
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have h := pi_rpow_div_Gamma_add_one hx
  rw [show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring] at h
  rw [show (((-1 : ℤ) : ℝ) + m) / 2 = ((m : ℝ) - 1) / 2 by push_cast; ring]
  simp only [sphereAreaHS]
  have := Real.Gamma_pos_of_pos hx
  have := Real.rpow_pos_of_pos Real.pi_pos (((m : ℝ) - 1) / 2)
  have := Real.pi_pos
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [show 2 * π ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) =
    2 * (π ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) by ring, h,
    show (-1 - 1 : ℤ) = -2 by norm_num, zpow_neg, zpow_two]
  field_simp

/-- **Coefficients with distinct scalar parts give distinct potentials** in `ℝ₊^{m+1}`: their
boundary values differ. -/
theorem chainKernel_ne_of_one_ne (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {X Y : ChainCoeff}
    (h : X.one ≠ Y.one) :
    ¬ ∀ q : 𝔼 × ℝ, 0 < q.2 → chainKernel m k X q = chainKernel m k Y q := by
  intro H
  refine chainDist_ne_of_one_ne hm hk le_rfl h (funext fun ℓ => ?_)
  ext φ
  refine tendsto_nhds_unique (tendsto_integral_chainKernel hk X ℓ φ)
    ((tendsto_integral_chainKernel hk Y ℓ φ).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [H (x, t) ht]

/-- **`−ē₀∂C(k, X) = C(k − 1, Z)`** for `Z = ē₀hX`. -/
theorem neg_conjGenZero_spatialDiracHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : ChainCoeff.e0 * (ChainCoeff.b * X) = Z) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m k X) q) = chainKernel m K Z q := by
  subst hK hZ
  rw [neg_spatialDiracHS_chainKernel_eq hm hk rfl rfl hq,
    cliffordLift_conjGenZeroOp_chainKernel (by omega) _ hq]

/-- **A printed `D̄C(k, X) = C(k − 1, Z)` with the wrong coefficient fails**, if the scalar parts of
`cX` and `Z` differ. -/
theorem not_cauchyRiemannConjHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : (ChainCoeff.c * X).one ≠ Z.one) :
    ¬ ∀ q : 𝔼 × ℝ, 0 < q.2 → cauchyRiemannConjHS (chainKernel m k X) q = chainKernel m K Z q :=
  fun H => chainKernel_ne_of_one_ne hm (by omega) hZ fun q hq =>
    (cauchyRiemannConjHS_chainKernel_eq hm hk hK rfl hq).symm.trans (H q hq)

/-! ## The identities of the chain, grouped as the paper states them -/

/-- `ē₀B_k = ē₀ · B_k`: `C(k, ē₀h) = ē₀C(k, h)`. -/
theorem chainKernel_e0b {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k ChainCoeff.e0b q =
      cliffordLift m (conjGenZeroOp m) (chainKernel m k ChainCoeff.b q) := by
  rw [cliffordLift_conjGenZeroOp_chainKernel hk _ hq, ChainCoeff.e0_mul_b]

/-- **The Cauchy–Riemann system of `A_k`, `B_k`**: `∂_{x₀}A_k + ∂B_k = 0`,
`∂_{x₀}B_k + ∂A_k = 0`. -/
theorem cauchyRiemann_chainKernel_a (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m k ChainCoeff.a) q (0, 1) +
        spatialDiracHS (chainKernel m k ChainCoeff.b) q = 0 ∧
      fderiv ℝ (chainKernel m k ChainCoeff.b) q (0, 1) +
        spatialDiracHS (chainKernel m k ChainCoeff.a) q = 0 := by
  simpa using cauchyRiemann_chainKernel hm hk ChainCoeff.a hq

/-- **`A_{k−1} = ∂_{x₀}A_k = −∂B_k`, `B_{k−1} = ∂_{x₀}B_k = −∂A_k`.** -/
theorem recurrence_chainKernel (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (fderiv ℝ (chainKernel m k ChainCoeff.a) q (0, 1) = chainKernel m K ChainCoeff.a q ∧
      -spatialDiracHS (chainKernel m k ChainCoeff.b) q = chainKernel m K ChainCoeff.a q) ∧
    (fderiv ℝ (chainKernel m k ChainCoeff.b) q (0, 1) = chainKernel m K ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m k ChainCoeff.a) q = chainKernel m K ChainCoeff.b q) :=
  ⟨⟨fderiv_chainKernel_time_eq hm hk hK _ hq,
      neg_spatialDiracHS_chainKernel_eq hm hk hK ChainCoeff.b_mul_b hq⟩,
    ⟨fderiv_chainKernel_time_eq hm hk hK _ hq,
      neg_spatialDiracHS_chainKernel_eq hm hk hK (ChainCoeff.mul_a _) hq⟩⟩

/-- **`A_k` and `ē₀B_k` are conjugate harmonic potentials of `C_{k−1}`**:
`D̄A_k = D̄(ē₀B_k) = C_{k−1}`. -/
theorem potentials_chainKernel_a_e0b (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m k ChainCoeff.a) q = chainKernel m K ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m k ChainCoeff.e0b) q = chainKernel m K ChainCoeff.c q :=
  ⟨cauchyRiemannConjHS_chainKernel_eq hm hk hK (ChainCoeff.mul_a _) hq,
    cauchyRiemannConjHS_chainKernel_eq hm hk hK ChainCoeff.c_mul_e0b hq⟩

/-- **`C_k` is a monogenic potential of `C_{k−1}`**: `D̄C_k = ∂_{x₀}C_k = (−ē₀∂)C_k = C_{k−1}`. -/
theorem potential_chainKernel_c (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m k ChainCoeff.c) q = chainKernel m K ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m k ChainCoeff.c) q (0, 1) = chainKernel m K ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m k ChainCoeff.c) q) =
        chainKernel m K ChainCoeff.c q :=
  ⟨cauchyRiemannConjHS_chainKernel_eq hm hk hK ChainCoeff.c_mul_c hq,
    fderiv_chainKernel_time_eq hm hk hK _ hq, neg_conjGenZero_spatialDiracHS_chainKernel_eq hm hk hK
      (by rw [ChainCoeff.e0_mul_b_mul, ChainCoeff.e0b_mul_c]) hq⟩

/-- **The scheme `−∂A_k = B_{k−1}`, `−∂a_k = b_{k−1}`; `−∂B_k = A_{k−1}`, `−∂b_k = a_{k−1}`.** -/
theorem scheme_chain (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    (-spatialDiracHS (chainKernel m k ChainCoeff.a) q = chainKernel m K ChainCoeff.b q ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) = chainDist m K 0 ChainCoeff.b) ∧
    (-spatialDiracHS (chainKernel m k ChainCoeff.b) q = chainKernel m K ChainCoeff.a q ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) = chainDist m K 0 ChainCoeff.a) :=
  ⟨⟨neg_spatialDiracHS_chainKernel_eq hm hk hK (ChainCoeff.mul_a _) hq,
      neg_chainDiracDist_chainDist_eq hm hk hK le_rfl (ChainCoeff.mul_a _)⟩,
    ⟨neg_spatialDiracHS_chainKernel_eq hm hk hK ChainCoeff.b_mul_b hq,
      neg_chainDiracDist_chainDist_eq hm hk hK le_rfl ChainCoeff.b_mul_b⟩⟩

/-- **`−∂D(k, t, a) = D(k − 1, t, b)`, `−∂D(k, t, b) = D(k − 1, t, a)`,
`−ē₀∂D(k, t, c) = D(k − 1, t, c)`.** -/
theorem neg_chainDiracDist_chainDist_abc (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : k - 1 = K)
    {t : ℝ} (ht : 0 ≤ t) :
    (fun ℓ => -chainDiracDist (chainDist m k t ChainCoeff.a) ℓ) = chainDist m K t ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k t ChainCoeff.b) ℓ) = chainDist m K t ChainCoeff.a ∧
      cliffordMulLeftDist (conjGenZero m)
          (fun ℓ => -chainDiracDist (chainDist m k t ChainCoeff.c) ℓ) =
        chainDist m K t ChainCoeff.c :=
  ⟨neg_chainDiracDist_chainDist_eq hm hk hK ht (ChainCoeff.mul_a _),
    neg_chainDiracDist_chainDist_eq hm hk hK ht ChainCoeff.b_mul_b,
    neg_conjGenZero_chainDiracDist_chainDist_eq hm hk hK ht
      (by rw [ChainCoeff.e0_mul_b_mul, ChainCoeff.e0b_mul_c])⟩

/-- **The convolutions `a_j ∗ A_k = b_j ∗ B_k = A_K`, `a_j ∗ B_k = b_j ∗ A_k = B_K`**,
`K = j + k + 1`, of the members `D(j, s, ·)`, `D(k, t, ·)`. -/
theorem isBasisConvolution_chainDist_ab (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m)
    (hk : k + 1 < m) (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s + t = u) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.a)
        (chainDist m k t ChainCoeff.a) (chainDist m K u ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.b)
        (chainDist m k t ChainCoeff.b) (chainDist m K u ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.a)
        (chainDist m k t ChainCoeff.b) (chainDist m K u ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.b)
        (chainDist m k t ChainCoeff.a) (chainDist m K u ChainCoeff.b)) :=
  ⟨⟨isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu (ChainCoeff.a_mul _),
      isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu ChainCoeff.b_mul_b⟩,
    ⟨isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu (ChainCoeff.a_mul _),
      isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu (ChainCoeff.mul_a _)⟩⟩

/-- **The Hilbert transform `H = b_{−1}` on the chain**: `H[D(k, t, a)] = D(k, t, b)`,
`H[D(k, t, b)] = D(k, t, a)`, `ē₀H[D(k, t, c)] = D(k, t, c)`. -/
theorem hilbert_chainDist (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : -1 + k + 1 = K)
    (hK' : K + 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t ChainCoeff.a) (chainDist m K t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t ChainCoeff.b) (chainDist m K t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m k t ChainCoeff.c) (chainDist m K t ChainCoeff.c) :=
  ⟨isBasisConvolution_chainDist_eq hm (by omega) hk hK hK' le_rfl ht (zero_add t)
      (ChainCoeff.mul_a _),
    isBasisConvolution_chainDist_eq hm (by omega) hk hK hK' le_rfl ht (zero_add t) ChainCoeff.b_mul_b,
    isBasisConvolution_chainDist_eq hm (by omega) hk hK hK' le_rfl ht (zero_add t)
      ChainCoeff.e0b_mul_c⟩

/-- **`H ∗ A_k = B_k = A_k ∗ H` and `H ∗ B_k = A_k = B_k ∗ H`**, at `x₀ = t`. -/
theorem hilbert_chainDist_comm (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t ChainCoeff.a) (chainDist m k t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m k t ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m k t ChainCoeff.b)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t ChainCoeff.b) (chainDist m k t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m k t ChainCoeff.b)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m k t ChainCoeff.a)) :=
  ⟨⟨(hilbert_chainDist hm hk (by ring) hk ht).1, isBasisConvolution_chainDist_eq hm hk (by omega)
      (by ring) hk ht le_rfl (add_zero t) (ChainCoeff.a_mul _)⟩,
    ⟨(hilbert_chainDist hm hk (by ring) hk ht).2.1, isBasisConvolution_chainDist_eq hm hk
      (by omega) (by ring) hk ht le_rfl (add_zero t) ChainCoeff.b_mul_b⟩⟩

/-- **The Szegő-type projections**: `c_j ∗ A_k = c_j ∗ ē₀B_k = c_j ∗ C_k = C_K`, `K = j + k + 1`,
of the members `D(j, s, ·)`, `D(k, t, ·)`. -/
theorem szego_chainDist (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m) (hk : k + 1 < m)
    (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s + t = u) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.c)
        (chainDist m k t ChainCoeff.a) (chainDist m K u ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.c)
        (chainDist m k t ChainCoeff.e0b) (chainDist m K u ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.c)
        (chainDist m k t ChainCoeff.c) (chainDist m K u ChainCoeff.c) :=
  ⟨isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu (ChainCoeff.mul_a _),
    isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu ChainCoeff.c_mul_e0b,
    isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu ChainCoeff.c_mul_c⟩

/-- **`A_j ∗ c_k = ē₀B_j ∗ c_k = C_j ∗ c_k = C_K`**, `K = j + k + 1`. -/
theorem szego_chainDist_left (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m) (hk : k + 1 < m)
    (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s + t = u) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.a)
        (chainDist m k t ChainCoeff.c) (chainDist m K u ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.e0b)
        (chainDist m k t ChainCoeff.c) (chainDist m K u ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s ChainCoeff.c)
        (chainDist m k t ChainCoeff.c) (chainDist m K u ChainCoeff.c) :=
  ⟨isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu (ChainCoeff.a_mul _),
    isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu ChainCoeff.e0b_mul_c,
    isBasisConvolution_chainDist_eq hm hj hk hK hK' hs ht hu ChainCoeff.c_mul_c⟩

/-- **The boundary values `a_k`, `b_k`, `c_k`, `k ≥ 0`, against their neighbours** (Lemmas 5.4,
5.6): (i) `−∂a_k = b_K`, `−∂b_k = a_K`, `−ē₀∂c_k = c_K`; (ii) `H[a_k] = b_k`, `H[b_k] = a_k`,
`ē₀H[c_k] = c_k`; (iii) `c_{−1} ∗ a_k = c_{−1} ∗ ē₀b_k = c_{−1} ∗ c_k = c_k`; (iv)
`a_K ∗ c₀ = c₀ ∗ a_K = c_k`, `ē₀b_K ∗ c₀ = c₀ ∗ ē₀b_K = c_k`, `K = k − 1`. -/
theorem lemma_upstream_chainDist (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m) (hK : K + 1 = k)
    (hK0 : -1 ≤ K) :
    ((fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) = chainDist m K 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) = chainDist m K 0 ChainCoeff.a ∧
      cliffordMulLeftDist (conjGenZero m)
          (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.c) ℓ) =
        chainDist m K 0 ChainCoeff.c) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.b) (chainDist m k 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m k 0 ChainCoeff.c) (chainDist m k 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m k 0 ChainCoeff.e0b) (chainDist m k 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m k 0 ChainCoeff.c) (chainDist m k 0 ChainCoeff.c)) ∧
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m K 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m k 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m K 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m K 0 ChainCoeff.e0b)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m k 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m K 0 ChainCoeff.e0b) (chainDist m k 0 ChainCoeff.c))) :=
  ⟨neg_chainDiracDist_chainDist_abc hm hk (by omega) le_rfl,
    hilbert_chainDist hm hk (by ring) hk le_rfl,
    szego_chainDist hm (by omega) hk (by ring) hk le_rfl le_rfl (add_zero 0),
    ⟨(szego_chainDist_left hm (by omega) (by omega) (by omega) hk le_rfl le_rfl (add_zero 0)).1,
      (szego_chainDist hm (by omega) (by omega) (by omega) hk le_rfl le_rfl (add_zero 0)).1⟩,
    ⟨(szego_chainDist_left hm (by omega) (by omega) (by omega) hk le_rfl le_rfl (add_zero 0)).2.1,
      (szego_chainDist hm (by omega) (by omega) (by omega) hk le_rfl le_rfl (add_zero 0)).2.1⟩⟩

/-- **The boundary values in the families `T*`, `U*`**, for every `k + 1 < m`. -/
theorem chainDist_zero_eq_tStar_uStar (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) :
    chainDistA (m := m) k 0 = ((((-(2 * π)) ^ (-k - 1) : ℝ) : ℂ) /
        radialNormalizer 𝔼 ((-k - 1 : ℤ) : ℂ)) • tStar 𝔼 (-(m : ℂ) + k + 1) ∧
      chainDistB (m := m) k 0 j = (-((((-(2 * π)) ^ (-k - 1) : ℝ) : ℂ) /
        radialNormalizer 𝔼 ((-k : ℤ) : ℂ))) •
          uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + k + 1) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  exact ⟨chainDistA_zero_eq_tStar hk, chainDistB_zero_eq_uStar hk j⟩

/-- **`A_{−1} = (2/σ_{m+1})x₀/|x|^{m+1}`, `B_{−1} = −(2/σ_{m+1})x̲/|x|^{m+1}`.** -/
theorem chainKernel_neg_one_eq {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelA (-1) (x, t) =
        ((2 / sphereAreaHS m * t / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) =
        ((-(2 / sphereAreaHS m * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  rw [two_div_sphereAreaHS, chainKernelA_neg_one ht, chainKernelB_neg_one ht, Complex.ofReal_neg]
  exact ⟨rfl, rfl⟩

/-! ## The kernels of Proposition 5.1 (ii) -/

/-- **`a₀ = −(−Δ)^{−1/2}`**: the Fourier symbol of `a₀` is `−(2π|ξ|)^{−1}`, that of `−(−Δ)^{−1/2}`. -/
theorem isFunctionDist_fourier_chainDistA_zero_zero (hm : 2 ≤ m) :
    IsFunctionDist (𝓕 (chainDistA (m := m) 0 0)) fun ξ => -((((2 * π * ‖ξ‖)⁻¹ : ℝ)) : ℂ) := by
  refine (isFunctionDist_fourier_chainDistA (by omega) le_rfl).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [chainSymbol, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    zero_sub, Int.reduceNeg, zpow_neg_one, inv_neg, Complex.ofReal_neg]

/-- **`b₀ = −E`**, `E = −(1/σ_m) x̲/|x̲|^m` the fundamental solution of `∂`: in each coordinate
`b₀ = (1/σ_m) xⱼ/|x̲|^m`, `σ_m = 2π^{m/2}/Γ(m/2)`, `m ≥ 2`. -/
theorem isFunctionDist_chainDistB_zero_zero (hm : 2 ≤ m) (j : Fin m) :
    IsFunctionDist (chainDistB (m := m) 0 0 j) fun x =>
      (((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) : ℝ) : ℂ) := by
  have hs : -(Module.finrank ℝ 𝔼 : ℝ) < (-(m : ℂ) + 1).re := by simp
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  rw [chainDistB_zero_zero hm j]
  refine ((isFunctionDist_uStar _ hs).smul _).congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  have hn := norm_pos_iff.2 hx
  have hN : radialNormalizer 𝔼 (-(m : ℂ) + 1 + 1) = π := by
    rw [radialNormalizer, finrank_euclideanSpace_fin,
      show (-(m : ℂ) + 1 + 1 + m) / 2 = 1 by ring, Complex.cpow_one, Complex.Gamma_one]
    simp
  have hpow : (‖x‖ : ℂ) ^ (-(m : ℂ) + 1) = ((‖x‖ ^ (m - 1))⁻¹ : ℝ) := by
    rw [show (-(m : ℂ) + 1) = (((-((m - 1 : ℕ) : ℤ)) : ℤ) : ℂ) by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring,
      Complex.cpow_intCast, zpow_neg, zpow_natCast]
    push_cast; rfl
  rw [hN, hpow, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  have hm1 : ‖x‖ ^ m = ‖x‖ ^ (m - 1) * ‖x‖ := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hm1' : (‖x‖ : ℂ) ^ m = (‖x‖ : ℂ) ^ (m - 1) * ‖x‖ := by exact_mod_cast hm1
  have := Real.pi_pos
  have hn' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [hm1']
  field_simp

/-! ## The downstream potentials in Gegenbauer and `₂F₁` form, with the paper's constants -/

/-- **`A_{−k} = (−1)^{k+1}(2^{k+1}/σ_{m+1}) k! (1/(m − 1)) (Γ(−m − 2k + 2)/Γ(−m − k + 2))
(Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) (|x̲|^k/|x|^{m+2k−1}) i^k C_k^{−k+1−m/2}(i x₀/|x̲|)`**, `k ≥ 1`,
`x̲ ≠ 0`, the `Γ`-ratios read as limits of `Γ(a + ε)/Γ(b + ε)`. -/
theorem chainKernelA_neg_eq_gegenbauer_gammaRatio (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) / Real.Gamma (-(m : ℝ) - k + 2 + ε))
        (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : 𝔼}, x ≠ 0 →
        chainKernelA (-(k : ℤ)) (x, t) =
          (((-1) ^ (k + 1) * 2 ^ (k + 1) / sphereAreaHS m * k.factorial * (1 / ((m : ℝ) - 1)) *
            ρ₁ * ρ₂ * (‖x‖ ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) *
          Complex.I ^ k * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) k).map
            (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨_, _, tendsto_Gamma_div_Gamma_add_nat (n := k) (by ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k) (by ring), fun ht x hx => ?_⟩
  rw [chainKernelA_neg_eq_gegenbauer hm k hk ht hx, ← two_div_sphereAreaHS,
    show (2 : ℝ) - m - 2 * k = -(m : ℝ) - 2 * k + 2 by ring,
    show (3 / 2 : ℝ) - m / 2 - k = -(m : ℝ) / 2 + 3 / 2 - k by ring]
  congr 3
  ring

/-- **`B_{−k} = (−1)^k(2^k/σ_{m+1})(k − 1)! (Γ(−m − 2k + 2)/Γ(−m − k + 1))
(Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k)) (|x̲|^{k−1}x̲/|x|^{m+2k−1}) i^{k−1} C_{k−1}^{−k+1−m/2}(i x₀/|x̲|)`**,
in each coordinate, `k ≥ 1`, `x̲ ≠ 0`, the `Γ`-ratios read as limits. -/
theorem chainKernelB_neg_eq_gegenbauer_gammaRatio (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) (j : Fin m) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) / Real.Gamma (-(m : ℝ) - k + 1 + ε))
        (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : 𝔼}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          (((-1) ^ k * 2 ^ k / sphereAreaHS m * (k - 1).factorial * ρ₁ * ρ₂ *
            (‖x‖ ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) *
          Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) (k - 1)).map
            (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  refine ⟨_, _, tendsto_Gamma_div_Gamma_add_nat (n := k - 1) (by rw [hk1]; ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by rw [hk1]; linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k - 1) (by rw [hk1]; ring), fun ht x hx => ?_⟩
  rw [chainKernelB_neg_eq_gegenbauer hm k hk ht j hx, ← two_div_sphereAreaHS,
    show (2 : ℝ) - m - 2 * k = -(m : ℝ) - 2 * k + 2 by ring,
    show (3 / 2 : ℝ) - m / 2 - k = -(m : ℝ) / 2 + 3 / 2 - k by ring]
  congr 3
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- **`A_{−k} = −(2^{2k+1}/σ_{m+1})(1/(m − 1)) (Γ(−m − 2k + 2)/Γ(−m − k + 2))
(Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) (Γ(−m/2 + 1)/Γ(−m/2 − k + 1)) (x₀^k/|x|^{m+2k−1})
₂F₁(−k/2, (1 − k)/2; m/2; −|x̲|²/x₀²)`**, `k ≥ 1`, `x̲ ≠ 0`, the `Γ`-ratios read as limits. -/
theorem chainKernelA_neg_eq_hypergeometric_gammaRatio (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) / Real.Gamma (-(m : ℝ) - k + 2 + ε))
        (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : 𝔼}, x ≠ 0 →
        chainKernelA (-(k : ℤ)) (x, t) =
          ((-(2 ^ (2 * k + 1) / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-(k : ℝ) / 2) ((1 - (k : ℝ)) / 2) ((m : ℝ) / 2)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨_, _, _, tendsto_Gamma_div_Gamma_add_nat (n := k) (by ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k) (by ring),
    tendsto_Gamma_add_nat_div_Gamma (n := k) (by ring), fun ht x hx => ?_⟩
  rw [chainKernelA_neg_eq_hypergeometric hm k hk ht hx, ← two_div_sphereAreaHS,
    show (2 : ℝ) - m - 2 * k = -(m : ℝ) - 2 * k + 2 by ring,
    show (3 / 2 : ℝ) - m / 2 - k = -(m : ℝ) / 2 + 3 / 2 - k by ring,
    show -(k : ℝ) + 1 - m / 2 = -(m : ℝ) / 2 - k + 1 by ring]
  congr 1
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [show (-1 : ℝ) ^ (k * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
  ring

/-- **`B_{−k} = −(2^{2k−1}/σ_{m+1}) (Γ(−m − 2k + 2)/Γ(−m − k + 1)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k))
(Γ(−m/2)/Γ(−m/2 − k + 1)) (x₀^{k−1}x̲/|x|^{m+2k−1}) ₂F₁(−(k − 1)/2, 1 − k/2; m/2 + 1; −|x̲|²/x₀²)`**,
in each coordinate, `k ≥ 1`, `x̲ ≠ 0`, the `Γ`-ratios read as limits: the `₂F₁` form of
[BDeBDeS14, §4.3] corrected (`not_chainKernelB_neg_eq_hypergeometric_printed`). -/
theorem chainKernelB_neg_eq_hypergeometric_gammaRatio (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k)
    (j : Fin m) :
    ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : 𝔼}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          ((-(2 ^ (2 * k - 1) / sphereAreaHS m) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-((k : ℝ) - 1) / 2) (1 - (k : ℝ) / 2) ((m : ℝ) / 2 + 1)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  refine ⟨_, _, _, tendsto_Gamma_div_Gamma_add_nat (n := k - 1) (by rw [hk1]; ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by rw [hk1]; linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k - 1) (by rw [hk1]; ring),
    tendsto_Gamma_add_nat_div_Gamma (n := k - 1) (by rw [hk1]; ring), fun ht x hx => ?_⟩
  rw [chainKernelB_neg_eq_hypergeometric hm k hk ht j hx, ← two_div_sphereAreaHS,
    show (2 : ℝ) - m - 2 * k = -(m : ℝ) - 2 * k + 2 by ring,
    show (3 / 2 : ℝ) - m / 2 - k = -(m : ℝ) / 2 + 3 / 2 - k by ring,
    show -(k : ℝ) + 1 - m / 2 = -(m : ℝ) / 2 - k + 1 by ring]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [show (-1 : ℝ) ^ (n * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
  ring

/-- **[BDeBDeS14, §4.3], the printed `₂F₁` form of `B_{−k}`**,
`B_{−k} = −(2^{2k+1}/σ_{m+1}) (Γ(−m − 2k + 2)/Γ(−m − k + 1)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k))
(Γ(−m/2 + 1)/Γ(−m/2 − k + 2)) (x₀^{k−1}x̲/|x|^{m+2k−1}) ₂F₁(−(k + 1)/2, 1 − k/2; m/2; −|x̲|²/x₀²)`,
fails, the `Γ`-ratios read as limits: at `m = 2`, `k = 1`, `x̲ = e₁`, `x₀ = 1` it gives `6` times
`B_{−1}⁽¹⁾`. The corrected form is `chainKernelB_neg_eq_hypergeometric_gammaRatio`. -/
theorem not_chainKernelB_neg_eq_hypergeometric_printed :
    ¬ ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 1 ≤ k → ∀ j : Fin m, ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          ((-(2 ^ (2 * k + 1) / sphereAreaHS m) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-((k : ℝ) + 1) / 2) (1 - (k : ℝ) / 2) ((m : ℝ) / 2)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := by
  intro h
  obtain ⟨ρ₁, ρ₂, ρ₃, h1, h2, h3, hB⟩ := h 2 le_rfl 1 le_rfl 0
  have e1 := tendsto_nhds_unique h1 (tendsto_Gamma_add_nat_div_Gamma (n := 0)
    (a := -((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) + 2) (b := -((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1)
    (by push_cast; ring))
  have e2 := tendsto_nhds_unique h2 (tendsto_Gamma_add_nat_div_Gamma (n := 0)
    (a := -((2 : ℕ) : ℝ) / 2 + 1 / 2) (b := -((2 : ℕ) : ℝ) / 2 + 3 / 2 - ((1 : ℕ) : ℝ))
    (by push_cast; ring))
  have e3 := tendsto_nhds_unique h3 (tendsto_Gamma_add_nat_div_Gamma (n := 0)
    (a := -((2 : ℕ) : ℝ) / 2 + 1) (b := -((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ) + 2)
    (by push_cast; ring))
  simp only [ascPochhammer_zero, Polynomial.eval_one] at e1 e2 e3
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with hxdef
  have hx1 : ‖x‖ = 1 := by simp [hxdef]
  have hx0 : x 0 = 1 := by simp [hxdef]
  have hx : x ≠ 0 := by intro h0; simp [h0] at hx1
  have hv := hB one_pos hx
  rw [show -(((1 : ℕ) : ℤ)) = -(((0 : ℕ) : ℤ) + 1) by simp,
    chainKernelB_neg_eq (by norm_num) 0 one_pos 0 x, ← two_div_sphereAreaHS, e1, e2, e3, hx1,
    hx0] at hv
  have hF : ordinaryHypergeometric (-(((1 : ℕ) : ℝ) + 1) / 2) (1 - ((1 : ℕ) : ℝ) / 2)
      (((2 : ℕ) : ℝ) / 2) (-1 ^ 2 / 1 ^ 2 : ℝ) = 3 / 2 := by
    rw [show -(((1 : ℕ) : ℝ) + 1) / 2 = -1 by norm_num, ordinaryHypergeometric_neg_one]
    norm_num
  rw [hF] at hv
  have hσ := sphereAreaHS_pos (m := 2)
  have hv' := Complex.ofReal_injective hv
  simp only [downPoly, Polynomial.eval_C] at hv'
  norm_num at hv'
  have hq : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt 2 ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hσ := sphereAreaHS_pos (m := 2)
  have hp : 0 < (Real.sqrt 2 ^ 3)⁻¹ := by positivity
  rw [hq] at hv'
  generalize (Real.sqrt 2 ^ 3)⁻¹ = s at hv' hp
  field_simp at hv'
  nlinarith

end CliffordAnalysis
