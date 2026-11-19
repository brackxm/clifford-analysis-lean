/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteWavelet

/-!
# Fourier transforms of the Clifford–Hermite filters and wavelets

[BDeSS03, §§6–8] uses the Fourier transform `F̂(y) = ∫ e^{−i⟨x, y⟩} F(x) dx` of `ℂ_m`-valued
functions.  Here it is taken in the coordinates `ℂ_m = CliffordCoordVec m` of
`Smooth/ComplexCliffordCoordinates.lean`, with real Clifford-valued functions embedded by `cliffordC`,
and computed through the unitary transform `F = (2π)^{−m/2} F̂` on `𝓢(ℝᵐ; ℂ_m)` and its rules
`F ∂ = i x F` (`ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`), the Fourier invariance of the Gaussian
and the Hecke identity `F[e^{−|x|²/2} P(√2 x)] = (−i)ᵏ e^{−|y|²/2} P(√2 y)`
(`Spherical/CliffordHermiteFunctions.lean`).

## Main results

* `iterate_dirac_gaussPoly` — `∂ⁿ [e^{−|x|²/2} Q(√2 x)] = (−2^{−1/2})ⁿ e^{−|x|²/2} ((x − 2∂)ⁿ Q)(√2 x)`, and
  `cliffordPolynomialRealize_iterate_doubledHermiteStep` — `((x − 2∂)ⁿ Q)(√2 y) = 2^{n/2} H_n(Q')(y)`
  when `Q(√2 y) = Q'(y)`: the Schwartz-space derivatives of the Gaussian are the generalized
  wavelets `ψ_{n,k}`, with no identification of `∂` on Schwartz space and on smooth functions;
* `unitaryFourier_genCliffordHermiteWaveletSchwartz` — `F[ψ_{n,k}](ξ) = (−i)^{n+k} e^{−|ξ|²/2} ξⁿ P_k(ξ)`;
* `integral_cexp_smul_genCliffordHermiteWavelet`, `integral_cexp_smul_cliffordHermiteWavelet` — the
  source's `ψ̂_{n,k}(ξ) = (2π)^{m/2} (−i)^{n+k} e^{−|ξ|²/2} ξⁿ P_k(ξ)`;
* `integral_cexp_smul_cliffordHermiteFilter` — **[BDeSS03, §6]**
  `D̂_n^σ(y) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{m/2} yⁿ e^{−σ²|y|²/4}`, and
  `integral_cexp_smul_cliffordHermiteFilter_polar` — the printed polar form `ξⁿ ρⁿ`, `y = ρ ξ`;
* `integral_cexp_smul_genCliffordHermiteFilter` — **[BDeSS03, §7]**
  `D̂_{n,k}^σ(y) = 2^{(2k−n)/2} σ^{n−2k}/γ_{n,k} (−1)ᵏ (2π)^{m/2} (iy)ⁿ P_k(i∂_y) e^{−σ²|y|²/4}`,
  with `P_k(i∂_y) e^{−σ²|y|²/4} = iᵏ (−σ²/2)ᵏ P_k(y) e^{−σ²|y|²/4}` (Hobson's formula for the
  harmonic coordinates of `P_k`) written out;
* `norm_cliffordC_ι_pow`, `norm_cliffordHermiteWaveletFourier` — `|ξⁿ| = |ξ|ⁿ` in `ℂ_m`, so
  `|ψ̂_n(ξ)| = (2π)^{m/2} e^{−|ξ|²/2} |ξ|ⁿ`;
* `cliffordHermiteAdmissibility`, `integrable_admissibility`, `cliffordHermiteAdmissibility_eq` —
  **the admissibility constant** of [BDeSS03, §8], `C_n = A_{m−1}^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ`, finite for
  `n ≥ 1`, with `C_n = (2π)ᵐ (n − 1)!/2` (`A_{m−1}` read as the area of `S^{m−1}`).

## What is not here

The operator `P_k(i∂_y)` itself: [BDeSS03, §7] writes `D̂_{n,k}^σ` with it, and the statement here
replaces `P_k(i∂_y) e^{−σ²|y|²/4}` by its value `iᵏ (−σ²/2)ᵏ P_k(y) e^{−σ²|y|²/4}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Derivatives of Gaussians in Schwartz space -/

variable (m) in
/-- The operator `Q ↦ x Q − 2 ∂ Q` on Clifford polynomials. -/
def doubledHermiteStep (Q : CliffordPolynomial m) : CliffordPolynomial m :=
  polynomialPosition Q - (2 : ℝ) • polynomialDirac Q

/-- **`∂[e^{−|x|²/2} Q(√2 x)] = −2^{−1/2} e^{−|x|²/2} ((x − 2∂) Q)(√2 x)`**. -/
theorem dirac_gaussPoly (Q : CliffordPolynomial m) :
    (schwartzDiracWeyl m).dirac (gaussPoly m Q) =
      (-((√2 : ℝ) : ℂ)⁻¹) • gaussPoly m (doubledHermiteStep m Q) := by
  have h : (schwartzDiracWeyl m).dirac (gaussPoly m Q) =
      ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (gaussPoly m Q) -
        (schwartzDiracWeyl m).pos (gaussPoly m Q) := by
    simp only [LinearMap.add_apply, add_sub_cancel_right]
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * 2 = ((√2 : ℝ) : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hne, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [h, dirac_add_pos_gaussPoly, pos_gaussPoly, doubledHermiteStep, map_sub, map_smul]
  set a := gaussPoly m (polynomialDirac Q)
  set b := gaussPoly m (polynomialPosition Q)
  calc ((√2 : ℝ) : ℂ) • a - ((√2 : ℝ) : ℂ)⁻¹ • b =
      (((√2 : ℝ) : ℂ)⁻¹ * 2) • a - ((√2 : ℝ) : ℂ)⁻¹ • b := by rw [hs]
    _ = _ := by rw [← Complex.coe_smul]; push_cast; module

/-- **`∂ⁿ [e^{−|x|²/2} Q(√2 x)] = (−2^{−1/2})ⁿ e^{−|x|²/2} ((x − 2∂)ⁿ Q)(√2 x)`**. -/
theorem iterate_dirac_gaussPoly (n : ℕ) (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac ^ n) (gaussPoly m Q) =
      ((-((√2 : ℝ) : ℂ)⁻¹) ^ n) • gaussPoly m ((doubledHermiteStep m)^[n] Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, dirac_gaussPoly, smul_smul, pow_succ,
      Function.iterate_succ_apply']

/-- **`((x − 2∂)ⁿ Q)(√2 y) = 2^{n/2} H_n(Q')(y)`** whenever `Q(√2 y) = Q'(y)`. -/
theorem cliffordPolynomialRealize_iterate_doubledHermiteStep {Q Q' : CliffordPolynomial m}
    (hQ : ∀ y, cliffordPolynomialRealize m Q (√2 • y) = cliffordPolynomialRealize m Q' y) (n : ℕ) :
    ∀ y, cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] Q) (√2 • y) =
      (√2 ^ n) • cliffordPolynomialRealize m (cliffordHermite n Q') y := by
  induction n with
  | zero => simpa using hQ
  | succ n ih =>
    intro y
    have hf : (fun w => cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] Q) (√2 • w)) =
        (√2 ^ n) • cliffordPolynomialRealize m (cliffordHermite n Q') := funext ih
    have hd : smoothDirac (cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] Q)) (√2 • y) =
        ((√2)⁻¹ * √2 ^ n) • cliffordPolynomialRealize m (polynomialDirac (cliffordHermite n Q')) y := by
      have h := smoothDirac_comp_smul (cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] Q)) √2 y
      rw [hf, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_cliffordPolynomialRealize] at h
      rw [mul_smul, h, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 two_pos).ne', one_smul]
    rw [Function.iterate_succ_apply', doubledHermiteStep, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      cliffordPolynomialRealize_polynomialPosition, ← smoothDirac_cliffordPolynomialRealize, hd,
      smoothPosition, ih, map_smul, cliffordHermite_succ, map_sub, Pi.sub_apply,
      cliffordPolynomialRealize_polynomialPosition, smoothPosition, smul_mul_smul_comm, smul_smul,
      smul_sub, pow_succ]
    have h2 : (2 : ℝ) * ((√2)⁻¹ * √2 ^ n) = √2 ^ n * √2 := by
      have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
      have h2' : (2 : ℝ) * (√2)⁻¹ = √2 := by
        rw [mul_inv_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt zero_le_two]
      calc (2 : ℝ) * ((√2)⁻¹ * √2 ^ n) = (2 * (√2)⁻¹) * √2 ^ n := by ring
        _ = √2 ^ n * √2 := by rw [h2']; ring
    rw [h2, mul_comm (√2 : ℝ)]

/-- The Gaussian `e^{−|x|²/2} · 1` in `𝓢(ℝᵐ; ℂ_m)` is `gaussPoly 1`. -/
theorem norm_sq_eq_euclideanNormSq_ofLp (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = euclideanNormSq (WithLp.ofLp x) := by
  rw [EuclideanSpace.norm_sq_eq, euclideanNormSq]
  simp [Real.norm_eq_abs, sq_abs]

/-! ## The Fourier transform of a derivative -/

/-- **`F ∂ⁿ = iⁿ xⁿ F`** on `𝓢(ℝᵐ; ℂ_m)`. -/
theorem unitaryFourier_dirac_pow (n : ℕ) (f : CliffordSchwartz m) :
    unitaryFourier _ _ (((schwartzDiracWeyl m).dirac ^ n) f) =
      (Complex.I ^ n) • ((schwartzDiracWeyl m).pos ^ n) (unitaryFourier _ _ f) := by
  have h : ∀ n : ℕ, (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).dirac ^ n =
      Complex.I ^ n • ((schwartzDiracWeyl m).pos ^ n * (schwartzDiracWeylFourier m).F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, (schwartzDiracWeylFourier m).F_dirac,
        mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]
  have := congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T f) (h n)
  simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply] using this

/-- Left multiplication by `∑ rᵢ bᵢ` in `ℂ_m`. -/
theorem cliffordMulC_sum_smul {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ι → EuclideanCliffordAlgebra m)
    (w : CliffordCoordVec m) :
    cliffordMulC (∑ i ∈ s, r i • b i) w = ∑ i ∈ s, ((r i : ℝ) : ℂ) • cliffordMulC (b i) w := by
  simp only [cliffordMulC_apply, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul, smul_comm]

/-- **The vector variable on `𝓢(ℝᵐ; ℂ_m)`**: `(x f)(y) = y f(y)`. -/
theorem pos_apply (h : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    ((schwartzDiracWeyl m).pos h) y = cliffordMulC (ιₘ (WithLp.ofLp y)) (h y) := by
  rw [DiracWeylSystem.pos, LinearMap.sum_apply, sum_apply, ι_eq_sum_smul_generator, cliffordMulC_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change schwartzCliffordOp _ (schwartzCoordOp i h) y = _
  rw [schwartzCliffordOp_apply, schwartzCoordOp_apply, map_smul]
  rfl

/-- `(xⁿ f)(y) = yⁿ f(y)`. -/
theorem pos_pow_apply (n : ℕ) (h : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    (((schwartzDiracWeyl m).pos ^ n) h) y = cliffordMulC (ιₘ (WithLp.ofLp y) ^ n) (h y) := by
  induction n with
  | zero => simp [cliffordMulC_one]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pos_apply, ih, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul,
      pow_succ']

variable (m) in
/-- **The generalized mother wavelets in `𝓢(ℝᵐ; ℂ_m)`**: `(−1)ⁿ 2^{−k/2} ∂ⁿ [e^{−|x|²/2} P(√2 x)]`,
equal to `ψ_{n,k}` when `P` is an inner spherical monogenic of degree `k`
(`genCliffordHermiteWaveletSchwartz_apply`). -/
def genCliffordHermiteWaveletSchwartz (P : CliffordPolynomial m) (k n : ℕ) : CliffordSchwartz m :=
  (((-1) ^ n * ((√2 ^ k : ℝ) : ℂ)⁻¹) : ℂ) • ((schwartzDiracWeyl m).dirac ^ n) (gaussPoly m P)

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- The Schwartz wavelet is `ψ_{n,k}`: `Ψ(x) = e^{−|x|²/2} H_{n,k}(x) P_k(x)`. -/
theorem genCliffordHermiteWaveletSchwartz_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    genCliffordHermiteWaveletSchwartz m P k n x =
      cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x)) := by
  have hQ : ∀ y, cliffordPolynomialRealize m P (√2 • y) =
      cliffordPolynomialRealize m ((√2 ^ k) • P) y := fun y => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul]; rfl
  have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have h1 : cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] P) (fun j => √2 * x j) =
      (√2 ^ n * √2 ^ k) • cliffordPolynomialRealize m (cliffordHermite n P) (WithLp.ofLp x) := by
    have h := cliffordPolynomialRealize_iterate_doubledHermiteStep hQ n (WithLp.ofLp x)
    rw [cliffordHermite, map_smul, ← cliffordHermite, map_smul, Pi.smul_apply, smul_smul] at h
    exact h
  rw [genCliffordHermiteWaveletSchwartz, smul_apply, iterate_dirac_gaussPoly, smul_apply, gaussPoly_apply,
    h1, genCliffordHermiteWavelet, cliffordHermiteRadial_mul_realize hP hPm, norm_sq_eq_euclideanNormSq_ofLp]
  simp only [map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [neg_inv, inv_pow, neg_pow]
  push_cast
  have hne' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  field_simp
  ring

/-- **`F[ψ_{n,k}](ξ) = (−i)^{n+k} e^{−|ξ|²/2} ξⁿ P_k(ξ)`**, the unitary Fourier transform. -/
theorem unitaryFourier_genCliffordHermiteWaveletSchwartz (hm : 0 < m) (n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (genCliffordHermiteWaveletSchwartz m P k n) ξ =
      ((-Complex.I) ^ (n + k) * (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hF : unitaryFourier _ _ (gaussPoly m P) = (-Complex.I) ^ k • gaussPoly m P := by
    have h := unitaryFourier_cliffordHermiteFunction hP hPm hm 0
    simpa [cliffordHermiteFunction] using h
  have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [genCliffordHermiteWaveletSchwartz, map_smul, smul_apply, unitaryFourier_dirac_pow, hF, map_smul,
    smul_apply, smul_apply, pos_pow_apply, gaussPoly_apply,
    show (fun j => √2 * ξ j) = √2 • WithLp.ofLp ξ from rfl,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP, norm_sq_eq_euclideanNormSq_ofLp]
  simp only [map_smul, ← Complex.coe_smul, smul_smul, cliffordMulC_cliffordC]
  congr 1
  rw [neg_pow (Complex.I), pow_add, neg_pow (Complex.I) k]
  push_cast
  have hne' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  field_simp
  ring

end Monogenic

/-! ## The source's Fourier integral -/

/-- **The source's transform**: `∫ e^{−i⟨x, y⟩} f(x) dx = (2π)^{m/2} F[f](y)`. -/
theorem integral_cexp_smul_eq_unitaryFourier (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • unitaryFourier _ _ f y := by
  rw [unitaryFourier_apply, finrank_euclideanSpace_fin, smul_smul, neg_div, Real.rpow_neg (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

/-- The source's transform of a dilated Schwartz function:
`∫ e^{−i⟨x, y⟩} a f(c x) dx = (2π)^{m/2} a c^{−m} F[f](y/c)`, `c > 0`. -/
theorem integral_cexp_smul_dilation (f : CliffordSchwartz m) {c : ℝ} (hc : 0 < c) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • (a • f (c • x)) =
      ((2 * π) ^ ((m : ℝ) / 2) * a * (c ^ m)⁻¹ : ℝ) • unitaryFourier _ _ f (c⁻¹ • y) := by
  have hint : (fun x => Complex.exp (-(Complex.I * ⟪x, y⟫)) • (a • f (c • x))) =
      fun x => Complex.exp (-(Complex.I * ⟪x, y⟫)) •
        ((a : ℂ) • schwartzDilation _ _ c hc.ne' f) x := by
    funext x
    rw [smul_apply, schwartzDilation_apply, Complex.coe_smul]
  rw [hint, integral_cexp_smul_eq_unitaryFourier, map_smul, smul_apply, unitaryFourier_dilation_apply hc,
    finrank_euclideanSpace_fin]
  simp only [Complex.coe_smul, smul_smul]
  congr 1
  ring

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- **The Fourier transform of the generalized wavelets** [BDeSS03, §8]:
`ψ̂_{n,k}(ξ) = (2π)^{m/2} (−i)^{n+k} e^{−|ξ|²/2} ξⁿ P_k(ξ)`. -/
theorem integral_cexp_smul_genCliffordHermiteWavelet (hm : 0 < m) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x)) =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
          (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  simp_rw [← genCliffordHermiteWaveletSchwartz_apply hP hPm]
  rw [integral_cexp_smul_eq_unitaryFourier, unitaryFourier_genCliffordHermiteWaveletSchwartz hP hPm hm,
    ← Complex.coe_smul, smul_smul, mul_assoc]

/-- The generalized filter functions are dilated generalized wavelets:
`D_{n,k}^σ(x) = (−1)^{n+k} 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) (√2/σ)^{−k} ψ_{n,k}(√2 x/σ)`. -/
theorem cliffordC_genCliffordHermiteFilter {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordC m (genCliffordHermiteFilter σ P k n (WithLp.ofLp x)) =
      ((-1) ^ (n + k) * genCliffordHermiteFactor m σ k n * ((√2 / σ) ^ k)⁻¹ : ℝ) •
        genCliffordHermiteWaveletSchwartz m P k n ((√2 / σ) • x) := by
  have hc : (√2 / σ) ^ k ≠ 0 := pow_ne_zero _ (div_pos (Real.sqrt_pos.2 two_pos) hσ).ne'
  rw [genCliffordHermiteWaveletSchwartz_apply hP hPm, WithLp.ofLp_smul, genCliffordHermiteWavelet,
    genCliffordHermiteFilter_eq hP, cliffordPolynomialRealize_smul_of_mem_homogeneous hP (√2 / σ),
    mul_smul_comm, smul_smul, ← map_smul, ← cliffordHermiteWindow_sq, cliffordHermiteWindow_sq_eq_gaussian hσ.ne',
    gaussian, smul_smul]
  congr 1
  field_simp

/-- **[BDeSS03, §7]**, the Fourier transform of the generalized filter functions:
`D̂_{n,k}^σ(y) = 2^{(2k−n)/2} σ^{n−2k}/γ_{n,k} (−1)ᵏ (2π)^{m/2} (iy)ⁿ P_k(i∂_y) e^{−σ²|y|²/4}`, with
`P_k(i∂_y) e^{−σ²|y|²/4} = iᵏ (−σ²/2)ᵏ P_k(y) e^{−σ²|y|²/4}` written out (so that the right-hand
side is `(2π)^{m/2} i^{n+k} σⁿ/(2^{n/2} γ_{n,k}) yⁿ P_k(y) e^{−σ²|y|²/4}`). -/
theorem integral_cexp_smul_genCliffordHermiteFilter (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • cliffordC m (genCliffordHermiteFilter σ P k n (WithLp.ofLp x)) =
      (((2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) / cliffordHermiteTransformConst m n k *
          (-1) ^ k * (2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ n *
          (Complex.I ^ k * ((-(σ ^ 2 / 2)) ^ k : ℝ)) *
          (Real.exp (-(σ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 4) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp y) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp y)) := by
  have hc0 : 0 < √2 / σ := div_pos (Real.sqrt_pos.2 two_pos) hσ
  simp_rw [cliffordC_genCliffordHermiteFilter hP hPm hσ]
  rw [integral_cexp_smul_dilation _ hc0, unitaryFourier_genCliffordHermiteWaveletSchwartz hP hPm hm,
    WithLp.ofLp_smul, map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, smul_pow,
    smul_mul_smul_comm, map_smul, euclideanNormSq_smul, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, smul_smul]
  congr 1
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have he : -((√2 / σ)⁻¹ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 2 =
      -(σ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 4 := by
    rw [inv_div, div_pow, hs2]; ring
  rw [he]
  set E := Real.exp (-(σ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 4)
  have hhalf : ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) / 2) = √2 ^ j := fun j => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
  have h1 : (2 : ℝ) ^ ((2 * k + m : ℝ) / 2) = √2 ^ (2 * k + m) := by
    rw [← hhalf]; push_cast; ring_nf
  have h2 : (2 : ℝ) ^ (((2 * k : ℝ) - n) / 2) = √2 ^ (2 * k) / √2 ^ n := by
    rw [sub_div, Real.rpow_sub two_pos, ← hhalf, ← hhalf]; push_cast; ring_nf
  have h3 : σ ^ ((n : ℝ) - 2 * k) = σ ^ n / σ ^ (2 * k) := by
    rw [Real.rpow_sub hσ, Real.rpow_natCast, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hγ := (cliffordHermiteTransformConst_pos hm n k).ne'
  have hreal : (2 * π) ^ ((m : ℝ) / 2) * ((-1) ^ (n + k) * genCliffordHermiteFactor m σ k n *
        ((√2 / σ) ^ k)⁻¹) * ((√2 / σ) ^ m)⁻¹ * ((√2 / σ)⁻¹ ^ n * (√2 / σ)⁻¹ ^ k) * (-1) ^ (n + k) =
      2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) / cliffordHermiteTransformConst m n k *
        (-1) ^ k * (2 * π) ^ ((m : ℝ) / 2) * (-(σ ^ 2 / 2)) ^ k := by
    have hsq : ∀ j : ℕ, ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := fun j => by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc _ = ((-1 : ℝ) ^ (n + k) * (-1) ^ (n + k)) * ((2 * π) ^ ((m : ℝ) / 2) *
          genCliffordHermiteFactor m σ k n * (((√2 / σ) ^ k)⁻¹ * ((√2 / σ) ^ m)⁻¹ *
            ((√2 / σ)⁻¹ ^ n * (√2 / σ)⁻¹ ^ k))) := by ring
      _ = ((-1 : ℝ) ^ k * (-1) ^ k) * (2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) /
          cliffordHermiteTransformConst m n k * (2 * π) ^ ((m : ℝ) / 2) * (σ ^ 2 / 2) ^ k) := by
        rw [hsq, hsq, one_mul, one_mul, genCliffordHermiteFactor, h1, h2, h3,
          show σ ^ 2 / 2 = σ ^ 2 / √2 ^ 2 by rw [hs2], inv_div]
        have hσ' : σ ≠ 0 := hσ.ne'
        simp only [div_pow]
        field_simp
        ring
      _ = _ := by rw [neg_pow (σ ^ 2 / 2)]; ring
  have hI : (-Complex.I) ^ (n + k) = (((-1 : ℝ) ^ (n + k) : ℝ) : ℂ) * (Complex.I ^ n * Complex.I ^ k) := by
    push_cast; rw [neg_pow, pow_add]; ring
  rw [hI]
  have key := congrArg (fun r : ℝ => (r : ℂ) * (Complex.I ^ n * Complex.I ^ k) * (E : ℂ)) hreal
  push_cast at key ⊢
  linear_combination key

end Monogenic

/-! ## The radial case: §6 -/

/-- **The Fourier transform of the Clifford–Hermite wavelets** [BDeSS03, §8]:
`ψ̂_n(ξ) = (2π)^{m/2} (−i)ⁿ e^{−|ξ|²/2} ξⁿ`. -/
theorem integral_cexp_smul_cliffordHermiteWavelet (hm : 0 < m) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • cliffordC m (cliffordHermiteWavelet m n (WithLp.ofLp x)) =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) • cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n) := by
  have h := integral_cexp_smul_genCliffordHermiteWavelet (CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (polynomialDirac_ofClifford (1 : EuclideanCliffordAlgebra m)) hm n ξ
  have hw : ∀ x : EuclideanPoint m,
      genCliffordHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 n x = cliffordHermiteWavelet m n x := by
    intro x
    simp [genCliffordHermiteWavelet, cliffordHermiteWavelet, CliffordPolynomial.ofClifford,
      cliffordPolynomialRealize_tmul]
  simp only [hw] at h
  simp only [add_zero, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul,
    mul_one] at h
  exact h

/-- **[BDeSS03, §6]**, the Fourier transform of the filter functions:
`D̂_n^σ(y) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{m/2} yⁿ e^{−σ²|y|²/4}`. -/
theorem integral_cexp_smul_cliffordHermiteFilter (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((m : ℝ) / 2) : ℝ) *
          (Real.exp (-(σ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 4) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp y) ^ n) := by
  simp_rw [← genCliffordHermiteFilter_one]
  rw [integral_cexp_smul_genCliffordHermiteFilter (CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (polynomialDirac_ofClifford (1 : EuclideanCliffordAlgebra m)) hm hσ n y]
  simp only [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul, mul_one]
  congr 1
  have h2 : (2 : ℝ) ^ (((2 * ((0 : ℕ) : ℝ)) - n) / 2) = (2 ^ ((n : ℝ) / 2))⁻¹ := by
    rw [Nat.cast_zero, mul_zero, zero_sub, neg_div, Real.rpow_neg zero_le_two]
  have h3 : σ ^ ((n : ℝ) - 2 * ((0 : ℕ) : ℝ)) = σ ^ n := by
    rw [Nat.cast_zero, mul_zero, sub_zero, Real.rpow_natCast]
  rw [h2, h3]
  have hγ := (cliffordHermiteTransformConst_pos hm n 0).ne'
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  push_cast
  field_simp
  ring

/-- **[BDeSS03, §6]**, the printed polar form: for `y = ρ ξ`, `|ξ| = 1`,
`D̂_n^σ(ρ ξ) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{m/2} ξⁿ ρⁿ e^{−σ²ρ²/4}`. -/
theorem integral_cexp_smul_cliffordHermiteFilter_polar (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (ρ : ℝ) {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ = 1) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) • cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((m : ℝ) / 2) : ℝ) * ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n) := by
  rw [integral_cexp_smul_cliffordHermiteFilter hm hσ n, WithLp.ofLp_smul, map_smul, smul_pow, map_smul,
    euclideanNormSq_smul, ← norm_sq_eq_euclideanNormSq_ofLp, hξ, one_pow, mul_one, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ## The admissibility constant -/

/-- `\overline{aⁿ} = āⁿ`. -/
theorem cliffordConj_pow (a : EuclideanCliffordAlgebra m) (n : ℕ) :
    cliffordConj (a ^ n) = cliffordConj a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, cliffordConj_mul, ih, ← pow_succ']

/-- `|a|² = [ā a]₀` in `ℂ_m`. -/
theorem norm_cliffordC_sq (a : EuclideanCliffordAlgebra m) :
    ‖cliffordC m a‖ ^ 2 = cliffordScalarCoord m (cliffordConj a * a) := by
  rw [← inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [cliffordC_apply, cliffordCoordinatesEuclideanEquiv]

/-- **`|ξⁿ| = |ξ|ⁿ`** in `ℂ_m`. -/
theorem norm_cliffordC_ι_pow (v : EuclideanPoint m) (n : ℕ) :
    ‖cliffordC m (ιₘ v ^ n)‖ = euclideanNorm v ^ n := by
  have h : ‖cliffordC m (ιₘ v ^ n)‖ ^ 2 = (euclideanNorm v ^ n) ^ 2 := by
    rw [norm_cliffordC_sq, cliffordConj_pow, cliffordConj_ι, ← (Commute.neg_left (Commute.refl (ιₘ v))).mul_pow,
      neg_mul, ι_mul_ι_self, neg_smul, neg_neg, smul_pow, one_pow, map_smul, cliffordScalarCoord_one,
      smul_eq_mul, mul_one, ← pow_mul, ← sq_euclideanNorm, ← pow_mul, mul_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) n) two_ne_zero).1 h

variable (m) in
/-- The source's Fourier transform `ψ̂_n(ξ) = ∫ e^{−i⟨x, ξ⟩} ψ_n(x) dx` of the mother wavelets. -/
def cliffordHermiteWaveletFourier (n : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : CliffordCoordVec m :=
  ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • cliffordC m (cliffordHermiteWavelet m n (WithLp.ofLp x))

/-- `|ψ̂_n(ξ)| = (2π)^{m/2} e^{−|ξ|²/2} |ξ|ⁿ`. -/
theorem norm_cliffordHermiteWaveletFourier (hm : 0 < m) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖cliffordHermiteWaveletFourier m n ξ‖ = (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) * ‖ξ‖ ^ n := by
  rw [cliffordHermiteWaveletFourier, integral_cexp_smul_cliffordHermiteWavelet hm, norm_smul,
    norm_cliffordC_ι_pow, ← norm_sq_eq_euclideanNormSq_ofLp, norm_mul, norm_mul, norm_pow, norm_neg,
    Complex.norm_I, one_pow, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  congr 1
  rw [← euclideanNorm_euclideanSpaceEquiv]
  rfl

variable (m) in
/-- **The admissibility constant** of [BDeSS03, §8], `C_n = A_{m−1}^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ`, with
`A_{m−1}` read as the area of the unit sphere `S^{m−1}`. -/
def cliffordHermiteAdmissibility (n : ℕ) : ℝ :=
  ((sphereMeasure m).real Set.univ)⁻¹ *
    ∫ ξ : EuclideanSpace ℝ (Fin m), ‖cliffordHermiteWaveletFourier m n ξ‖ ^ 2 / ‖ξ‖ ^ m

/-- The radial profile of the admissibility integrand. -/
def admissibilityProfile (m n : ℕ) (r : ℝ) : ℝ :=
  ((2 * π) ^ ((m : ℝ) / 2) * Real.exp (-r ^ 2 / 2) * r ^ n) ^ 2 / r ^ m

/-- On `(0, ∞)`: `r^{m−1} (|ψ̂_n|²/rᵐ)(r) = (2π)ᵐ r^{2n−1} e^{−r²}`. -/
theorem admissibilityProfile_eq (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ (m - 1) • admissibilityProfile m n r =
      (2 * π) ^ m * (r ^ ((2 * n - 1 : ℕ) : ℝ) * Real.exp (-1 * r ^ 2)) := by
  have h1 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast ((2 * π) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    push_cast; ring_nf
  have h2 : Real.exp (-r ^ 2 / 2) ^ 2 = Real.exp (-1 * r ^ 2) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : (r ^ n) ^ 2 = r ^ (2 * n - 1) * r := by
    rw [← pow_mul, ← pow_succ, show 2 * n - 1 + 1 = n * 2 by omega]
  have h4 : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [admissibilityProfile, smul_eq_mul, mul_pow, mul_pow, h1, h2, h3, h4, Real.rpow_natCast]
  have hr' : r ≠ 0 := hr.ne'
  field_simp

/-- The admissibility integrand is `admissibilityProfile` of `|ξ|`. -/
theorem admissibility_integrand_eq (hm : 0 < m) (n : ℕ) :
    (fun ξ : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m n ξ‖ ^ 2 / ‖ξ‖ ^ m) =
      fun ξ => admissibilityProfile m n (euclideanNorm (euclideanSpaceEquiv m ξ)) := by
  funext ξ
  rw [norm_cliffordHermiteWaveletFourier hm, euclideanNorm_euclideanSpaceEquiv, admissibilityProfile]

/-- **The admissibility condition** [BDeSS03, §8]: `∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ < ∞` for `n ≥ 1`. -/
theorem integrable_admissibility (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    Integrable fun ξ : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m n ξ‖ ^ 2 / ‖ξ‖ ^ m := by
  rw [admissibility_integrand_eq hm]
  refine (measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
    (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding
      (g := fun x : EuclideanPoint m => admissibilityProfile m n (euclideanNorm x))).2 ?_
  rw [integrable_radial_iff hm]
  have hs : (-1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq one_pos hs).const_mul ((2 * π) ^ m))
    (fun r hr => (admissibilityProfile_eq hm hn hr).symm) measurableSet_Ioi

/-- **The value of the admissibility constant**: `C_n = (2π)ᵐ (n − 1)!/2` for `n ≥ 1`. -/
theorem cliffordHermiteAdmissibility_eq (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility m n = (2 * π) ^ m * (n - 1).factorial / 2 := by
  have hA := (sphereMeasure_real_univ_pos hm).ne'
  have hI : ∫ ξ : EuclideanSpace ℝ (Fin m), ‖cliffordHermiteWaveletFourier m n ξ‖ ^ 2 / ‖ξ‖ ^ m =
      (sphereMeasure m).real Set.univ * ((2 * π) ^ m * (n - 1).factorial / 2) := by
    rw [admissibility_integrand_eq hm, integral_euclideanSpaceEquiv (fun x => admissibilityProfile m n
      (euclideanNorm x)), integral_radial hm, smul_eq_mul]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => admissibilityProfile_eq hm hn hr),
      integral_const_mul]
    simp_rw [← Real.rpow_two]
    rw [integral_rpow_mul_exp_neg_mul_rpow two_pos (by
        have : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith) one_pos, Real.one_rpow, one_mul]
    have hq : (((2 * n - 1 : ℕ) : ℝ) + 1) / 2 = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; ring
    rw [hq, Real.Gamma_nat_eq_factorial]
    ring
  rw [cliffordHermiteAdmissibility, hI, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

end CliffordAnalysis
