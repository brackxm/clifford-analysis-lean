/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierOddRadial

/-!
# The cylindrical Fourier spectrum in Kummer form

The forms of the cylindrical Fourier spectra of the generalized Clifford–Hermite functions that
[BDeSS09b, §6.3] (pp. 81–95) prints and [BDeSS10b], [BDeSS08] did not:

* the Gaussian `e^{−|x|²/2}` and `x e^{−|x|²/2}` written out (`gaussMonogenic_ofClifford_one`,
  `gaussVecMonogenic_ofClifford_one`); their spectra `₁F₁((m − 1)/2; 1/2; −|ξ|²/2)` and
  `(m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ` with the Kummer-transformed forms (`cylFourier_gauss`,
  `cylFourier_gauss_vec`), the Funk–Hecke displays and the three series of the computation
  (`cylFourier_gauss_funkHecke`, `cylFourier_gauss_series`, `cylFourier_gauss_vec_funkHecke`,
  `cylFourier_gauss_vec_series`), and the vanishing of `∫ sinc|x ∧ ξ| x e^{−|x|²/2}` (Remark 6.4,
  `integral_sinc_smul_gauss_vec`);
* the spectra of `e^{−|x|²/2} P_k` and `e^{−|x|²/2} x P_k` with `₁F₁` at `−|ξ|²/2`
  (`cylFourier_gaussMonogenic_even_kummerM`, `_odd_kummerM`, `cylFourier_gaussVecMonogenic_even_kummerM`,
  `_odd_kummerM`);
* the spectra of `φ_{2p,k,j}` and `φ_{2p+1,k,j}` through Proposition 6.3
  (`sum_choose_neg_two_pow_hyp2F2_eq_kummerM`): the Kummer forms
  `(−2)ᵖ ((2k + m)/2)_p e^{−|ξ|²/2} P_k(ξ) ∑ᵤ C(p, u) (b)_u/((a)_u(c)_u) (−|ξ|²)ᵘ
  ₁F₁(1 − m/2; c + u; |ξ|²/2)` (`cylFourier_hermiteLaguerre_even_kummerM`, `_odd_kummerM`,
  `cylFourier_hermiteLaguerre_vec_even_kummerM`, `_vec_odd_kummerM`), the `√2` of
  `H_{2p+1,k}(√2 x) = 2ᵖ p! √2 x L_p^{m/2+k}(|x|²)` in (6.14) (`_sqrt_two`), and the same spectra
  of `₁F₁(−p; m/2 + k; |x|²) P_k(x) e^{−|x|²/2}` and `₁F₁(−p; m/2 + k + 1; |x|²) x P_k(x)
  e^{−|x|²/2}` (`cylFourier_kummerM_even`, `_odd`, `_vec_even`, `_vec_odd`);
* the series of §6.3.5 A): (6.10), the sum after `ℓ' = ℓ − k/2`
  (`cylFourier_hermiteLaguerre_even_series_shift`), and the double sum after writing the `₂F₁` out
  and exchanging (`cylFourier_hermiteLaguerre_even_double_sum`);
* the `k = 0` displays of Proposition 6.4: the Funk–Hecke step
  (`cylFourier_hermiteLaguerre_zero_funkHecke`) and the substitution `x = √(1 − t²)` with (6.13)
  (`ClassicalAnalysis.intervalIntegral_cos_sqrt_one_sub_sq_substitution`, in
  `ClassicalAnalysis/SpecialFunctions/CylindricalSpectrumIntegrals` beside [GR, p. 427]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The Gaussian and `x` times the Gaussian -/

/-- `e^{−|x|²/2}` is `gaussMonogenic` of the constant `1`. -/
theorem gaussMonogenic_ofClifford_one :
    gaussMonogenic (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1 := by
  funext x; rw [gaussMonogenic, cliffordPolynomialRealize_ofClifford_one]

/-- `x e^{−|x|²/2}` is `gaussVecMonogenic` of the constant `1`. -/
theorem gaussVecMonogenic_ofClifford_one :
    gaussVecMonogenic (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x) := by
  funext x; rw [gaussVecMonogenic, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-- **[BDeSS09b, Conclusion 6.1], p. 83**: `𝓕_cyl[e^{−|x|²/2}](ξ) = ₁F₁((m − 1)/2; 1/2; −|ξ|²/2)
= ₁F₁(1 − m/2; 1/2; |ξ|²/2) e^{−|ξ|²/2}`, `m ≥ 2`. -/
theorem cylFourier_gauss (hm : 2 ≤ m) (ξ : E) :
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) ξ =
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2) • cliffordC m 1 ∧
      cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) ξ =
        (kummerM (1 - (m : ℝ) / 2) (1 / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m 1 := by
  have h := cylFourier_gaussMonogenic_even hm (⟨0, rfl⟩ : Even 0)
    (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m)) ξ
  rw [gaussMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one] at h
  simp only [Nat.cast_zero, zero_add] at h
  refine ⟨?_, h⟩
  rw [h, kummerM_mul_exp_neg_half _ (by norm_num),
    show (1 : ℝ) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) - 1) / 2 by ring]

/-- **[BDeSS09b, §6.3.1], p. 81**, the Funk–Hecke step for the Gaussian:
`𝓕_cyl[e^{−|x|²/2}](ρη) = A_{m−1}/(2π)^{m/2} ∫₀^∞ e^{−r²/2} r^{m−1}
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} dt dr`, `m ≥ 2`. -/
theorem cylFourier_gauss_funkHecke (hm : 2 ≤ m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (m - 1) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) • cliffordC m 1 := by
  have h := cylFourier_gaussMonogenic_even_funkHecke hm (⟨0, rfl⟩ : Even 0)
    (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m)) hη hρ
  simpa only [gaussMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one,
    legendreSpace_zero_eval, mul_one, zero_add] using h

/-- `A_{m−1} (2π)^{−m/2} √π = 2^{1−m/2}/Γ((m − 1)/2)`. -/
theorem cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi' (hm : 2 ≤ m) :
    cylSphereArea m * fourierBesselConst m * √π =
      2 ^ (1 - (m : ℝ) / 2) / Gamma (((m : ℝ) - 1) / 2) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi hm
  have hG1 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) - 1) / 2)).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < (m : ℝ) / 2)).ne'
  rw [eq_div_iff hG1]
  rw [mul_div_assoc', div_eq_div_iff hG2 hG2] at h
  apply mul_right_cancel₀ hG2
  linear_combination h

/-- **[BDeSS09b, §6.3.1], pp. 81–82**, the series of the Gaussian's spectrum, `m ≥ 2`:
`𝓕_cyl[e^{−|x|²/2}](ρη) = A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+m−1} dr)
(∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} dt)
= A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} 2^{ℓ+m/2−1} Γ(ℓ + m/2) √π Γ((2ℓ + m − 1)/2)/Γ((2ℓ + m)/2)
= 1/Γ((m − 1)/2) ∑_ℓ (−1)^ℓ ρ^{2ℓ} 2^ℓ/(2ℓ)! Γ((2ℓ + m − 1)/2)`, each series summable. -/
theorem cylFourier_gauss_series (hm : 2 ≤ m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
        (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2)))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    HasSum (fun l : ℕ => (-1) ^ l * ρ ^ (2 * l) * 2 ^ l / ((2 * l)! : ℝ) *
        Gamma ((2 * (l : ℝ) + m - 1) / 2))
      (Gamma (((m : ℝ) - 1) / 2) * kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
        ρ ^ (2 * l) * (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2)) • cliffordC m 1 ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
        ρ ^ (2 * l) * (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
        (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2))) •
        cliffordC m 1 ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      ((Gamma (((m : ℝ) - 1) / 2))⁻¹ * ∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) * 2 ^ l /
        ((2 * l)! : ℝ) * Gamma ((2 * (l : ℝ) + m - 1) / 2)) • cliffordC m 1 := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have hG1 := (Gamma_pos_of_pos ha).ne'
  have hA : cylSphereArea m * fourierBesselConst m ≠ 0 := by
    have h := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi' hm
    intro h0; rw [h0, zero_mul] at h
    exact (div_ne_zero (by positivity) hG1) h.symm
  have hK : cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2) • cliffordC m 1 := by
    rw [(cylFourier_gauss hm (ρ • η)).1, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one]
  -- the third series
  have h3 : HasSum (fun l : ℕ => (-1) ^ l * ρ ^ (2 * l) * 2 ^ l / ((2 * l)! : ℝ) *
      Gamma ((2 * (l : ℝ) + m - 1) / 2))
      (Gamma (((m : ℝ) - 1) / 2) * kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) := by
    refine ((hasSum_Gamma_div_factorial_two_mul_kummerM ha ρ).mul_left
      (Gamma (((m : ℝ) - 1) / 2))).congr_fun fun l => ?_
    rw [show ((m : ℝ) - 1) / 2 + l = (2 * (l : ℝ) + m - 1) / 2 by ring]
    field_simp
  -- the second series is the third times `(A c)⁻¹`
  have e23 : ∀ l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
      (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
      (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2)) =
      (cylSphereArea m * fourierBesselConst m)⁻¹ * (Gamma (((m : ℝ) - 1) / 2))⁻¹ *
        ((-1) ^ l * ρ ^ (2 * l) * 2 ^ l / ((2 * l)! : ℝ) *
          Gamma ((2 * (l : ℝ) + m - 1) / 2)) := fun l => by
    have hC := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi' hm
    have hGl := (Gamma_pos_of_pos (by positivity : (0 : ℝ) < l + (m : ℝ) / 2)).ne'
    have h2 : (2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * 2 ^ (1 - (m : ℝ) / 2) = 2 ^ l := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast]; ring_nf
    rw [show (2 * (l : ℝ) + m) / 2 = l + (m : ℝ) / 2 by ring]
    set Ac := cylSphereArea m * fourierBesselConst m with hAc
    set G0 := Gamma (((m : ℝ) - 1) / 2) with hG0
    have key : (2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * √π = Ac⁻¹ * G0⁻¹ * 2 ^ l := by
      rw [← h2, show Ac⁻¹ * G0⁻¹ * ((2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * 2 ^ (1 - (m : ℝ) / 2)) =
        2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * (2 ^ (1 - (m : ℝ) / 2) / G0) / Ac by
          field_simp, ← hC]
      field_simp
    calc (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
          (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
          (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma (l + (m : ℝ) / 2))
        = (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) * Gamma ((2 * (l : ℝ) + m - 1) / 2) *
            ((2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * √π) *
            (Gamma (l + (m : ℝ) / 2) / Gamma (l + (m : ℝ) / 2)) := by ring
      _ = _ := by rw [key, div_self hGl]; ring
  have h2 : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
      (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
      (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2)))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) := by
    have h := (h3.mul_left ((cylSphereArea m * fourierBesselConst m)⁻¹ *
      (Gamma (((m : ℝ) - 1) / 2))⁻¹)).congr_fun fun l => e23 l
    convert h using 1
    field_simp
  have h1 : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) :=
    h2.congr_fun fun l => by
      rw [(gauss_series_integrals hm l).1, (gauss_series_integrals hm l).2]
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [hK, h1.tsum_eq, mul_inv_cancel_left₀ hA]
  · rw [hK, h2.tsum_eq, mul_inv_cancel_left₀ hA]
  · rw [hK, h3.tsum_eq, inv_mul_cancel_left₀ hG1]

/-- **[BDeSS09b, Conclusion 6.2], p. 84**: `𝓕_cyl[e^{−|x|²/2} x](ξ)
= (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ = (m − 1) ₁F₁(1 − m/2; 3/2; |ξ|²/2) e^{−|ξ|²/2} ξ`,
`m ≥ 2`. -/
theorem cylFourier_gauss_vec (hm : 2 ≤ m) (ξ : E) :
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ =
        (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) ∧
      cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ =
        (((m : ℝ) - 1) * kummerM (1 - (m : ℝ) / 2) (3 / 2) (‖ξ‖ ^ 2 / 2) *
          Real.exp (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) := by
  have h := cylFourier_gaussVecMonogenic_even hm (⟨0, rfl⟩ : Even 0)
    (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m)) ξ
  rw [gaussVecMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one, mul_one] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  refine ⟨?_, h⟩
  rw [h, mul_assoc, kummerM_mul_exp_neg_half _ (by norm_num),
    show (3 : ℝ) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) + 1) / 2 by ring]

/-- **[BDeSS09b, §6.3.2], p. 83**, the Funk–Hecke step for `x e^{−|x|²/2}`, `m ≥ 2`:
`𝓕_cyl[e^{−|x|²/2} x](ρη) = ρ A_{m−1}/(2π)^{m/2} ∫₀^∞ r^{m+1} e^{−r²/2}
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−1)/2} dt dr η`. -/
theorem cylFourier_gauss_vec_funkHecke (hm : 2 ≤ m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), r ^ (m + 1) *
        Real.exp (-r ^ 2 / 2) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2)) • cliffordC m (euclideanVec η) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := cylFourier_gaussRadialVecMonogenic_even_funkHecke hm (⟨0, rfl⟩ : Even 0)
    (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m)) 1 hη hρ
  rw [gaussRadialVecMonogenic_one, gaussVecMonogenic_ofClifford_one,
    cliffordPolynomialRealize_ofClifford_one, mul_one] at h
  rw [h]
  congr 1
  have ht : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m 0).eval t - t * (legendreSpace m (0 + 1)).eval t) =
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) := fun r => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [zero_add, legendreSpace_zero_eval, legendreSpace_one_eval]
    rcases h0.eq_or_lt with h0 | h0
    · rw [show (1 : ℝ) - t * t = 1 - t ^ 2 by ring, ← h0,
        Real.zero_rpow (by linarith : ((m : ℝ) - 1) / 2 ≠ 0)]
      simp
    · rw [show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 3) / 2 + 1 by ring, Real.rpow_add h0,
        Real.rpow_one]
      ring
  simp only [ht, zero_add, eval_one, mul_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  ring

/-- **[BDeSS09b, §6.3.2], pp. 83–84**, the series of the spectrum of `x e^{−|x|²/2}`, `m ≥ 2`
(`K = ₁F₁((m + 1)/2; 3/2; −ρ²/2)`):
`𝓕_cyl[e^{−|x|²/2} x](ρη) = ρη A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ}
(∫₀^∞ r^{2ℓ+m+1} e^{−r²/2} dr)(∫_{−1}^{1} (1 − t²)^{(2ℓ+m−1)/2} dt)
= ρη A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ} 2^{ℓ+m/2} Γ(ℓ + m/2 + 1)
√π Γ((2ℓ + m + 1)/2)/Γ((2ℓ + m + 2)/2)
= 2/Γ((m − 1)/2) ρη ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ} 2^ℓ Γ((2ℓ + m + 1)/2) = (m − 1) K ρη`. -/
theorem cylFourier_gauss_vec_series (hm : 2 ≤ m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
        (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
        (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2)))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) * 2 ^ l *
        Gamma ((2 * (l : ℝ) + m + 1) / 2))
      (Gamma (((m : ℝ) - 1) / 2) / 2 * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (cylSphereArea m * fourierBesselConst m) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * (∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2)) •
        cliffordC m (euclideanVec η) ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (cylSphereArea m * fourierBesselConst m) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
        (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2))) •
        cliffordC m (euclideanVec η) ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (2 / Gamma (((m : ℝ) - 1) / 2)) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * 2 ^ l * Gamma ((2 * (l : ℝ) + m + 1) / 2)) •
        cliffordC m (euclideanVec η) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have hG1 := (Gamma_pos_of_pos ha).ne'
  have hC := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi' hm
  set Ac := cylSphereArea m * fourierBesselConst m with hAc
  set G0 := Gamma (((m : ℝ) - 1) / 2) with hG0
  set K := kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2) with hKdef
  have hA : Ac ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hC
    exact (div_ne_zero (by positivity) hG1) hC.symm
  have hK : cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x))
      (ρ • η) = (((m : ℝ) - 1) * K * ρ) • cliffordC m (euclideanVec η) := by
    rw [(cylFourier_gauss_vec hm (ρ • η)).1, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
      euclideanVec_smul, map_smul, smul_smul]
  have hGa : Gamma (((m : ℝ) + 1) / 2) = ((m : ℝ) - 1) / 2 * G0 := by
    rw [show ((m : ℝ) + 1) / 2 = ((m : ℝ) - 1) / 2 + 1 by ring, Real.Gamma_add_one ha.ne']
  have h3 : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) * 2 ^ l *
      Gamma ((2 * (l : ℝ) + m + 1) / 2)) (G0 / 2 * (((m : ℝ) - 1) * K)) := by
    have h := (hasSum_Gamma_div_factorial_two_mul_add_one_kummerM
      (by linarith : (0 : ℝ) < ((m : ℝ) + 1) / 2) ρ).mul_left (Gamma (((m : ℝ) + 1) / 2))
    convert h using 1
    · funext l
      rw [show ((m : ℝ) + 1) / 2 + l = (2 * (l : ℝ) + m + 1) / 2 by ring]
      have hGa' := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) + 1) / 2)).ne'
      field_simp
    · rw [hGa]; ring
  have e23 : ∀ l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
      (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
      (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2)) =
      Ac⁻¹ * (2 * G0⁻¹) * ((-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) * 2 ^ l *
        Gamma ((2 * (l : ℝ) + m + 1) / 2)) := fun l => by
    have hGl := (Gamma_pos_of_pos (by positivity : (0 : ℝ) < l + (m : ℝ) / 2 + 1)).ne'
    have h2 : (2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2) * 2 ^ (1 - (m : ℝ) / 2) = 2 * 2 ^ l := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_one_add' (by norm_num)
        (by positivity)]
      ring_nf
    rw [show (2 * (l : ℝ) + m + 2) / 2 = l + (m : ℝ) / 2 + 1 by ring]
    have key : (2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2) * √π = Ac⁻¹ * (2 * G0⁻¹) * 2 ^ l := by
      rw [show Ac⁻¹ * (2 * G0⁻¹) * (2 : ℝ) ^ l = (2 * 2 ^ l) / G0 / Ac by field_simp, ← h2,
        show (2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2) * 2 ^ (1 - (m : ℝ) / 2) / G0 / Ac =
          2 ^ ((l : ℝ) + (m : ℝ) / 2) * (2 ^ (1 - (m : ℝ) / 2) / G0) / Ac by ring, ← hC]
      field_simp
    calc (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
          (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
          (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma (l + (m : ℝ) / 2 + 1))
        = (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) * Gamma ((2 * (l : ℝ) + m + 1) / 2) *
            ((2 : ℝ) ^ ((l : ℝ) + (m : ℝ) / 2) * √π) *
            (Gamma (l + (m : ℝ) / 2 + 1) / Gamma (l + (m : ℝ) / 2 + 1)) := by ring
      _ = _ := by rw [key, div_self hGl]; ring
  have h2 : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
      (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
      (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2)))
      (Ac⁻¹ * (((m : ℝ) - 1) * K)) := by
    have h := (h3.mul_left (Ac⁻¹ * (2 * G0⁻¹))).congr_fun fun l => e23 l
    convert h using 1
    field_simp
  have h1 : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2))
      (Ac⁻¹ * (((m : ℝ) - 1) * K)) := by
    refine h2.congr_fun fun l => ?_
    have hr : ∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2) =
        2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1) := by
      rw [show (fun r : ℝ => r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) =
        fun r => Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m + 1) from funext fun r => mul_comm _ _,
        integral_exp_mul_pow]
      push_cast
      ring_nf
    rw [hr, intervalIntegral_one_sub_sq_rpow (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])]
    congr 3 <;> ring_nf
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [hK, h1.tsum_eq]; congr 1; field_simp
  · rw [hK, h2.tsum_eq]; congr 1; field_simp
  · rw [hK, h3.tsum_eq]; congr 1; field_simp

/-! ## The spectra of `e^{−|x|²/2} P_k` and `e^{−|x|²/2} x P_k` at `−|ξ|²/2` -/

/-- **[BDeSS09b, Conclusion 6.3 A)], p. 88**, `k` even, `m ≥ 2`:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = ₁F₁((k − 1 + m)/2; (k + 1)/2; −|ξ|²/2) P_k(ξ)`. -/
theorem cylFourier_gaussMonogenic_even_kummerM (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      kummerM (((k : ℝ) - 1 + m) / 2) (((k : ℝ) + 1) / 2) (-‖ξ‖ ^ 2 / 2) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rw [cylFourier_gaussMonogenic_even hm hk hP ξ, kummerM_mul_exp_neg_half _ (by positivity),
    show ((k : ℝ) + 1) / 2 - (1 - (m : ℝ) / 2) = ((k : ℝ) - 1 + m) / 2 by ring]

/-- **[BDeSS09b, Conclusion 6.3 B)], p. 89**, `k` odd, `m ≥ 2`:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −₁F₁((k + m)/2; (k + 2)/2; −|ξ|²/2) P_k(ξ)`. -/
theorem cylFourier_gaussMonogenic_odd_kummerM (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      (-kummerM (((k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rw [cylFourier_gaussMonogenic_odd hm hk hP ξ, kummerM_mul_exp_neg_half _ (by positivity),
    show ((k : ℝ) + 2) / 2 - (1 - (m : ℝ) / 2) = ((k : ℝ) + m) / 2 by ring]

/-- **[BDeSS09b, §6.3.4 A)], p. 89**, `k` even, `m ≥ 2`: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= (k + m − 1)/(k + 1) ₁F₁((k + m + 1)/2; (k + 3)/2; −|ξ|²/2) ξ P_k(ξ)`. -/
theorem cylFourier_gaussVecMonogenic_even_kummerM (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        kummerM (((k : ℝ) + m + 1) / 2) (((k : ℝ) + 3) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rw [cylFourier_gaussVecMonogenic_even hm hk hP ξ, mul_assoc,
    kummerM_mul_exp_neg_half _ (by positivity),
    show ((k : ℝ) + 3) / 2 - (1 - (m : ℝ) / 2) = ((k : ℝ) + m + 1) / 2 by ring]

/-- **[BDeSS09b, §6.3.4 B)], p. 89**, `k` odd, `m ≥ 2`: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= ₁F₁((k + m)/2; (k + 2)/2; −|ξ|²/2) ξ P_k(ξ)`. -/
theorem cylFourier_gaussVecMonogenic_odd_kummerM (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussVecMonogenic P) ξ =
      kummerM (((k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rw [cylFourier_gaussVecMonogenic_odd hm hk hP ξ, kummerM_mul_exp_neg_half _ (by positivity),
    show ((k : ℝ) + 2) / 2 - (1 - (m : ℝ) / 2) = ((k : ℝ) + m) / 2 by ring]

/-- **[BDeSS09b, Remark 6.4], p. 85**: `∫ sinc|x ∧ ξ| x e^{−|x|²/2} dV(x) = 0`, the integrand being
odd in `x`. -/
theorem integral_sinc_smul_gauss_vec (ξ : E) :
    ∫ x : E, Real.sinc (wedgeNorm x ξ) •
      (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) = 0 := by
  have h := integral_neg_eq_self (fun x : E => Real.sinc (wedgeNorm x ξ) •
    (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x))) (volume : Measure E)
  have hodd : ∀ x : E, Real.sinc (wedgeNorm (-x) ξ) •
      (Real.exp (-‖-x‖ ^ 2 / 2) • cliffordC m (euclideanVec (-x))) =
      -(Real.sinc (wedgeNorm x ξ) • (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x))) :=
    fun x => by
      rw [wedgeNorm, wedgeNormSq_neg_left, ← wedgeNorm, norm_neg, euclideanVec_neg, map_neg,
        smul_neg, smul_neg]
  simp only [hodd, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x : E, Real.sinc (wedgeNorm x ξ) •
      (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## The spectra of `φ_{2p,k,j}` and `φ_{2p+1,k,j}` in Kummer form -/

/-- **[BDeSS09b, §6.3.5 A)], p. 92**, `k` even, `m ≥ 3`, by Proposition 6.3:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = (−2)ᵖ ((2k + m)/2)_p P_k(ξ) e^{−|ξ|²/2}
∑ᵤ C(p, u) ((m − 1 + k)/2)_u/(((2k + m)/2)_u ((k + 1)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (k + 1)/2 + u; |ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_even_kummerM (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      ((-2) ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) - 1 + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 1) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := sum_choose_neg_two_pow_hyp2F2_eq_kummerM p (a := (2 * (k : ℝ) + m) / 2)
    (c := ((k : ℝ) + 1) / 2) (by positivity) (by positivity) (((m : ℝ) - 1 + k) / 2) ‖ξ‖
  rw [show ((k : ℝ) + 1) / 2 - ((m : ℝ) - 1 + k) / 2 = 1 - (m : ℝ) / 2 by ring] at h
  rw [cylFourier_gaussRadialMonogenic_hermiteLaguerre_even hm hk hP p ξ, ← h,
    show ((m : ℝ) + 2 * k) / 2 = (2 * (k : ℝ) + m) / 2 by ring]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [show (2 * (k : ℝ) + m + 2 * u) / 2 = (2 * (k : ℝ) + m) / 2 + u by ring]

/-- **[BDeSS09b, §6.3.5 B)], p. 93**, `k` odd, `m ≥ 3`, by Proposition 6.3:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = −(−2)ᵖ ((2k + m)/2)_p P_k(ξ) e^{−|ξ|²/2}
∑ᵤ C(p, u) ((k + m)/2)_u/(((2k + m)/2)_u ((k + 2)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (k + 2 + 2u)/2; |ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_odd_kummerM (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (-((-2) ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((k : ℝ) + m) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 2) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2 + 2 * u) / 2) (‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := sum_choose_neg_two_pow_hyp2F2_eq_kummerM p (a := (2 * (k : ℝ) + m) / 2)
    (c := ((k : ℝ) + 2) / 2) (by positivity) (by positivity) (((k : ℝ) + m) / 2) ‖ξ‖
  rw [show ((k : ℝ) + 2) / 2 - ((k : ℝ) + m) / 2 = 1 - (m : ℝ) / 2 by ring] at h
  simp only [show ∀ u : ℕ, ((k : ℝ) + 2) / 2 + u = ((k : ℝ) + 2 + 2 * u) / 2 from
    fun u => by ring] at h
  rw [cylFourier_gaussRadialMonogenic_hermiteLaguerre_odd hm hk hP p ξ, ← h,
    show ((m : ℝ) + 2 * k) / 2 = (2 * (k : ℝ) + m) / 2 by ring]
  congr 3
  refine sum_congr rfl fun u _ => ?_
  rw [show (2 * (k : ℝ) + m + 2 * u) / 2 = (2 * (k : ℝ) + m) / 2 + u by ring]

/-- **[BDeSS09b, §6.3.6 A)], p. 94**, `k` even, `m ≥ 3`, by Proposition 6.3, for
`2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}`: the spectrum is `(−2)ᵖ (k + m − 1)/(k + 1)
((2k + m + 2)/2)_p e^{−|ξ|²/2} ∑ᵤ C(p, u) ((m + k + 1)/2)_u/(((2k + m + 2)/2)_u ((3 + k)/2)_u)
(−|ξ|²)ᵘ ₁F₁(1 − m/2; (3 + k)/2 + u; |ξ|²/2) ξ P_k(ξ)`. -/
theorem cylFourier_hermiteLaguerre_vec_even_kummerM (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      ((-2) ^ p * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k + 1) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((3 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((3 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := sum_choose_neg_two_pow_hyp2F2_eq_kummerM p (a := (2 * (k : ℝ) + m + 2) / 2)
    (c := (3 + (k : ℝ)) / 2) (by positivity) (by positivity) (((m : ℝ) + k + 1) / 2) ‖ξ‖
  rw [show (3 + (k : ℝ)) / 2 - ((m : ℝ) + k + 1) / 2 = 1 - (m : ℝ) / 2 by ring] at h
  rw [cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even hm hk hP p ξ]
  congr 1
  have hs : ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
      hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2) (((k : ℝ) + m + 1) / 2)
        ((2 * (k : ℝ) + m + 2) / 2) (((k : ℝ) + 3) / 2) (-‖ξ‖ ^ 2 / 2) =
      ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
        hyp2F2 ((2 * (k : ℝ) + m + 2) / 2 + u) (((m : ℝ) + k + 1) / 2)
          ((2 * (k : ℝ) + m + 2) / 2) ((3 + (k : ℝ)) / 2) (-‖ξ‖ ^ 2 / 2) :=
    sum_congr rfl fun u _ => by
      rw [show (2 * (k : ℝ) + m + 2 + 2 * u) / 2 = (2 * (k : ℝ) + m + 2) / 2 + u by ring,
        show ((k : ℝ) + m + 1) / 2 = ((m : ℝ) + k + 1) / 2 by ring,
        show ((k : ℝ) + 3) / 2 = (3 + (k : ℝ)) / 2 by ring]
  rw [hs]
  linear_combination (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * h

/-- **[BDeSS09b, §6.3.6 B)], p. 94**, `k` odd, `m ≥ 3`, by Proposition 6.3, for
`2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}`: the spectrum is `(−2)ᵖ ((2k + m + 2)/2)_p
e^{−|ξ|²/2} ∑ᵤ C(p, u) ((m + k)/2)_u/(((2k + m + 2)/2)_u ((2 + k)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (2 + k)/2 + u; |ξ|²/2) ξ P_k(ξ)`. -/
theorem cylFourier_hermiteLaguerre_vec_odd_kummerM (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      ((-2) ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((2 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((2 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := sum_choose_neg_two_pow_hyp2F2_eq_kummerM p (a := (2 * (k : ℝ) + m + 2) / 2)
    (c := (2 + (k : ℝ)) / 2) (by positivity) (by positivity) (((m : ℝ) + k) / 2) ‖ξ‖
  rw [show (2 + (k : ℝ)) / 2 - ((m : ℝ) + k) / 2 = 1 - (m : ℝ) / 2 by ring] at h
  rw [cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_odd hm hk hP p ξ, ← h]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [show (2 * (k : ℝ) + m + 2 + 2 * u) / 2 = (2 * (k : ℝ) + m + 2) / 2 + u by ring,
    show ((k : ℝ) + m) / 2 = ((m : ℝ) + k) / 2 by ring,
    show ((k : ℝ) + 2) / 2 = (2 + (k : ℝ)) / 2 by ring]

/-! ## The `√2` of `H_{2p+1,k}(√2 x)` -/

/-- `𝓕_cyl[c f] = c 𝓕_cyl[f]` for a real constant `c`. -/
theorem cylFourier_real_smul (c : ℝ) (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => ((c : ℝ) : ℂ) • f x) ξ = c • cylFourier m f ξ := by
  rw [cylFourier_smul_left, Complex.coe_smul]

/-- **[BDeSS09b, (6.14)], p. 94**, `k` even, `m ≥ 3`, with `H_{2p+1,k}(√2 x) = 2ᵖ p! √2 x
L_p^{m/2+k}(|x|²)`: `𝓕_cyl[H_{2p+1,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (k + m − 1)/(k + 1)
(k + m/2 + 1)_p ξ P_k(ξ) ∑ᵤ C(p, u)(−2)ᵘ ₂F₂((2k + m + 2 + 2u)/2, (m + k + 1)/2; (2k + m + 2)/2,
(3 + k)/2; −|ξ|²/2)` and the Kummer form `(−2)ᵖ √2 (k + m − 1)/(k + 1) (k + m/2 + 1)_p ξ
e^{−|ξ|²/2} P_k(ξ) ∑ᵤ C(p, u) ((m + k + 1)/2)_u/(((2k + m + 2)/2)_u ((3 + k)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (3 + k)/2 + u; |ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_vec_even_sqrt_two (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) * ∑ u ∈ range (p + 1),
          (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
            (((m : ℝ) + k + 1) / 2) ((2 * (k : ℝ) + m + 2) / 2) ((3 + (k : ℝ)) / 2)
            (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      ((-2) ^ p * √2 * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k + 1) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((3 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((3 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have e1 : (k : ℝ) + (m : ℝ) / 2 + 1 = (2 * (k : ℝ) + m + 2) / 2 := by ring
  have e2 : (2 : ℝ) ^ ((p : ℝ) + 1 / 2) = √2 * 2 ^ p := by
    rw [← sqrt_two_mul_two_rpow, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · rw [cylFourier_real_smul,
      cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even hm hk hP p ξ, smul_smul, e1, e2]
    congr 1
    rw [show ((k : ℝ) + m + 1) / 2 = ((m : ℝ) + k + 1) / 2 by ring,
      show ((k : ℝ) + 3) / 2 = (3 + (k : ℝ)) / 2 by ring]
    ring
  · rw [cylFourier_real_smul, cylFourier_hermiteLaguerre_vec_even_kummerM hm hk hP p ξ,
      smul_smul, e1]
    congr 1
    ring

/-- **[BDeSS09b, §6.3.6 B)], p. 94**, `k` odd, `m ≥ 3`, with `H_{2p+1,k}(√2 x) = 2ᵖ p! √2 x
L_p^{m/2+k}(|x|²)`: `𝓕_cyl[H_{2p+1,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (k + m/2 + 1)_p
ξ P_k(ξ) ∑ᵤ C(p, u)(−2)ᵘ ₂F₂((2k + m + 2 + 2u)/2, (m + k)/2; (2k + m + 2)/2, (2 + k)/2; −|ξ|²/2)`
and the Kummer form `(−2)ᵖ √2 (k + m/2 + 1)_p ξ e^{−|ξ|²/2} P_k(ξ) ∑ᵤ C(p, u)
((m + k)/2)_u/(((2k + m + 2)/2)_u ((2 + k)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (2 + k)/2 + u; |ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_vec_odd_sqrt_two (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
          hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2) (((m : ℝ) + k) / 2)
            ((2 * (k : ℝ) + m + 2) / 2) ((2 + (k : ℝ)) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      ((-2) ^ p * √2 * (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) *
        Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((2 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((2 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have e1 : (k : ℝ) + (m : ℝ) / 2 + 1 = (2 * (k : ℝ) + m + 2) / 2 := by ring
  have e2 : (2 : ℝ) ^ ((p : ℝ) + 1 / 2) = √2 * 2 ^ p := by
    rw [← sqrt_two_mul_two_rpow, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · rw [cylFourier_real_smul, cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_odd hm hk hP p ξ,
      smul_smul, e1, e2]
    congr 1
    rw [show ((k : ℝ) + m) / 2 = ((m : ℝ) + k) / 2 by ring,
      show ((k : ℝ) + 2) / 2 = (2 + (k : ℝ)) / 2 by ring]
    ring
  · rw [cylFourier_real_smul, cylFourier_hermiteLaguerre_vec_odd_kummerM hm hk hP p ξ, smul_smul,
      e1]
    congr 1
    ring

/-! ## The spectra of `₁F₁(−p; ·; |x|²)` times the Gaussian -/

/-- `₁F₁(−p; m/2 + k; |x|²) e^{−|x|²/2} P(x) = (2ᵖ (m/2 + k)_p)⁻¹ H_{2p,k}(√2 x) P(x)
e^{−|x|²/2}`, `m ≥ 1`. -/
theorem kummerM_smul_gaussMonogenic (hm : 1 ≤ m) (k p : ℕ) (P : CliffordPolynomial m) :
    (fun x : E => kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k) (‖x‖ ^ 2) • gaussMonogenic P x) =
      fun x => (((2 ^ p * (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k))⁻¹ : ℝ) : ℂ) •
        gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k) (by positivity)).ne'
  funext x
  rw [gaussRadialMonogenic, hermiteLaguerre_eval_eq_kummerM (by
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
    show (m : ℝ) / 2 + k - 1 + 1 = (m : ℝ) / 2 + k by ring, Complex.coe_smul, smul_smul]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k) = A at hA ⊢
  field_simp

/-- `₁F₁(−p; m/2 + k + 1; |x|²) x e^{−|x|²/2} P(x) = (2ᵖ (m/2 + k + 1)_p)⁻¹
2ᵖ p! L_p^{m/2+k}(|x|²) x P(x) e^{−|x|²/2}`. -/
theorem kummerM_smul_gaussVecMonogenic (k p : ℕ) (P : CliffordPolynomial m) :
    (fun x : E => kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k + 1) (‖x‖ ^ 2) • gaussVecMonogenic P x) =
      fun x => (((2 ^ p * (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k + 1))⁻¹ : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x := by
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k + 1) (by positivity)).ne'
  funext x
  rw [gaussRadialVecMonogenic, hermiteLaguerre_eval_eq_kummerM (by
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]),
    Complex.coe_smul, smul_smul]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k + 1) = A at hA ⊢
  field_simp

/-- **[BDeSS09b, §6.3.5 A)], p. 92**, `k` even, `m ≥ 3`: `𝓕_cyl[₁F₁(−p; m/2 + k; |x|²) P_k(x)
e^{−|x|²/2}](ξ) = (−1)ᵖ P_k(ξ) e^{−|ξ|²/2} ∑ᵤ C(p, u) ((m − 1 + k)/2)_u/(((2k + m)/2)_u
((k + 1)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (k + 1)/2 + u; |ξ|²/2)`. -/
theorem cylFourier_kummerM_even (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k) (‖x‖ ^ 2) • gaussMonogenic P x) ξ =
      ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) - 1 + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 1) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k) (by positivity)).ne'
  rw [kummerM_smul_gaussMonogenic (by omega), cylFourier_real_smul,
    cylFourier_hermiteLaguerre_even_kummerM hm hk hP p ξ, smul_smul,
    show (2 * (k : ℝ) + m) / 2 = (m : ℝ) / 2 + k by ring, neg_pow]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k) = A at hA ⊢
  field_simp

/-- **[BDeSS09b, §6.3.5 B)], p. 93**, `k` odd, `m ≥ 3`: `𝓕_cyl[₁F₁(−p; m/2 + k; |x|²) P_k(x)
e^{−|x|²/2}](ξ) = (−1)^{p+1} P_k(ξ) e^{−|ξ|²/2} ∑ᵤ C(p, u) ((k + m)/2)_u/(((2k + m)/2)_u
((k + 2)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (k + 2 + 2u)/2; |ξ|²/2)`. -/
theorem cylFourier_kummerM_odd (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k) (‖x‖ ^ 2) • gaussMonogenic P x) ξ =
      ((-1) ^ (p + 1) * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((k : ℝ) + m) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 2) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2 + 2 * u) / 2) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k) (by positivity)).ne'
  rw [kummerM_smul_gaussMonogenic (by omega), cylFourier_real_smul,
    cylFourier_hermiteLaguerre_odd_kummerM hm hk hP p ξ, smul_smul,
    show (2 * (k : ℝ) + m) / 2 = (m : ℝ) / 2 + k by ring, neg_pow, pow_succ]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k) = A at hA ⊢
  field_simp
  ring

/-- **[BDeSS09b, §6.3.6 A)], p. 95**, `k` even, `m ≥ 3`: `𝓕_cyl[₁F₁(−p; m/2 + k + 1; |x|²) x
e^{−|x|²/2} P_k(x)](ξ) = (−1)ᵖ (k + m − 1)/(k + 1) ξ e^{−|ξ|²/2} P_k(ξ) ∑ᵤ C(p, u)
((m + k + 1)/2)_u/(((2k + m + 2)/2)_u ((3 + k)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (3 + k)/2 + u;
|ξ|²/2)`. -/
theorem cylFourier_kummerM_vec_even (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k + 1) (‖x‖ ^ 2) • gaussVecMonogenic P x) ξ =
      ((-1) ^ p * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k + 1) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((3 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((3 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k + 1) (by positivity)).ne'
  rw [kummerM_smul_gaussVecMonogenic, cylFourier_real_smul,
    cylFourier_hermiteLaguerre_vec_even_kummerM hm hk hP p ξ, smul_smul,
    show (2 * (k : ℝ) + m + 2) / 2 = (m : ℝ) / 2 + k + 1 by ring, neg_pow]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k + 1) = A at hA ⊢
  field_simp

/-- **[BDeSS09b, §6.3.6 B)], p. 95**, `k` odd, `m ≥ 3`: `𝓕_cyl[₁F₁(−p; m/2 + k + 1; |x|²) x
e^{−|x|²/2} P_k(x)](ξ) = (−1)ᵖ ξ e^{−|ξ|²/2} P_k(ξ) ∑ᵤ C(p, u) ((m + k)/2)_u/(((2k + m + 2)/2)_u
((2 + k)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (2 + k)/2 + u; |ξ|²/2)`. -/
theorem cylFourier_kummerM_vec_odd (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k + 1) (‖x‖ ^ 2) • gaussVecMonogenic P x) ξ =
      ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((2 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((2 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hA := (ascPochhammer_pos p ((m : ℝ) / 2 + k + 1) (by positivity)).ne'
  rw [kummerM_smul_gaussVecMonogenic, cylFourier_real_smul,
    cylFourier_hermiteLaguerre_vec_odd_kummerM hm hk hP p ξ, smul_smul,
    show (2 * (k : ℝ) + m + 2) / 2 = (m : ℝ) / 2 + k + 1 by ring, neg_pow]
  congr 1
  generalize (ascPochhammer ℝ p).eval ((m : ℝ) / 2 + k + 1) = A at hA ⊢
  field_simp

/-! ## The series of §6.3.5 -/

/-- **[BDeSS09b, (6.10)]**, p. 90, `k = 2j` even, the series after `ℓ' = ℓ − k/2`:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+k/2} √π Γ(m/2 + k + p) (−2)^{k/2}/(Γ((−k + 1)/2)
Γ((k + m − 1)/2) Γ(m/2 + k)) P_k(ξ) ∑_{ℓ'} (−2)^{ℓ'} (ℓ' + k/2)! Γ((2ℓ' + k + m − 1)/2)/((2ℓ' + k)! ℓ'!)
₂F₁(−p, (2ℓ' + 2k + m)/2; m/2 + k; 2) |ξ|^{2ℓ'}`. -/
theorem cylFourier_hermiteLaguerre_even_series_shift (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) * (-2) ^ j /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-2) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + k + m - 1) / 2) /
          (((2 * n + k)! : ℝ) * (n ! : ℝ)) *
          terminating2F1 p ((2 * (n : ℝ) + 2 * k + m) / 2) ((m : ℝ) / 2 + k) 2 * ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  subst hk
  rw [cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_series hm (even_two_mul j) hP p ξ,
    show 2 * j / 2 = j by omega]
  congr 1
  have h : ∀ n : ℕ, (-1 : ℝ) ^ (j + n) * 2 ^ (j + n) * ((j + n)! : ℝ) *
      Gamma ((2 * ((j + n : ℕ) : ℝ) + m - 1) / 2) /
      (((2 * (j + n))! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) + 2 - ((2 * j : ℕ) : ℝ)) / 2)) *
      terminating2F1 p ((((2 * j : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m) / 2)
        ((m : ℝ) / 2 + ((2 * j : ℕ) : ℝ)) 2 * ‖ξ‖ ^ (2 * n) =
      (-2) ^ j * ((-2) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + ((2 * j : ℕ) : ℝ) + m - 1) / 2) /
        (((2 * n + 2 * j)! : ℝ) * (n ! : ℝ)) *
        terminating2F1 p ((2 * (n : ℝ) + 2 * ((2 * j : ℕ) : ℝ) + m) / 2)
          ((m : ℝ) / 2 + ((2 * j : ℕ) : ℝ)) 2 * ‖ξ‖ ^ (2 * n)) := fun n => by
    rw [show (2 * ((j + n : ℕ) : ℝ) + 2 - ((2 * j : ℕ) : ℝ)) / 2 = (n : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, show 2 * (j + n) = 2 * n + 2 * j by ring,
      show (2 * ((j + n : ℕ) : ℝ) + m - 1) / 2 = (2 * (n : ℝ) + ((2 * j : ℕ) : ℝ) + m - 1) / 2 by
        push_cast; ring,
      show ((((2 * j : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m) / 2) =
        (2 * (n : ℝ) + 2 * ((2 * j : ℕ) : ℝ) + m) / 2 by push_cast; ring,
      show j + n = n + j by ring, pow_add, pow_add,
      show (-2 : ℝ) ^ j = (-1) ^ j * 2 ^ j by rw [← mul_pow]; norm_num,
      show (-2 : ℝ) ^ n = (-1) ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  rw [tsum_congr h, tsum_mul_left]
  ring

/-- **[BDeSS09b, §6.3.5 A)]**, p. 90, `k = 2j` even, (6.10) with the `₂F₁` written as a sum and
the sum and series exchanged: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+k/2} √π
Γ(m/2 + k + p) (−2)^{k/2}/(Γ((−k + 1)/2) Γ((k + m − 1)/2)) P_k(ξ) ∑_{u ≤ p} C(p, u)
(−2)ᵘ/Γ(m/2 + k + u) ∑_ℓ (−2)^ℓ (ℓ + k/2)! Γ((2ℓ + k + m − 1)/2) Γ((2ℓ + 2k + 2u + m)/2)/
((2ℓ + k)! ℓ! Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ}`. -/
theorem cylFourier_hermiteLaguerre_even_double_sum (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) * (-2) ^ j /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2)) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u / Gamma ((m : ℝ) / 2 + k + u) *
          ∑' n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m - 1) / 2) *
            Gamma ((2 * n + 2 * k + 2 * u + m) / 2) /
            (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
            ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (0 : ℝ) < (m : ℝ) / 2 + k := by positivity
  have hGc := (Gamma_pos_of_pos hc).ne'
  rw [cylFourier_hermiteLaguerre_even_series_shift hm hk hP p ξ]
  congr 1
  have hT : ∀ n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + k + m - 1) / 2) /
      (((2 * n + k)! : ℝ) * (n ! : ℝ)) *
      terminating2F1 p ((2 * (n : ℝ) + 2 * k + m) / 2) ((m : ℝ) / 2 + k) 2 * ‖ξ‖ ^ (2 * n) =
      ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u * Gamma ((m : ℝ) / 2 + k) /
        Gamma ((m : ℝ) / 2 + k + u) *
        ((-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m - 1) / 2) *
          Gamma ((2 * n + 2 * k + 2 * u + m) / 2) /
          (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
          ‖ξ‖ ^ (2 * n)) := fun n => by
    have hb : (0 : ℝ) < (2 * (n : ℝ) + 2 * k + m) / 2 := by positivity
    have hGb := (Gamma_pos_of_pos hb).ne'
    rw [terminating2F1_eq_sum_Gamma p hb hc, mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [show (2 * (n : ℝ) + 2 * k + m) / 2 + u = (2 * n + 2 * k + 2 * u + m) / 2 by ring,
      show (-2 : ℝ) ^ u = (-1) ^ u * 2 ^ u by rw [← mul_pow]; norm_num]
    field_simp
  have hS : ∀ u ∈ range (p + 1), Summable fun n : ℕ => (p.choose u : ℝ) * (-2) ^ u *
      Gamma ((m : ℝ) / 2 + k) / Gamma ((m : ℝ) / 2 + k + u) *
      ((-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m - 1) / 2) *
        Gamma ((2 * n + 2 * k + 2 * u + m) / 2) /
        (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) * ‖ξ‖ ^ (2 * n)) :=
    fun u _ => ((hasSum_cylSpectrum_even_closed (by omega) hk u ‖ξ‖).summable.mul_left _)
  rw [tsum_congr hT, Summable.tsum_finsetSum hS]
  simp_rw [tsum_mul_left]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  field_simp


/-! ## Proposition 6.4: the `k = 0` displays -/

/-- **[BDeSS09b, §6.3.5], p. 92**, `k = 0`, the Funk–Hecke step:
`𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ρη) = 2ᵖ p! A_{m−1}/(2π)^{m/2} ∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2}
r^{m−1} ∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} dt dr`, `m ≥ 2`. -/
theorem cylFourier_hermiteLaguerre_zero_funkHecke (hm : 2 ≤ m) (p : ℕ) {η : E} (hη : ‖η‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : E => ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
          ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) • cliffordC m 1 := by
  have h := cylFourier_gaussRadialMonogenic_hermiteLaguerre_funkHecke hm (⟨0, rfl⟩ : Even 0)
    (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m)) p hη hρ
  rw [gaussRadialMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one] at h
  simpa only [Nat.cast_zero, add_zero, zero_add, legendreSpace_zero_eval, mul_one] using h

end CliffordAnalysis
