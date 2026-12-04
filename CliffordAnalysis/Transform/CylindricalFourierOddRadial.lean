/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierHermite

/-!
# The cylindrical Fourier spectrum of `H_{2p+1,0}(√2 x) e^{−|x|²/2}` and Proposition 6.5

[BDeSS09b, §6.3.6, pp. 94–95], the odd-degree counterpart of [BDeSS08, Remark 1]
(`cylFourier_hermiteLaguerre_zero`, `integral_generalizedLaguerre_mul_hyp1F2` in
`Transform/CylindricalFourierHermite.lean`).  With `k = 0`, `P = 1`, the basis function
`φ_{2p+1,0,1}` is, up to constants, `H_{2p+1,0}(√2 x) e^{−|x|²/2} = √2 · 2ᵖ p! L_p^{m/2}(|x|²)
e^{−|x|²/2} x`, the `√2` from `H_{2p+1,0}(√2 x) = 2ᵖ p! L_p^{m/2}(|x|²) √2 x` ([BDeSS08, (2)]).

* [GR, p. 426, formula 3 with `u = 1`]: for `ν > −1/2`, `μ > 0`,
  `∫₀¹ x^{2ν−1}(1 − x²)^{μ−1} sin(ax) dx = (a/2) Γ(μ)Γ(ν + 1/2)/Γ(μ + ν + 1/2)
  ₁F₂(ν + 1/2; 3/2, μ + ν + 1/2; −a²/4)` (`integral_rpow_mul_one_sub_sq_rpow_mul_sin`), and the
  form in which the Funk–Hecke integral uses it,
  `∫_{−1}^{1} sinc(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 3/2, β + 3/2; −a²/4)`
  (`integral_sinc_mul_sqrt_one_sub_sq_mul_rpow`).  Both are Clifford-free, in
  `ClassicalAnalysis/SpecialFunctions/CylindricalSpectrumIntegrals` with the `cos` formula of
  [GR, p. 427].
* the display of p. 94: `𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p+1/2−m/2} p! (m − 1)/Γ((m+2)/2)
  ξ ∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} ₁F₂((m+1)/2; 3/2, (m+2)/2; −r²|ξ|²/4) dr`
  (`cylFourier_hermiteLaguerre_vec_zero_sqrt_two`; without the `√2`,
  `cylFourier_hermiteLaguerre_vec_zero`);
* (6.14) at `k = 0`: `𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (m − 1) Γ(m/2 + p + 1)/
  Γ(m/2 + 1) ξ ∑ᵤ C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`
  (`cylFourier_hermiteLaguerre_vec_zero_closed_sqrt_two`, `cylFourier_hermiteLaguerre_vec_zero_closed`);
* **Proposition 6.5**, the integral formula the two give:
  `∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} ₁F₂((m+1)/2; 3/2, (m+2)/2; −r²|ξ|²/4) dr
  = 2^{m/2} Γ(m/2 + p + 1)/p! ∑ᵤ C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`
  (`integral_generalizedLaguerre_mul_hyp1F2_odd`), `m ≥ 3`; at `ξ = 0`, where the vector factor `ξ`
  of the two expressions vanishes, it is the radial moment `∫₀^∞ e^{−r²/2} r^{m+1} L_p^{m/2}(r²) dr`
  (`ClassicalAnalysis.integral_generalizedLaguerre_mul_exp_mul_pow_odd`).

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

/-! ## The spectrum of `H_{2p+1,0}(√2 x) e^{−|x|²/2}` -/

/-- `P_{1,m}(t) = t`. -/
theorem legendreSpace_one_eval (m : ℕ) (t : ℝ) : (legendreSpace m 1).eval t = t := by
  unfold legendreSpace
  split_ifs with h
  · simp
  · have h2 : (m : ℝ) - 2 ≠ 0 := by
      intro h'
      exact h (by exact_mod_cast (by linarith : (m : ℝ) = 2))
    simp only [gegenbauerPolynomial_one, eval_mul, eval_C, eval_X, mul_one]
    field_simp

/-- `q(|x|²) e^{−|x|²/2} x` as `gaussRadialVecMonogenic` of the constant `1`. -/
theorem gaussRadialVecMonogenic_ofClifford_one (q : ℝ[X]) :
    gaussRadialVecMonogenic q (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      fun x : E => (q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x) := by
  funext x
  rw [gaussRadialVecMonogenic, gaussVecMonogenic, cliffordPolynomialRealize_ofClifford_one,
    mul_one, smul_smul]

/-- `A_{m−1} (2π)^{−m/2} √π Γ((m + 1)/2) = (m − 1) 2^{−m/2}`. -/
theorem cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi_odd (hm : 2 ≤ m) :
    cylSphereArea m * fourierBesselConst m * (√π * Gamma (((m : ℝ) + 1) / 2)) =
      ((m : ℝ) - 1) * 2 ^ (-((m : ℝ) / 2)) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi hm
  have hG1 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) - 1) / 2)).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < (m : ℝ) / 2)).ne'
  have hΓ : Gamma (((m : ℝ) + 1) / 2) = ((m : ℝ) - 1) / 2 * Gamma (((m : ℝ) - 1) / 2) := by
    rw [show ((m : ℝ) + 1) / 2 = ((m : ℝ) - 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith : ((m : ℝ) - 1) / 2 ≠ 0)]
  have h2 : (2 : ℝ) ^ (1 - (m : ℝ) / 2) = 2 * 2 ^ (-((m : ℝ) / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [h2, mul_div_assoc', div_eq_div_iff hG2 hG2] at hC
  have hC' := mul_right_cancel₀ hG2 hC
  rw [hΓ]
  linear_combination (((m : ℝ) - 1) / 2) * hC'

/-- **[BDeSS09b, §6.3.6], p. 94**, the Funk–Hecke step with [GR, p. 426], `m ≥ 2`:
`𝓕_cyl[2ᵖ p! L_p^{m/2}(|x|²) e^{−|x|²/2} x](ξ) = 2^{p−m/2} p! (m − 1)/Γ((m + 2)/2) ξ
∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} ₁F₂((m + 1)/2; 3/2, (m + 2)/2; −r²|ξ|²/4) dr`. -/
theorem cylFourier_hermiteLaguerre_vec_zero (hm : 2 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => ((hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (2 ^ ((p : ℝ) - (m : ℝ) / 2) * (p ! : ℝ) * ((m : ℝ) - 1) / Gamma (((m : ℝ) + 2) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
          hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m (euclideanVec ξ) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [← gaussRadialVecMonogenic_ofClifford_one,
    cylFourier_gaussRadialVecMonogenic_even_funkHecke hm (⟨0, rfl⟩ : Even 0)
      ofClifford_one_mem_homogeneousMonogenicSubmodule _ hη hρ,
    cliffordPolynomialRealize_ofClifford_one, mul_one, norm_smul, Real.norm_of_nonneg hρ, hη,
    mul_one, euclideanVec_smul, map_smul, smul_smul]
  congr 1
  have ht : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m 0).eval t - t * (legendreSpace m (0 + 1)).eval t) =
      √π * Gamma (((m : ℝ) + 1) / 2) / Gamma (((m : ℝ) + 2) / 2) *
        hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ρ ^ 2) / 4) := fun r => by
    have hβ : -1 < ((m : ℝ) - 3) / 2 := by linarith
    have h1 := integral_sinc_mul_sqrt_one_sub_sq_mul_rpow (β := ((m : ℝ) - 1) / 2)
      (by linarith) (r * ρ)
    rw [show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
      show ((m : ℝ) - 1) / 2 + 3 / 2 = ((m : ℝ) + 2) / 2 by ring, mul_pow] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [legendreSpace_zero_eval, zero_add, legendreSpace_one_eval]
    rw [show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 3) / 2 + ((1 : ℕ) : ℝ) by push_cast; ring,
      ← rpow_mul_pow_eq_rpow_add_of_nonneg h0 hβ]
    ring
  simp only [ht, hermiteLaguerre, eval_mul, eval_C]
  set K := √π * Gamma (((m : ℝ) + 1) / 2) / Gamma (((m : ℝ) + 2) / 2)
  have hI : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (0 + 1 + m) *
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2)) *
      (K * hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ρ ^ 2) / 4)) =
      (2 ^ p * (p ! : ℝ) * K) *
        ((generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
          r ^ (m + 1) * hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2)
            (-(r ^ 2 * ρ ^ 2) / 4)) := fun r => by
    rw [show 0 + 1 + m = m + 1 by omega]; ring
  simp only [hI, integral_const_mul]
  have hC := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi_odd hm
  have h2 : (2 : ℝ) ^ ((p : ℝ) - (m : ℝ) / 2) = 2 ^ p * 2 ^ (-((m : ℝ) / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast]
  rw [h2]
  simp only [K, mul_div_assoc']
  linear_combination (ρ * 2 ^ p * (p ! : ℝ) / Gamma (((m : ℝ) + 2) / 2) * ∫ r in Ioi (0 : ℝ),
    (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
      hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ρ ^ 2) / 4)) * hC

/-- **[BDeSS09b, (6.14)] at `k = 0`**, p. 94, without the factor `√2` (from
`cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even`), `m ≥ 3`:
`𝓕_cyl[2ᵖ p! L_p^{m/2}(|x|²) e^{−|x|²/2} x](ξ) = (m − 1) 2ᵖ Γ((m + 2)/2 + p)/Γ((m + 2)/2) ξ
∑ᵤ C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_vec_zero_closed (hm : 3 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => ((hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (((m : ℝ) - 1) * 2 ^ p * Gamma (((m : ℝ) + 2) / 2 + p) / Gamma (((m : ℝ) + 2) / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
          hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2) (3 / 2)
            (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) := by
  have h := cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even hm (⟨0, rfl⟩ : Even 0)
    ofClifford_one_mem_homogeneousMonogenicSubmodule p ξ
  rw [gaussRadialVecMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one,
    mul_one] at h
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_add, div_one] at h
  rw [h]
  congr 1
  rw [Gamma_add_nat_eq_ascPochhammer_mul (by positivity : (0 : ℝ) < ((m : ℝ) + 2) / 2),
    mul_div_assoc, mul_div_cancel_right₀ _ (Gamma_pos_of_pos
      (by positivity : (0 : ℝ) < ((m : ℝ) + 2) / 2)).ne']
  ring

/-- `√2 q e x = (√2 : ℂ) • (q e x)`: the factor `√2` of `H_{2p+1,0}(√2 x)`. -/
theorem sqrt_two_mul_smul_euclideanVec (q : ℝ[X]) :
    (fun x : E => (√2 * q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec x)) =
      fun x : E => ((√2 : ℝ) : ℂ) • ((q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec x)) := by
  funext x
  rw [Complex.coe_smul, smul_smul, mul_assoc]

/-- **[BDeSS09b, §6.3.6], p. 94**, the display before Proposition 6.5, `m ≥ 2`: with
`H_{2p+1,0}(√2 x) = √2 · 2ᵖ p! L_p^{m/2}(|x|²) x`,
`𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p+1/2−m/2} p! (m − 1)/Γ((m + 2)/2) ξ
∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} ₁F₂((m + 1)/2; 3/2, (m + 2)/2; −r²|ξ|²/4) dr`. -/
theorem cylFourier_hermiteLaguerre_vec_zero_sqrt_two (hm : 2 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => (√2 * (hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (2 ^ ((p : ℝ) + 1 / 2 - (m : ℝ) / 2) * (p ! : ℝ) * ((m : ℝ) - 1) /
          Gamma (((m : ℝ) + 2) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
          hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m (euclideanVec ξ) := by
  rw [sqrt_two_mul_smul_euclideanVec, cylFourier_smul_left, cylFourier_hermiteLaguerre_vec_zero hm,
    Complex.coe_smul, smul_smul, show (p : ℝ) + 1 / 2 - (m : ℝ) / 2 = (p : ℝ) - (m : ℝ) / 2 + 1 / 2
      by ring, ← sqrt_two_mul_two_rpow]
  congr 1
  ring

/-- **[BDeSS09b, (6.14)] at `k = 0`**, p. 94, `m ≥ 3`:
`𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (m − 1) Γ(m/2 + p + 1)/Γ(m/2 + 1) ξ
∑ᵤ C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`, with
`Γ(m/2 + p + 1) = Γ((m + 2)/2 + p)`. -/
theorem cylFourier_hermiteLaguerre_vec_zero_closed_sqrt_two (hm : 3 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => (√2 * (hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * ((m : ℝ) - 1) * Gamma (((m : ℝ) + 2) / 2 + p) /
          Gamma (((m : ℝ) + 2) / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
          hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2) (3 / 2)
            (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) := by
  rw [sqrt_two_mul_smul_euclideanVec, cylFourier_smul_left,
    cylFourier_hermiteLaguerre_vec_zero_closed hm, Complex.coe_smul, smul_smul,
    ← sqrt_two_mul_two_rpow, Real.rpow_natCast]
  congr 1
  ring

/-- **[BDeSS09b, Proposition 6.5]**, p. 95, the integral formula given by the two expressions of
`𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}]`, `m ≥ 3`:
`∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} ₁F₂((m + 1)/2; 3/2, (m + 2)/2; −r²|ξ|²/4) dr
= 2^{m/2} Γ(m/2 + p + 1)/p! ∑ᵤ C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`,
with `Γ(m/2 + p + 1) = Γ((m + 2)/2 + p)`. -/
theorem integral_generalizedLaguerre_mul_hyp1F2_odd (hm : 3 ≤ m) (p : ℕ) (ξ : E) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
        hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4) =
      2 ^ ((m : ℝ) / 2) * Gamma (((m : ℝ) + 2) / 2 + p) / (p ! : ℝ) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2)
          (((m : ℝ) + 2) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2) := by
  have hb : (0 : ℝ) < 3 / 2 := by norm_num
  have hd : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h1 : ∀ a : ℝ, hyp1F2 a (3 / 2) (((m : ℝ) + 2) / 2) 0 = 1 := fun a => hyp1F2_zero a hb hd
    have h2 : ∀ a b : ℝ, hyp2F2 a b (((m : ℝ) + 2) / 2) (3 / 2) 0 = 1 := fun a b =>
      hyp2F2_zero a b hd hb
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, zero_div, h1, h2, mul_one]
    rw [sum_choose_mul_neg_two_pow, integral_generalizedLaguerre_mul_exp_mul_pow_odd]
  have h1 := cylFourier_hermiteLaguerre_vec_zero (by omega) p ξ
  rw [cylFourier_hermiteLaguerre_vec_zero_closed hm p ξ] at h1
  have hne : cliffordC m (euclideanVec ξ) ≠ 0 := by
    intro h
    have h0 : euclideanVec ξ = 0 := cliffordC_injective (h.trans (map_zero _).symm)
    have h3 := euclideanVec_mul_self ξ
    rw [h0, mul_zero, eq_comm, map_eq_zero_iff _ (algebraMap ℝ _).injective, neg_eq_zero,
      pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h3
    exact hξ h3
  have h2 := smul_left_injective ℝ hne h1
  have hG := (Gamma_pos_of_pos hd).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp : (p ! : ℝ) ≠ 0 := by positivity
  have hX : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
  have e : (2 : ℝ) ^ ((p : ℝ) - (m : ℝ) / 2) = 2 ^ p / 2 ^ ((m : ℝ) / 2) := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast]
  rw [e] at h2
  set I := ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
    Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
    hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)
  set S := ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
    hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2) (3 / 2)
      (-‖ξ‖ ^ 2 / 2)
  set G := Gamma (((m : ℝ) + 2) / 2 + p)
  set X := (2 : ℝ) ^ ((m : ℝ) / 2)
  field_simp at h2
  field_simp
  linear_combination -h2

end CliffordAnalysis
