/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselKernelCalculus
public import CliffordAnalysis.Transform.CylindricalFourierHermite
public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerIntegral
public import ClassicalAnalysis.SpecialFunctions.HankelLaguerre

/-!
# The Fourier–Bessel spectrum through the Funk–Hecke theorem

[BDeSS09, §5].  The generalized Clifford–Hermite functions `H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}
= 2ᵖ p! L_p^{m/2+k−1}(|x|²) e^{−|x|²/2} P_k(x)` (`gaussRadialMonogenic (hermiteLaguerre …)`) and the
displays of the paper's computation of their Fourier–Bessel transform:

* `fourierBessel_gaussRadialMonogenic_hermiteLaguerre` — the spectrum, read off
  `Transform/FourierBesselSpectrum.lean`;
* `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_eq_smul`,
  `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_besselJ`,
  `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_three` — **(9)**, the transform as an integral
  of the kernel in Bessel functions and then as three integrals, through
  `integral_fourierBesselKernelR_gaussRadialMonogenic` (the kernel `Φ_ν(s²) − Φ_{ν+1}(s²)/(m − 1)
  (⟨x, ξ⟩ + ξx)` split under the integral, each piece integrable) and the line `ℝξ` a null set
  (`ae_notMem_span_singleton`), off which `|x ∧ ξ| > 0`;
* `fourierBesselEigenBase_two_mul_eq`, `fourierBesselEigenBase_two_mul_add_one_eq` — the eigenvalue in
  the paper's constants, `k!(m−3)!/(k+m−3)! Γ((m−2+k)/2)/(Γ((m−2)/2) Γ(k/2+1))` for even `k` and
  `−k!(m−2)!/(k+m−2)! Γ(m/2+(k−1)/2)/(Γ(m/2) Γ((k+1)/2))` for odd `k`;
* `integral_laguerre_mul_besselGegenbauer` — the radial integral of (10), by (12) and (13);
* `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_funkHecke` — **(10)**;
  `rpow_mul_gegenbauer_zero_mul_besselJ` — "(11) becomes";
  `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_radial` — "(10) becomes";
  `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_closed` — the last display of p. 14;
* `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_funkHecke`,
  `fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_gegenbauer` — the two displays of p. 15.

Each display is proved by evaluating its right side, the `t`-integral by (12), the `r`-integral by
(13), and comparing with the spectrum.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `𝓕_bes[c f] = c 𝓕_bes[f]`, `c ∈ ℂ`. -/
theorem fourierBessel_const_smul (c : ℂ) (f : E → CliffordCoordVec m) (ξ : E) :
    fourierBessel m (fun x => c • f x) ξ = c • fourierBessel m f ξ := by
  simp only [fourierBessel, cliffordCoordMul_smul_right, integral_smul]
  rw [smul_comm]

/-- **The spectrum of `H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}`**:
`𝓕_bes[2ᵖ p! L_p^{m/2+k−1}(|x|²) e^{−|x|²/2} P_k(x)] = (−1)ᵖ μ_k 2ᵖ p! L_p^{m/2+k−1}(|ξ|²) e^{−|ξ|²/2} P_k(ξ)`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      ((fourierBesselEigenBase m k * (-1) ^ p : ℝ) : ℂ) •
        gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P ξ := by
  have hs : (√2 ^ k : ℝ) ≠ 0 := by positivity
  have hG : gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P =
      fun x => (((√2 ^ k : ℝ) : ℂ))⁻¹ • cliffordHermiteFunction m (2 * p) P x := funext fun x => by
    rw [cliffordHermiteFunction_two_mul_eq hP, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hs),
      one_smul]
  have h := fourierBesselC_cliffordHermiteFunction hm hP (2 * p)
  rw [fourierBesselEigen, fourierBesselSign_two_mul] at h
  have h2 := congrArg (fun g : cliffordSmoothFun m => g ξ) h
  simp only [fourierBesselC_apply, cliffordSmoothFun.smul_apply, toSmoothC_apply] at h2
  rw [hG, fourierBessel_const_smul, h2, smul_comm]

/-- **p. 14**, the constant of the spectrum for `k` even:
`μ_{2n} = (2n)!(m − 3)!/(2n + m − 3)! · Γ((m − 2)/2 + n)/(Γ((m − 2)/2) Γ(n + 1))`, `m ≥ 3`. -/
theorem fourierBesselEigenBase_two_mul_eq (hm : 3 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n) =
      (((2 * n) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * n + m - 3) ! : ℝ) *
        (Gamma (((m : ℝ) - 2) / 2 + n) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((n : ℝ) + 1))) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 3 := ⟨m - 3, by omega⟩
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hl : (0 : ℝ) < ((a + 3 : ℕ) - 2) / 2 := by push_cast; linarith
  have hn1 : (0 : ℝ) < ((a + 3 : ℕ) - 1) / 2 := by push_cast; linarith
  rw [fourierBesselEigenBase_even, show (n : ℝ) + ((a + 3 : ℕ) - 1) / 2 = ((a + 3 : ℕ) - 1) / 2 + n by ring,
    Gamma_add_nat_eq_ascPochhammer_mul hn1, Gamma_add_nat_eq_ascPochhammer_mul hl,
    Real.Gamma_nat_eq_factorial, show a + 3 - 3 = a by omega, show 2 * n + (a + 3) - 3 = a + 2 * n by omega]
  have hP := ascPochhammer_eval_nat_succ a (2 * n)
  rw [add_comm (2 * n) a] at hP
  rw [show ((a : ℝ) + 1) = 2 * (((a + 3 : ℕ) - 2) / 2) by push_cast; ring, ascPochhammer_eval_two_mul,
    show ((a + 3 : ℕ) - 2) / 2 + 1 / 2 = (((a + 3 : ℕ) : ℝ) - 1) / 2 by push_cast; ring] at hP
  have hf : ((a + 2 * n) ! : ℝ) = (a ! : ℝ) * (4 ^ n * (ascPochhammer ℝ n).eval ((((a + 3 : ℕ) : ℝ) - 2) / 2) *
      (ascPochhammer ℝ n).eval ((((a + 3 : ℕ) : ℝ) - 1) / 2)) := by
    rw [hP]; field_simp
  rw [hf]
  have h1 := (ascPochhammer_pos n _ hl).ne'
  have h2 := (ascPochhammer_pos n _ hn1).ne'
  have h3 := (Gamma_pos_of_pos hl).ne'
  have h4 := (Gamma_pos_of_pos hn1).ne'
  push_cast at *
  field_simp

/-- **p. 15**, the constant of the spectrum for `k` odd:
`μ_{2n+1} = −(2n + 1)!(m − 2)!/(2n + m − 1)! · Γ(m/2 + n)/(Γ(m/2) Γ(n + 1))`, `m ≥ 2`. -/
theorem fourierBesselEigenBase_two_mul_add_one_eq (hm : 2 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n + 1) =
      -((((2 * n + 1) ! * (m - 2) ! : ℕ) : ℝ) / ((2 * n + 1 + m - 2) ! : ℝ) *
        (Gamma ((m : ℝ) / 2 + n) / (Gamma ((m : ℝ) / 2) * Gamma ((n : ℝ) + 1)))) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm2 : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) / 2 := by push_cast; linarith
  have hn1 : (0 : ℝ) < ((a + 2 : ℕ) - 1) / 2 := by push_cast; linarith
  have hn2 : (0 : ℝ) < ((a + 2 : ℕ) - 1) / 2 + 1 := by linarith
  rw [fourierBesselEigenBase_odd, show (n : ℝ) + ((a + 2 : ℕ) - 1) / 2 + 1 =
      (((a + 2 : ℕ) - 1) / 2 + 1) + n by ring,
    Gamma_add_nat_eq_ascPochhammer_mul hn2, Gamma_add_one hn1.ne',
    Gamma_add_nat_eq_ascPochhammer_mul hm2, Real.Gamma_nat_eq_factorial,
    show a + 2 - 2 = a by omega, show 2 * n + 1 + (a + 2) - 2 = a + (2 * n + 1) by omega]
  have hP := ascPochhammer_eval_nat_succ a (2 * n + 1)
  rw [add_comm (2 * n + 1) a] at hP
  rw [show 2 * n + 1 = 1 + 2 * n by ring, ascPochhammer_eval_add, ascPochhammer_one, eval_X,
    show (a : ℝ) + 1 + ((1 : ℕ) : ℝ) = 2 * (((a + 2 : ℕ) : ℝ) / 2) by push_cast; ring,
    ascPochhammer_eval_two_mul] at hP
  rw [show 1 + 2 * n = 2 * n + 1 by ring] at hP
  have hf : ((a + (2 * n + 1)) ! : ℝ) = (a ! : ℝ) * (((a : ℝ) + 1) * (4 ^ n *
      (ascPochhammer ℝ n).eval (((a + 2 : ℕ) : ℝ) / 2) *
        (ascPochhammer ℝ n).eval (((a + 2 : ℕ) : ℝ) / 2 + 1 / 2))) := by
    rw [hP]; field_simp
  have e : ((a + 2 : ℕ) : ℝ) / 2 + 1 / 2 = (((a + 2 : ℕ) : ℝ) - 1) / 2 + 1 := by ring
  rw [e] at hf
  rw [hf]
  have h1 := (ascPochhammer_pos n _ hm2).ne'
  have h2 := (ascPochhammer_pos n _ hn2).ne'
  have h3 := (Gamma_pos_of_pos hm2).ne'
  have h4 := (Gamma_pos_of_pos hn1).ne'
  have ha1 : (a : ℝ) + 1 ≠ 0 := by linarith
  push_cast at *
  have e2 : ((a : ℝ) + 2 - 1) / 2 + 1 = 3 / 2 + (a : ℝ) * (1 / 2) := by ring
  rw [e2] at h2 ⊢
  field_simp
  ring_nf
  generalize (ascPochhammer ℝ n).eval (3 / 2 + (a : ℝ) * (1 / 2)) = Q at *
  have hE : (a : ℝ) * Q + Q = (a + 1) * Q := by ring
  rw [hE]
  field_simp
  ring

/-- The radial integral of (10) and of the display of p. 15: for `ν ≥ −1/2`, `ρ > 0`,
`∫₀^∞ L_p^α(r²) e^{−r²/2} r^N ∫_{−1}^{1} (rρ√(1 − t²))^{−ν} J_ν(rρ√(1 − t²)) (1 − t²)^ν
C_{2n}^{ν+1/2}(t) dt dr = (−1)ⁿ (2π)^{1/2} C_{2n}^{ν+1/2}(0) (−1)ᵖ ρ^{N−ν−1/2+…}…`, with
`α = ν + 1/2 + 2n` and `N = α + ν + 1/2`. -/
theorem integral_laguerre_mul_besselGegenbauer {ν : ℝ} (hν : -1 / 2 ≤ ν) (n p N : ℕ)
    (hN : (N : ℝ) = 2 * ν + 2 + 2 * n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre (ν + 1 / 2 + 2 * n) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ N * ∫ t in (-1 : ℝ)..1, (r * ρ * √(1 - t ^ 2)) ^ (-ν) *
          besselJ ν (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ ν *
            (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval t =
      (-1) ^ n * (2 * π) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval 0 *
        ((-1) ^ p * ρ ^ (2 * n) * Real.exp (-ρ ^ 2 / 2) *
          (generalizedLaguerre (ν + 1 / 2 + 2 * n) p).eval (ρ ^ 2)) := by
  set α := ν + 1 / 2 + 2 * n with hα
  have hα1 : -1 < α := by have := n.cast_nonneg (α := ℝ); linarith
  have hpt : ∀ r ∈ Ioi (0 : ℝ), (generalizedLaguerre α p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
      r ^ N * (∫ t in (-1 : ℝ)..1, (r * ρ * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval t) =
      ((-1) ^ n * (2 * π) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval 0 *
        ρ ^ (-ν - 1 / 2)) * (Real.exp (-r ^ 2 / 2) * r ^ (α + 1) *
          (generalizedLaguerre α p).eval (r ^ 2) * besselJ α (r * √(ρ ^ 2))) := by
    intro r hr
    have hr : 0 < r := hr
    have hb : 0 < r * ρ := mul_pos hr hρ
    rw [integral_rpow_mul_besselJ_mul_gegenbauer hν hb n, Real.sqrt_sq hρ.le]
    have h1 : (r * ρ) ^ (-ν) * (2 * π / (r * ρ)) ^ (1 / 2 : ℝ) * r ^ N =
        (2 * π) ^ (1 / 2 : ℝ) * ρ ^ (-ν - 1 / 2) * r ^ (α + 1) := by
      have e1 : (r * ρ) ^ (-ν) = r ^ (-ν) * ρ ^ (-ν) := mul_rpow hr.le hρ.le
      have e2 : (2 * π / (r * ρ)) ^ (1 / 2 : ℝ) =
          (2 * π) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)) := by
        rw [div_rpow (by positivity) hb.le, mul_rpow hr.le hρ.le, rpow_neg hr.le, rpow_neg hρ.le]
        field_simp
      have e3 : r ^ (-ν) * r ^ (-(1 / 2 : ℝ)) * r ^ N = r ^ (α + 1) := by
        rw [← rpow_natCast, ← rpow_add hr, ← rpow_add hr, hN]; congr 1; rw [hα]; ring
      rw [e1, e2, show -ν - 1 / 2 = -ν + -(1 / 2 : ℝ) by ring, rpow_add hρ, ← e3]
      ring
    linear_combination (norm := skip) ((-1) ^ n * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval 0 *
      besselJ α (r * ρ) * Real.exp (-r ^ 2 / 2) * (generalizedLaguerre α p).eval (r ^ 2)) * h1
    rw [hα]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ hα1 (by positivity) p]
  have hρα : (ρ ^ 2) ^ (α / 2) = ρ ^ α := by
    rw [← rpow_natCast, ← rpow_mul hρ.le]; congr 1; push_cast; ring
  rw [hρα]
  have hρk : ρ ^ (-ν - 1 / 2) * ρ ^ α = ρ ^ (2 * n) := by
    rw [← rpow_add hρ, hα, show -ν - 1 / 2 + (ν + 1 / 2 + 2 * n) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast]
  linear_combination ((-1) ^ n * (2 * π) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval 0 *
    (-1) ^ p * Real.exp (-ρ ^ 2 / 2) * (generalizedLaguerre α p).eval (ρ ^ 2)) * hρk

/-- `2^{(m−3)/2} Γ((m−1)/2) (2π)^{−m/2} A_{m−1} (2π)^{1/2} = 1`. -/
theorem two_rpow_mul_gamma_mul_fourierBesselConst_mul_cylSphereArea (hm : 2 ≤ m) :
    2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) * fourierBesselConst m * cylSphereArea m *
      (2 * π) ^ (1 / 2 : ℝ) = 1 := by
  have h := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hG := (Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by linarith)).ne'
  have h2 : cylSphereArea m * fourierBesselConst m * (√π * Gamma (((m : ℝ) - 1) / 2)) =
      2 ^ (1 - (m : ℝ) / 2) := by
    field_simp at h
    rw [show (2 - (m : ℝ)) / 2 = 1 - (m : ℝ) / 2 by ring] at h
    linear_combination h
  rw [mul_rpow (by norm_num) Real.pi_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have e : (2 : ℝ) ^ (((m : ℝ) - 3) / 2) * √2 * 2 ^ (1 - (m : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
    norm_num; ring_nf; simp
  linear_combination (2 ^ (((m : ℝ) - 3) / 2) * √2) * h2 + e

/-- `2ᵖ p! L_p^α(|ρη|²) e^{−|ρη|²/2} P(ρη)`. -/
theorem gaussRadialMonogenic_hermiteLaguerre_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    gaussRadialMonogenic (hermiteLaguerre α p) P (ρ • η) =
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre α p).eval (ρ ^ 2) * Real.exp (-ρ ^ 2 / 2) * ρ ^ k) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [gaussRadialMonogenic, gaussMonogenic,
    cliffordC_realize_smul ((mem_homogeneousMonogenicSubmodule P).1 hP).1, norm_smul, hη, mul_one,
    Real.norm_of_nonneg hρ.le, hermiteLaguerre, eval_mul, eval_C, smul_smul, smul_smul]

/-- **(10)**, `k` even, `m ≥ 3`, `ξ = ρη`: `𝓕_bes[H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2} · k!(m−3)!/(k+m−3)! A_{m−1} P_k(η)
∫₀^∞ L_p^{m/2+k−1}(r²) e^{−r²/2} r^{k+m−1} ∫_{−1}^{1} (rρ√(1−t²))^{(3−m)/2}
J_{(m−3)/2}(rρ√(1−t²)) (1−t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt dr`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_funkHecke (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) * fourierBesselConst m *
        (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) * cylSphereArea m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 3) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
                (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by obtain ⟨j, hj⟩ := hk; omega⟩
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hν : -1 / 2 ≤ ((m : ℝ) - 3) / 2 := by linarith
  have hR := integral_laguerre_mul_besselGegenbauer hν n p (2 * n + m - 1)
    (by rw [Nat.cast_sub (by omega)]; push_cast; ring) hρ
  rw [show ((m : ℝ) - 3) / 2 + 1 / 2 + 2 * n = (m : ℝ) / 2 + ((2 * n : ℕ) : ℝ) - 1 by push_cast; ring,
    show -(((m : ℝ) - 3) / 2) = (3 - (m : ℝ)) / 2 by ring,
    show ((m : ℝ) - 3) / 2 + 1 / 2 = ((m : ℝ) - 2) / 2 by ring] at hR
  rw [hR, fourierBessel_gaussRadialMonogenic_hermiteLaguerre (by omega) hP,
    gaussRadialMonogenic_hermiteLaguerre_smul hP _ p hη hρ, Complex.coe_smul, smul_smul]
  congr 1
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  rw [fourierBesselEigenBase_two_mul_eq hm, gegenbauerPolynomial_eval_zero_even_gamma hlam]
  have hc := two_rpow_mul_gamma_mul_fourierBesselConst_mul_cylSphereArea (m := m) (by omega)
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  set W := (((2 * n) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * n + m - 3) ! : ℝ) *
    (Gamma (((m : ℝ) - 2) / 2 + n) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((n : ℝ) + 1))) *
    (2 ^ p * (p ! : ℝ)) * (-1) ^ p * ρ ^ (2 * n) * Real.exp (-ρ ^ 2 / 2) *
    (generalizedLaguerre ((m : ℝ) / 2 + ((2 * n : ℕ) : ℝ) - 1) p).eval (ρ ^ 2) with hW
  linear_combination (-(W * ((-1) ^ n * (-1) ^ n))) * hc + (-W) * hsq
/-- **p. 15**, `k` odd, after the Gegenbauer recurrence: `𝓕_bes[H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}](ξ)
= −2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2} · k!(m−2)!/(k+m−2)! A_{m−1} ρ P_k(η)
∫₀^∞ L_p^{m/2+k−1}(r²) r^{k+m} e^{−r²/2} ∫_{−1}^{1} (rρ√(1−t²))^{(1−m)/2} J_{(m−1)/2}(rρ√(1−t²))
(1−t²)^{(m−1)/2} C_{k−1}^{m/2}(t) dt dr`, `m ≥ 2`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_gegenbauer (hm : 2 ≤ m) {k : ℕ}
    (hk : Odd k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (-(2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m * (((k ! * (m - 2) ! : ℕ) : ℝ) / ((k + m - 2) ! : ℝ)) * cylSphereArea m *
        ρ * ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
                (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨n, rfl⟩ := hk
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hν : -1 / 2 ≤ ((m : ℝ) - 1) / 2 := by linarith
  have hR := integral_laguerre_mul_besselGegenbauer hν n p (2 * n + 1 + m)
    (by push_cast; ring) hρ
  rw [show ((m : ℝ) - 1) / 2 + 1 / 2 + 2 * n = (m : ℝ) / 2 + ((2 * n + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
    show -(((m : ℝ) - 1) / 2) = (1 - (m : ℝ)) / 2 by ring,
    show ((m : ℝ) - 1) / 2 + 1 / 2 = (m : ℝ) / 2 by ring] at hR
  rw [show 2 * n + 1 - 1 = 2 * n by omega, hR, fourierBessel_gaussRadialMonogenic_hermiteLaguerre hm hP,
    gaussRadialMonogenic_hermiteLaguerre_smul hP _ p hη hρ, Complex.coe_smul, smul_smul]
  congr 1
  have hlam : (0 : ℝ) < (m : ℝ) / 2 := by linarith
  rw [fourierBesselEigenBase_two_mul_add_one_eq hm, gegenbauerPolynomial_eval_zero_even_gamma hlam]
  have hc := two_rpow_mul_gamma_mul_fourierBesselConst_mul_cylSphereArea (m := m) hm
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  set W := (((2 * n + 1) ! * (m - 2) ! : ℕ) : ℝ) / ((2 * n + 1 + m - 2) ! : ℝ) *
    (Gamma ((m : ℝ) / 2 + n) / (Gamma ((m : ℝ) / 2) * Gamma ((n : ℝ) + 1))) *
    (2 ^ p * (p ! : ℝ)) * (-1) ^ p * ρ ^ (2 * n + 1) * Real.exp (-ρ ^ 2 / 2) *
    (generalizedLaguerre ((m : ℝ) / 2 + ((2 * n + 1 : ℕ) : ℝ) - 1) p).eval (ρ ^ 2) with hW
  linear_combination (W * ((-1) ^ n * (-1) ^ n)) * hc + W * hsq

/-- **p. 15**, `k` odd, the Funk–Hecke step: `𝓕_bes[H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2} A_{m−1} ρ P_k(η) ∫₀^∞ L_p^{m/2+k−1}(r²) r^{k+m}
e^{−r²/2} ∫_{−1}^{1} (rρ√(1−t²))^{(1−m)/2} J_{(m−1)/2}(rρ√(1−t²)) (1−t²)^{(m−3)/2}
(P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`, `m ≥ 3`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_funkHecke (hm : 3 ≤ m) {k : ℕ}
    (hk : Odd k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m * cylSphereArea m * ρ *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
                ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_gegenbauer (by omega) hk hP p hη hρ]
  have hk1 : 1 ≤ k := hk.pos
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hin : ∀ r, ∫ t in (-1 : ℝ)..1, (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
      besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t) =
      -(((k ! * (m - 2) ! : ℕ) : ℝ) / ((k + m - 2) ! : ℝ)) * ∫ t in (-1 : ℝ)..1,
        (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t := fun r => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hw : (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (1 - t ^ 2) = (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) := by
      rw [show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 3) / 2 + 1 by ring,
        rpow_add' h0 (by linarith), rpow_one]
    rw [legendreSpace_succ_sub_mul hm hk1, ← hw]
    ring
  simp_rw [hin]
  congr 1
  simp_rw [show ∀ (A B : ℝ), A * (-(((k ! * (m - 2) ! : ℕ) : ℝ) / ((k + m - 2) ! : ℝ)) * B) =
    -(((k ! * (m - 2) ! : ℕ) : ℝ) / ((k + m - 2) ! : ℝ)) * (A * B) from fun A B => by ring]
  rw [integral_const_mul]
  ring

/-- **p. 13**, "(11) becomes", the second line: `(rρ)^{(3−m)/2} (−1)^{k/2} (2π/(rρ))^{1/2}
C_k^{(m−2)/2}(0) J_{(m−2)/2+k}(rρ) = √(2π) Γ((m−2+k)/2)/(Γ((m−2)/2) Γ(k/2 + 1)) (rρ)^{1−m/2}
J_{(m−2)/2+k}(rρ)`, `k` even, `m ≥ 3`, `b = rρ > 0`. -/
theorem rpow_mul_gegenbauer_zero_mul_besselJ (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {b : ℝ} (hb : 0 < b) :
    b ^ ((3 - (m : ℝ)) / 2) * ((-1) ^ (k / 2) * (2 * π / b) ^ (1 / 2 : ℝ) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 0 * besselJ (((m : ℝ) - 2) / 2 + k) b) =
      √(2 * π) * Gamma (((m : ℝ) - 2 + k) / 2) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((k : ℝ) / 2 + 1)) *
        b ^ (1 - (m : ℝ) / 2) * besselJ (((m : ℝ) - 2) / 2 + k) b := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by obtain ⟨j, hj⟩ := hk; omega⟩
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [gegenbauerPolynomial_eval_zero_even_gamma (by linarith), show 2 * n / 2 = n by omega,
    show ((m : ℝ) - 2 + ((2 * n : ℕ) : ℝ)) / 2 = ((m : ℝ) - 2) / 2 + n by push_cast; ring,
    show ((2 * n : ℕ) : ℝ) / 2 + 1 = (n : ℝ) + 1 by push_cast; ring, div_rpow (by positivity) hb.le,
    ← Real.sqrt_eq_rpow]
  have hs : b ^ ((3 - (m : ℝ)) / 2) / b ^ (1 / 2 : ℝ) = b ^ (1 - (m : ℝ) / 2) := by
    rw [← rpow_sub hb]; congr 1; ring
  rw [← hs]
  have := rpow_pos_of_pos hb (1 / 2 : ℝ)
  have := (Gamma_pos_of_pos (show (0 : ℝ) < ((m : ℝ) - 2) / 2 by linarith)).ne'
  have := (Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).ne'
  field_simp
  rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **p. 14**, "the Fourier–Bessel spectrum (10) becomes": `𝓕_bes[H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ p! k!(m−3)!/(k+m−3)! Γ((m−2+k)/2)/(Γ((m−2)/2) Γ(k/2+1)) ρ^{1−m/2−k} P_k(ξ)
∫₀^∞ r^{k+m/2} L_p^{m/2+k−1}(r²) e^{−r²/2} J_{(m−2)/2+k}(rρ) dr`, `k` even, `m ≥ 3`, `ρ = |ξ| > 0`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_radial (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {ξ : E} (hξ : ξ ≠ 0) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (p ! : ℝ) * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Gamma (((m : ℝ) - 2 + k) / 2) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((k : ℝ) / 2 + 1))) *
        ‖ξ‖ ^ (1 - (m : ℝ) / 2 - k) * ∫ r in Ioi (0 : ℝ), r ^ ((k : ℝ) + (m : ℝ) / 2) *
          (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
            besselJ (((m : ℝ) - 2) / 2 + k) (r * ‖ξ‖)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by obtain ⟨j, hj⟩ := hk; omega⟩
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set α := (m : ℝ) / 2 + ((2 * n : ℕ) : ℝ) - 1 with hα
  have hα1 : -1 < α := by have := n.cast_nonneg (α := ℝ); rw [hα]; push_cast; linarith
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (((2 * n : ℕ) : ℝ) + (m : ℝ) / 2) *
      (generalizedLaguerre α p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
        besselJ (((m : ℝ) - 2) / 2 + ((2 * n : ℕ) : ℝ)) (r * ‖ξ‖) =
      (-1) ^ p * (‖ξ‖ ^ 2) ^ (α / 2) * Real.exp (-(‖ξ‖ ^ 2) / 2) * (generalizedLaguerre α p).eval (‖ξ‖ ^ 2) := by
    rw [← integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ hα1 (by positivity) p,
      Real.sqrt_sq hρ.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show ((2 * n : ℕ) : ℝ) + (m : ℝ) / 2 = α + 1 by rw [hα]; ring,
      show ((m : ℝ) - 2) / 2 + ((2 * n : ℕ) : ℝ) = α by rw [hα]; ring]
    ring
  rw [hint, fourierBessel_gaussRadialMonogenic_hermiteLaguerre (by omega) hP, gaussRadialMonogenic,
    gaussMonogenic, hermiteLaguerre, eval_mul, eval_C, Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  have hρα : ‖ξ‖ ^ (1 - (m : ℝ) / 2 - ((2 * n : ℕ) : ℝ)) * (‖ξ‖ ^ 2) ^ (α / 2) = 1 := by
    rw [← rpow_natCast, ← rpow_mul hρ.le, ← rpow_add hρ, hα]
    norm_num; ring_nf; simp
  rw [fourierBesselEigenBase_two_mul_eq hm, show ((m : ℝ) - 2 + ((2 * n : ℕ) : ℝ)) / 2 =
      ((m : ℝ) - 2) / 2 + n by push_cast; ring,
    show ((2 * n : ℕ) : ℝ) / 2 + 1 = (n : ℝ) + 1 by push_cast; ring]
  linear_combination (-(2 ^ p * (p ! : ℝ) * ((((2 * n) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * n + m - 3) ! : ℝ)) *
    (Gamma (((m : ℝ) - 2) / 2 + n) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((n : ℝ) + 1))) * (-1) ^ p *
    Real.exp (-(‖ξ‖ ^ 2) / 2) * (generalizedLaguerre α p).eval (‖ξ‖ ^ 2))) * hρα

/-- **p. 14**, the first two lines of the last display: `𝓕_bes[H_{2p,k}(√2x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ p! k!(m−3)!/(k+m−3)! Γ((m−2+k)/2)/(Γ((m−2)/2) Γ(k/2+1)) P_k(ξ) (−1)ᵖ e^{−|ξ|²/2}
L_p^{(m−2+2k)/2}(|ξ|²) = (−1)ᵖ k!(m−3)!/(k+m−3)! Γ((m−2+k)/2)/(Γ((m−2)/2) Γ(k/2+1))
H_{2p,k}(√2ξ) P_k(ξ) e^{−|ξ|²/2}`, `k` even, `m ≥ 3`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_closed (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : E) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (p ! : ℝ) * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Gamma (((m : ℝ) - 2 + k) / 2) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((k : ℝ) / 2 + 1))) *
        ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) *
          (generalizedLaguerre (((m : ℝ) - 2 + 2 * k) / 2) p).eval (‖ξ‖ ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (((-1) ^ p * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Gamma (((m : ℝ) - 2 + k) / 2) / (Gamma (((m : ℝ) - 2) / 2) * Gamma ((k : ℝ) / 2 + 1))) : ℝ) :
          ℂ) • gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P ξ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by obtain ⟨j, hj⟩ := hk; omega⟩
  have hK : fourierBesselEigenBase m (2 * n) = (((2 * n) ! * (m - 3) ! : ℕ) : ℝ) /
      ((2 * n + m - 3) ! : ℝ) * (Gamma (((m : ℝ) - 2 + ((2 * n : ℕ) : ℝ)) / 2) /
        (Gamma (((m : ℝ) - 2) / 2) * Gamma (((2 * n : ℕ) : ℝ) / 2 + 1))) := by
    rw [fourierBesselEigenBase_two_mul_eq hm, show ((m : ℝ) - 2 + ((2 * n : ℕ) : ℝ)) / 2 =
      ((m : ℝ) - 2) / 2 + n by push_cast; ring,
      show ((2 * n : ℕ) : ℝ) / 2 + 1 = (n : ℝ) + 1 by push_cast; ring]
  rw [fourierBessel_gaussRadialMonogenic_hermiteLaguerre (by omega) hP, hK]
  refine ⟨?_, by congr 2; ring⟩
  rw [gaussRadialMonogenic, gaussMonogenic, hermiteLaguerre, eval_mul, eval_C, Complex.coe_smul,
    smul_smul, smul_smul, show ((m : ℝ) - 2 + 2 * ((2 * n : ℕ) : ℝ)) / 2 =
      (m : ℝ) / 2 + ((2 * n : ℕ) : ℝ) - 1 by ring]
  congr 1
  ring

/-! ## (9): the transform in three pieces -/

/-- **(9)**, the first line: `𝓕_bes[2ᵖ p! L_p^α(r²) e^{−r²/2} P(x)] = 2ᵖ p! 𝓕_bes[L_p^α(r²)
e^{−r²/2} P(x)]`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_eq_smul (P : CliffordPolynomial m)
    (α : ℝ) (p : ℕ) (ξ : E) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) ξ =
      ((2 ^ p * (p ! : ℝ) : ℝ) : ℂ) •
        fourierBessel m (gaussRadialMonogenic (generalizedLaguerre α p) P) ξ := by
  rw [← fourierBessel_const_smul]
  congr 1
  funext x
  rw [gaussRadialMonogenic, gaussRadialMonogenic, hermiteLaguerre, eval_mul, eval_C, mul_smul,
    Complex.coe_smul]

/-- `|x ∧ ρη|² = (|x| ρ √(1 − (⟨x, η⟩/|x|)²))²` for `ρ ≥ 0`, `|η| = 1`. -/
theorem wedgeNormSq_smul_unit (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    wedgeNormSq x (ρ • η) = (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2 := by
  rw [← wedgeNorm_smul_unit x hη hρ, wedgeNorm, Real.sq_sqrt (wedgeNormSq_nonneg _ _)]

/-- **The Fourier–Bessel kernel against a Clifford number**, `ξ = ρη`, `t = ⟨x, η⟩/|x|`,
`s = |x|ρ√(1 − t²)`: `J(x ∧ ξ) a = Φ_ν(s²) a − |x|ρ t Φ_{ν+1}(s²)/(m − 1) a
− Φ_{ν+1}(s²)/(m − 1) ξ (x a)`. -/
theorem fourierBesselKernelR_smul_mul (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : EuclideanCliffordAlgebra m) :
    fourierBesselKernelR x (ρ • η) * a =
      besselProfile (fourierBesselIndex m) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) • a -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * (besselProfile (fourierBesselIndex m + 1)
          ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1))) • a -
        (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) /
          ((m : ℝ) - 1)) • (euclideanVec (ρ • η) * (euclideanVec x * a)) := by
  rw [fourierBesselKernelR, wedgeNormSq_smul_unit x hη hρ, euclideanWedge_eq_neg_inner_sub,
    inner_smul_eq_norm_mul, Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_assoc, smul_sub, smul_neg,
    smul_smul]
  module

/-- **The three pieces of the integrand** `J(x ∧ ρη) q(|x|²) e^{−|x|²/2} P(x)`. -/
theorem cliffordMulC_fourierBesselKernelR_gaussRadialMonogenic (q : ℝ[X]) (P : CliffordPolynomial m)
    (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cliffordMulC (fourierBesselKernelR x (ρ • η)) (gaussRadialMonogenic q P x) =
      (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * besselProfile (fourierBesselIndex m)
          ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) -
        ρ • ((Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ * (⟪x, η⟫ / ‖x‖) *
          (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) /
            ((m : ℝ) - 1))))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) -
        cliffordMulC (euclideanVec (ρ • η))
          ((Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (besselProfile (fourierBesselIndex m + 1)
            ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1)))) •
            cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) := by
  rw [gaussRadialMonogenic, gaussMonogenic, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC,
    fourierBesselKernelR_smul_mul x hη hρ, map_sub, map_sub, map_smul, map_smul, map_smul,
    ← cliffordMulC_cliffordC (euclideanVec (ρ • η)), cliffordPolynomialRealize_polynomialPosition,
    ContinuousLinearMap.map_smul_of_tower]
  change _ = _ - _ - _ • cliffordMulC (euclideanVec (ρ • η))
    (cliffordC m (euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x)))
  simp only [smul_sub, smul_smul]
  module

/-- `s ↦ Φ_{ν+j}(s²)/(m − 1)^j` is continuous, `ν = (m − 3)/2`, `m ≥ 2`. -/
theorem continuous_besselProfile_fourierBesselIndex_sq (hm : 2 ≤ m) (j : ℕ) :
    Continuous fun s : ℝ => besselProfile (fourierBesselIndex m + j) (s ^ 2) / ((m : ℝ) - 1) ^ j :=
  ((contDiff_besselProfile (by linarith [fourierBesselIndex_ge hm, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    ).continuous.comp (continuous_pow 2)).div_const _

/-- `|Φ_{ν+j}(s²)/(m − 1)^j| ≤ 1`, `ν = (m − 3)/2`, `m ≥ 2`. -/
theorem abs_besselProfile_fourierBesselIndex_sq_le (hm : 2 ≤ m) (j : ℕ) (s : ℝ) :
    |besselProfile (fourierBesselIndex m + j) (s ^ 2) / ((m : ℝ) - 1) ^ j| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [abs_div, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < (m : ℝ) - 1) j)]
  exact div_le_one_of_le₀ ((abs_besselProfile_le_one (by linarith [fourierBesselIndex_ge hm,
    (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (sq_nonneg s)).trans (one_le_pow₀ h1)) (by positivity)

/-- The second piece `e^{−|x|²/2} q(|x|²) |x| t Φ_{ν+1}(s²)/(m − 1) P(x)` of the integrand is
integrable. -/
theorem integrable_exp_eval_mul_inner_besselProfile_smul (hm : 2 ≤ m) (q : ℝ[X])
    (P : CliffordPolynomial m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ *
      (⟪x, η⟫ / ‖x‖) * (besselProfile (fourierBesselIndex m + 1)
        ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  have hc1 := continuous_besselProfile_fourierBesselIndex_sq hm 1
  have hb1 := abs_besselProfile_fourierBesselIndex_sq_le hm 1
  simp only [Nat.cast_one, pow_one] at hc1 hb1
  refine (integrable_exp_eval_mul_wedgeNorm_smul hc1 hb1 q
    ((Function.hasTemperateGrowth_inner_left η).smul (hasTemperateGrowth_realizeC P)) hη
    hρ).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply']
  rw [smul_smul, norm_mul_inner_div_norm]
  congr 1
  ring

/-- **The integral in three pieces**: `∫ J(x ∧ ρη) q(|x|²) e^{−|x|²/2} P(x) dx
= ∫ e^{−|x|²/2} q(|x|²) Φ_ν(s²) P(x) dx − ρ ∫ e^{−|x|²/2} q(|x|²) |x| t Φ_{ν+1}(s²)/(m − 1) P(x) dx
− ξ ∫ e^{−|x|²/2} q(|x|²) Φ_{ν+1}(s²)/(m − 1) x P(x) dx`, `ξ = ρη`, `t = ⟨x, η⟩/|x|`,
`s = |x|ρ√(1 − t²)`. -/
theorem integral_fourierBesselKernelR_gaussRadialMonogenic (hm : 2 ≤ m) (q : ℝ[X])
    (P : CliffordPolynomial m) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x, cliffordMulC (fourierBesselKernelR x (ρ • η)) (gaussRadialMonogenic q P x) =
      (∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * besselProfile (fourierBesselIndex m)
          ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) -
        ρ • (∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ * (⟪x, η⟫ / ‖x‖) *
          (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) /
            ((m : ℝ) - 1))))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) -
        cliffordMulC (euclideanVec (ρ • η))
          (∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
            (besselProfile (fourierBesselIndex m + 1)
            ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1)))) •
            cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) := by
  have hc0 := continuous_besselProfile_fourierBesselIndex_sq hm 0
  have hb0 := abs_besselProfile_fourierBesselIndex_sq_le hm 0
  have hc1 := continuous_besselProfile_fourierBesselIndex_sq hm 1
  have hb1 := abs_besselProfile_fourierBesselIndex_sq_le hm 1
  simp only [Nat.cast_zero, add_zero, pow_zero, div_one, Nat.cast_one, pow_one] at hc0 hb0 hc1 hb1
  have h1 := integrable_exp_eval_mul_wedgeNorm_smul hc0 hb0 q (hasTemperateGrowth_realizeC P) hη hρ
  have h2 := integrable_exp_eval_mul_inner_besselProfile_smul hm q P hη hρ
  have h3 := integrable_exp_eval_mul_wedgeNorm_smul hc1 hb1 q
    (hasTemperateGrowth_realizeC (polynomialPosition P)) hη hρ
  simp only [cliffordMulC_fourierBesselKernelR_gaussRadialMonogenic q P _ hη hρ]
  refine (integral_sub ?_ ((cliffordMulC (euclideanVec (ρ • η))).integrable_comp h3)).trans ?_
  · exact h1.sub (h2.smul ρ)
  refine congrArg₂ (· - ·) ((integral_sub h1 (h2.smul ρ)).trans ?_)
    ((cliffordMulC _).integral_comp_comm h3)
  exact congrArg _ (integral_smul ρ _)

/-- The line `ℝη` is a null set, `m ≥ 2`. -/
theorem ae_notMem_span_singleton (hm : 2 ≤ m) (η : E) : ∀ᵐ x : E, x ∉ (ℝ ∙ η) := by
  have hne : (ℝ ∙ η) ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ (ℝ ∙ η) ≤ 1 := by
      simpa using finrank_span_le_card ({η} : Set E)
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume _ hne)

/-- Off the line `ℝη`, `x ≠ 0` and `s = |x|ρ√(1 − t²) > 0`, `ρ > 0`, `|η| = 1`. -/
theorem norm_mul_mul_sqrt_pos {x η : E} (hx : x ∉ (ℝ ∙ η)) (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2) := by
  rw [← wedgeNorm_smul_unit x hη hρ.le, wedgeNorm_eq_norm_mul_norm_sub, norm_smul, hη, mul_one,
    Real.norm_of_nonneg hρ.le]
  refine mul_pos hρ (norm_pos_iff.2 (sub_ne_zero.2 fun h => hx ?_))
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self η))

/-- `Φ_ν(s²) = Γ((m − 1)/2) 2^{(m−3)/2} s^{(3−m)/2} J_{(m−3)/2}(s)`, `ν = (m − 3)/2`, `s > 0`. -/
theorem besselProfile_fourierBesselIndex_sq {s : ℝ} (hs : 0 < s) :
    besselProfile (fourierBesselIndex m) (s ^ 2) = Gamma (((m : ℝ) - 1) / 2) *
      2 ^ (((m : ℝ) - 3) / 2) * s ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) s := by
  rw [besselProfile_eq_besselJ_sqrt _ (pow_pos hs 2), Real.sqrt_sq hs.le, fourierBesselIndex,
    show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
    show -(((m : ℝ) - 3) / 2) = (3 - (m : ℝ)) / 2 by ring]

/-- `Φ_{ν+1}(s²)/(m − 1) = Γ((m − 1)/2) 2^{(m−3)/2} s^{(1−m)/2} J_{(m−1)/2}(s)`, `ν = (m − 3)/2`,
`m ≥ 2`, `s > 0`. -/
theorem besselProfile_fourierBesselIndex_add_one_sq (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    besselProfile (fourierBesselIndex m + 1) (s ^ 2) / ((m : ℝ) - 1) = Gamma (((m : ℝ) - 1) / 2) *
      2 ^ (((m : ℝ) - 3) / 2) * s ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) s := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [besselProfile_eq_besselJ_sqrt _ (pow_pos hs 2), Real.sqrt_sq hs.le, fourierBesselIndex,
    show ((m : ℝ) - 3) / 2 + 1 + 1 = ((m : ℝ) - 1) / 2 + 1 by ring,
    show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
    show -(((m : ℝ) - 1) / 2) = (1 - (m : ℝ)) / 2 by ring,
    Real.Gamma_add_one (by linarith : ((m : ℝ) - 1) / 2 ≠ 0),
    show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 3) / 2 + 1 by ring, Real.rpow_add_one two_ne_zero,
    show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring]
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- `P(x) = |x|ᵏ P(ω)`, `ω = x/|x|`, for `P` homogeneous of degree `k` and `x ≠ 0`. -/
theorem cliffordC_realize_eq_norm_pow_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {x : E} (hx : x ≠ 0) :
    cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) =
      ‖x‖ ^ k • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) := by
  conv_lhs => rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x]
  exact cliffordC_realize_smul hP _ _

/-- `x P(x) = |x|^{k+1} ω P(ω)`, `ω = x/|x|`, for `P` homogeneous of degree `k` and `x ≠ 0`. -/
theorem cliffordC_realize_polynomialPosition_eq_norm_pow_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {x : E} (hx : x ≠ 0) :
    cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) =
      ‖x‖ ^ (k + 1) • cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
        cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) := by
  rw [cliffordPolynomialRealize_polynomialPosition]
  change cliffordC m (euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x)) = _
  conv_lhs => rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x]
  rw [euclideanVec_smul, WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    smul_mul_smul_comm, map_smul, pow_succ']

/-- The first integral of (9) in its Bessel form: `∫ e^{−r²/2} 2ᵖ p! L_p^α(r²) Φ_ν(s²) P(x) dx
= 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2) ∫ L_p^α(r²) e^{−r²/2} rᵏ s^{(3−m)/2} J_{(m−3)/2}(s) P(ω) dx`. -/
theorem integral_exp_hermiteLaguerre_mul_besselProfile_smul_eq (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * ((hermiteLaguerre α p).eval (‖x‖ ^ 2) *
        besselProfile (fourierBesselIndex m) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) •
      ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ k *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) := by
  have hae := (ae_notMem_span_singleton hm η).mono fun x hx =>
    And.intro (norm_mul_mul_sqrt_pos hx hη hρ)
      (show x ≠ 0 from fun h => hx (h ▸ Submodule.zero_mem _))
  rw [← integral_smul]
  refine integral_congr_ae (hae.mono fun x ⟨hs, hx⟩ => ?_)
  beta_reduce
  rw [besselProfile_fourierBesselIndex_sq (m := m) hs, cliffordC_realize_eq_norm_pow_smul hP hx,
    hermiteLaguerre, eval_mul, eval_C, smul_smul, smul_smul]
  congr 1
  ring

/-- The second integral of (9) in its Bessel form. -/
theorem integral_exp_hermiteLaguerre_mul_inner_besselProfile_smul_eq (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * ((hermiteLaguerre α p).eval (‖x‖ ^ 2) *
        (‖x‖ * (⟪x, η⟫ / ‖x‖) * (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) /
          ((m : ℝ) - 1))))) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) •
      ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) *
          ‖x‖ ^ (k + 1) * (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          (⟪x, η⟫ / ‖x‖) * besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) := by
  have hae := (ae_notMem_span_singleton hm η).mono fun x hx =>
    And.intro (norm_mul_mul_sqrt_pos hx hη hρ)
      (show x ≠ 0 from fun h => hx (h ▸ Submodule.zero_mem _))
  rw [← integral_smul]
  refine integral_congr_ae (hae.mono fun x ⟨hs, hx⟩ => ?_)
  beta_reduce
  rw [besselProfile_fourierBesselIndex_add_one_sq hm hs, cliffordC_realize_eq_norm_pow_smul hP hx,
    hermiteLaguerre, eval_mul, eval_C, smul_smul, smul_smul]
  congr 1
  ring

/-- The third integral of (9) in its Bessel form. -/
theorem integral_exp_hermiteLaguerre_mul_besselProfile_smul_position_eq (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * ((hermiteLaguerre α p).eval (‖x‖ ^ 2) *
        (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1)))) •
        cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) •
      ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
              cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) := by
  have hae := (ae_notMem_span_singleton hm η).mono fun x hx =>
    And.intro (norm_mul_mul_sqrt_pos hx hη hρ)
      (show x ≠ 0 from fun h => hx (h ▸ Submodule.zero_mem _))
  rw [← integral_smul]
  refine integral_congr_ae (hae.mono fun x ⟨hs, hx⟩ => ?_)
  beta_reduce
  rw [besselProfile_fourierBesselIndex_add_one_sq hm hs,
    cliffordC_realize_polynomialPosition_eq_norm_pow_smul hP hx, hermiteLaguerre, eval_mul, eval_C,
    smul_smul, smul_smul]
  congr 1
  ring

/-- **(9)**, `ξ = ρη`, `ρ > 0`, `|η| = 1`, `t = ⟨ω, η⟩`, `x = rω`:
`𝓕_bes[2ᵖ p! L_p^α(r²) e^{−r²/2} P(x)](ξ) = 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2}
(∫ L_p^α(r²) e^{−r²/2} rᵏ (rρ√(1 − t²))^{(3−m)/2} J_{(m−3)/2}(rρ√(1 − t²)) P(ω) dx
− ρ ∫ L_p^α(r²) e^{−r²/2} r^{k+1} (rρ√(1 − t²))^{(1−m)/2} t J_{(m−1)/2}(rρ√(1 − t²)) P(ω) dx
− ξ ∫ L_p^α(r²) e^{−r²/2} r^{k+1} (rρ√(1 − t²))^{(1−m)/2} J_{(m−1)/2}(rρ√(1 − t²)) ω P(ω) dx)`,
`P` homogeneous of degree `k`, `m ≥ 2`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_three (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m) •
      ((∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ k *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x)))) -
        ρ • (∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) *
          ‖x‖ ^ (k + 1) * (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          (⟪x, η⟫ / ‖x‖) * besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x)))) -
        cliffordMulC (euclideanVec (ρ • η)) (∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
              cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))))) := by
  simp only [fourierBessel, fourierBesselKernel, cliffordCoordMul_cliffordC_left]
  rw [integral_fourierBesselKernelR_gaussRadialMonogenic hm _ P hη hρ.le,
    show 2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
      fourierBesselConst m = fourierBesselConst m *
        (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) by ring,
    mul_smul]
  congr 1
  rw [smul_sub, smul_sub, smul_comm _ ρ, ← ContinuousLinearMap.map_smul_of_tower]
  rw [integral_exp_hermiteLaguerre_mul_besselProfile_smul_eq hm hP α p hη hρ,
    integral_exp_hermiteLaguerre_mul_inner_besselProfile_smul_eq hm hP α p hη hρ,
    integral_exp_hermiteLaguerre_mul_besselProfile_smul_position_eq hm hP α p hη hρ]

/-- Off the line `ℝξ`, `|x ∧ ξ| > 0`, `ξ ≠ 0`. -/
theorem wedgeNormSq_pos_of_notMem_span {x ξ : E} (hx : x ∉ (ℝ ∙ ξ)) (hξ : ξ ≠ 0) :
    0 < wedgeNormSq x ξ := by
  refine Real.sqrt_pos.1 ?_
  rw [← wedgeNorm, wedgeNorm_eq_norm_mul_norm_sub]
  refine mul_pos (norm_pos_iff.2 hξ) (norm_pos_iff.2 (sub_ne_zero.2 fun h => hx ?_))
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)

/-- **(9)**, the second line: `𝓕_bes[2ᵖ p! L_p^α(r²) e^{−r²/2} P(x)](ξ)
= 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2} ∫ (|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2}(|x ∧ ξ|)
+ (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|)) L_p^α(r²) e^{−r²/2} P(x) dx`, `ξ ≠ 0`, `m ≥ 2`. -/
theorem fourierBessel_gaussRadialMonogenic_hermiteLaguerre_besselJ (hm : 2 ≤ m)
    (P : CliffordPolynomial m) (α : ℝ) (p : ℕ) {ξ : E} (hξ : ξ ≠ 0) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) ξ =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m) •
      ∫ x : E, cliffordMulC (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
              euclideanWedge x ξ))
        (((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
  rw [fourierBessel, show 2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
      fourierBesselConst m = fourierBesselConst m *
        (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) by ring,
    mul_smul]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae ((ae_notMem_span_singleton hm ξ).mono fun x hx => ?_)
  beta_reduce
  rw [fourierBesselKernel_besselJ hm (wedgeNormSq_pos_of_notMem_span hx hξ),
    cliffordCoordMul_cliffordC_left, gaussRadialMonogenic, gaussMonogenic, hermiteLaguerre, eval_mul,
    eval_C, smul_smul, mul_smul, mul_smul, cliffordMulC_smul, cliffordMulC_smul,
    smul_apply, smul_apply, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, Complex.coe_smul, Complex.coe_smul]
  simp only [smul_smul]
  congr 1
  ring

/-! ## The vanishing integrals of (9) -/

/-- `(r, t) ↦ Φ_{ν+j}((rρ√(1 − t²))²)/(m − 1)^j` is continuous. -/
theorem continuous_besselProfile_fourierBesselIndex_polar (hm : 2 ≤ m) (j : ℕ) (ρ : ℝ) :
    Continuous fun y : ℝ × ℝ => besselProfile (fourierBesselIndex m + j)
      ((y.1 * ρ * √(1 - y.2 ^ 2)) ^ 2) / ((m : ℝ) - 1) ^ j :=
  (continuous_besselProfile_fourierBesselIndex_sq hm j).comp (by fun_prop)

/-- **`k` even, the second integral of (9) vanishes** (by the Funk–Hecke theorem in space and the
parity of `P_{k,m}`): `∫ e^{−|x|²/2} q(|x|²) |x| t Φ_{ν+1}(s²)/(m − 1) P(x) dx = 0`. -/
theorem integral_exp_eval_mul_inner_besselProfile_smul_eq_zero (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ * (⟪x, η⟫ / ‖x‖) *
      (besselProfile (fourierBesselIndex m + 1) ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) /
        ((m : ℝ) - 1))))) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) = 0 := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hc := continuous_besselProfile_fourierBesselIndex_polar hm 1 ρ
  simp only [Nat.cast_one, pow_one] at hc
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun r t => q.eval (r ^ 2) * (r * t *
      (besselProfile (fourierBesselIndex m + 1) ((r * ρ * √(1 - t ^ 2)) ^ 2) / ((m : ℝ) - 1))) :=
    ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    rw [hG]
    exact (q.continuous.comp (continuous_fst.pow 2)).mul ((continuous_fst.mul continuous_snd).mul hc)
  have hint : Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * G ‖x‖ (⟪x, η⟫ / ‖x‖)) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
    rw [hG]
    exact integrable_exp_eval_mul_inner_besselProfile_smul hm q P hη hρ
  have e := integral_gaussian_profile_smul_realize hm hPh hPm.polynomialHarmonic hGc hη hint
  subst hG
  beta_reduce at e
  rw [e]
  have z : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r * t * (besselProfile
      (fourierBesselIndex m + 1) ((r * ρ * √(1 - t ^ 2)) ^ 2) / ((m : ℝ) - 1))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.neg_one_pow, neg_sq]; ring
  simp only [z, mul_zero, integral_zero, zero_smul]

/-- **`k` even, the third integral of (9) vanishes**:
`∫ e^{−|x|²/2} q(|x|²) Φ_{ν+1}(s²)/(m − 1) x P(x) dx = 0`. -/
theorem integral_exp_eval_mul_besselProfile_smul_position_eq_zero (hm : 2 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (q : ℝ[X]) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (besselProfile (fourierBesselIndex m + 1)
      ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2) / ((m : ℝ) - 1)))) •
        cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) = 0 := by
  have hc := continuous_besselProfile_fourierBesselIndex_polar hm 1 ρ
  have hc1 := continuous_besselProfile_fourierBesselIndex_sq hm 1
  have hb1 := abs_besselProfile_fourierBesselIndex_sq_le hm 1
  simp only [Nat.cast_one, pow_one] at hc hc1 hb1
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun r t => q.eval (r ^ 2) *
      (besselProfile (fourierBesselIndex m + 1) ((r * ρ * √(1 - t ^ 2)) ^ 2) / ((m : ℝ) - 1)) :=
    ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    rw [hG]
    exact (q.continuous.comp (continuous_fst.pow 2)).mul hc
  have hint : Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * G ‖x‖ (⟪x, η⟫ / ‖x‖)) •
      cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) := by
    rw [hG]
    exact integrable_exp_eval_mul_wedgeNorm_smul hc1 hb1 q
      (hasTemperateGrowth_realizeC (polynomialPosition P)) hη hρ
  have e := integral_gaussian_profile_smul_realize hm
    (polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule P).1 hP).1)
    (polynomialHarmonic_polynomialPosition hP) hGc hη hint
  subst hG
  beta_reduce at e
  rw [e]
  have z : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (besselProfile (fourierBesselIndex m + 1)
      ((r * ρ * √(1 - t ^ 2)) ^ 2) / ((m : ℝ) - 1)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.add_one.neg_one_pow, neg_sq]; ring
  simp only [z, mul_zero, integral_zero, zero_smul]

/-- **`k` odd, the first integral of (9) vanishes**:
`∫ e^{−|x|²/2} q(|x|²) Φ_ν(s²) P(x) dx = 0`. -/
theorem integral_exp_eval_mul_besselProfile_smul_eq_zero (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * besselProfile (fourierBesselIndex m)
      ((‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) = 0 := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hc := continuous_besselProfile_fourierBesselIndex_polar hm 0 ρ
  have hc0 := continuous_besselProfile_fourierBesselIndex_sq hm 0
  have hb0 := abs_besselProfile_fourierBesselIndex_sq_le hm 0
  simp only [Nat.cast_zero, add_zero, pow_zero, div_one] at hc hc0 hb0
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun r t => q.eval (r ^ 2) *
      besselProfile (fourierBesselIndex m) ((r * ρ * √(1 - t ^ 2)) ^ 2) := ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    rw [hG]
    exact (q.continuous.comp (continuous_fst.pow 2)).mul hc
  have hint : Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * G ‖x‖ (⟪x, η⟫ / ‖x‖)) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
    rw [hG]
    exact integrable_exp_eval_mul_wedgeNorm_smul hc0 hb0 q (hasTemperateGrowth_realizeC P) hη hρ
  have e := integral_gaussian_profile_smul_realize hm hPh hPm.polynomialHarmonic hGc hη hint
  subst hG
  beta_reduce at e
  rw [e]
  have z : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * besselProfile (fourierBesselIndex m)
      ((r * ρ * √(1 - t ^ 2)) ^ 2) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.neg_one_pow, neg_sq]; ring
  simp only [z, mul_zero, integral_zero, zero_smul]

/-- `2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2) ≠ 0`, `m ≥ 2`. -/
theorem two_pow_mul_factorial_mul_rpow_mul_gamma_ne_zero (hm : 2 ≤ m) (p : ℕ) :
    (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2)) ≠ 0 := by
  have : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := Real.Gamma_pos_of_pos this
  positivity

/-- **`k` even, the second integral of (9) vanishes**, in its Bessel form. -/
theorem integral_laguerre_mul_besselJ_inner_smul_eq_zero (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) *
          ‖x‖ ^ (k + 1) * (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          (⟪x, η⟫ / ‖x‖) * besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  (smul_eq_zero.1 ((integral_exp_hermiteLaguerre_mul_inner_besselProfile_smul_eq hm
    ((mem_homogeneousMonogenicSubmodule P).1 hP).1 α p hη hρ).symm.trans
    (integral_exp_eval_mul_inner_besselProfile_smul_eq_zero hm hk hP _ hη hρ.le))).resolve_left
    (two_pow_mul_factorial_mul_rpow_mul_gamma_ne_zero hm p)

/-- **`k` even, the third integral of (9) vanishes**, in its Bessel form. -/
theorem integral_laguerre_mul_besselJ_smul_position_eq_zero (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
              cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  (smul_eq_zero.1 ((integral_exp_hermiteLaguerre_mul_besselProfile_smul_position_eq hm
    ((mem_homogeneousMonogenicSubmodule P).1 hP).1 α p hη hρ).symm.trans
    (integral_exp_eval_mul_besselProfile_smul_position_eq_zero hm hk hP _ hη hρ.le))).resolve_left
    (two_pow_mul_factorial_mul_rpow_mul_gamma_ne_zero hm p)

/-- **`k` odd, the first integral of (9) vanishes**, in its Bessel form. -/
theorem integral_laguerre_mul_besselJ_smul_eq_zero (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : E, ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ k *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  (smul_eq_zero.1 ((integral_exp_hermiteLaguerre_mul_besselProfile_smul_eq hm
    ((mem_homogeneousMonogenicSubmodule P).1 hP).1 α p hη hρ).symm.trans
    (integral_exp_eval_mul_besselProfile_smul_eq_zero hm hk hP _ hη hρ.le))).resolve_left
    (two_pow_mul_factorial_mul_rpow_mul_gamma_ne_zero hm p)

end CliffordAnalysis
