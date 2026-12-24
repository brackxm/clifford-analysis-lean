/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerMomentUniqueness
public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerSeries
public import ClassicalAnalysis.SpecialFunctions.GegenbauerExponentialIntegral

/-!
# The Gegenbauer expansion of the plane wave

Clifford-free.  [DBDS11, §1, F4], [Watson, §11.5]: for `λ > 0`, `z > 0` and `|w| ≤ 1`,

`e^{−izw} = 2^λ Γ(λ) ∑_k (k + λ) (−i)^k z^{−λ} J_{k+λ}(z) C_k^λ(w)`
(`hasSum_cexp_neg_mul_gegenbauer`).

Both sides have the same Gegenbauer moments, Gegenbauer's integral
`∫ e^{−izw} (1 − w²)^{λ−1/2} C_k^λ(w) dw = π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) z^{−λ} J_{k+λ}(z) (−i)^k`
(`integral_cexp_neg_mul_gegenbauer`) against orthogonality and the norms; the real and the imaginary
parts are identified separately by the moment uniqueness of
`ClassicalAnalysis/SpecialFunctions/GegenbauerMomentUniqueness.lean`
(`hasSum_of_integral_mul_gegenbauer`, for any real phases `|ε_k| ≤ 1`).

## Main results

* `hasSum_of_integral_mul_gegenbauer` — a function with the moments
  `π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) z^{−λ} J_{k+λ}(z) ε_k` is `2^λ Γ(λ) ∑ (k + λ) ε_k z^{−λ} J_{k+λ}(z)
  C_k^λ(w)` on `[−1, 1]`.
* `hasSum_cexp_neg_mul_gegenbauer` — **the plane wave expansion**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Topology
open scoped Nat

namespace ClassicalAnalysis

/-- **Identification by moments**: for `λ > 0`, `z > 0` and real phases `|ε_k| ≤ 1`, a function
continuous on `[−1, 1]` whose Gegenbauer moments are
`π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) z^{−λ} J_{k+λ}(z) ε_k` is the Gegenbauer–Bessel series
`2^λ Γ(λ) ∑ (k + λ) ε_k z^{−λ} J_{k+λ}(z) C_k^λ(w)` on `[−1, 1]`. -/
theorem hasSum_of_integral_mul_gegenbauer {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z)
    {ε : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hmom : ∀ k : ℕ, ∫ t in (-1 : ℝ)..1, f t * ((1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t) = π * 2 ^ (1 - lam) * Gamma (k + 2 * lam) /
        ((k ! : ℝ) * Gamma lam) * z ^ (-lam) * besselJ (k + lam) z * ε k)
    {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => 2 ^ lam * Gamma lam * ((k : ℝ) + lam) * ε k *
      besselGegenbauerTerm lam k w z) (f w) := by
  have hG := Gamma_pos_of_pos hlam
  have hu : 0 < (2 : ℝ) ^ lam := rpow_pos_of_pos two_pos lam
  set B := 3 + 4 * |lam|
  set t : ℕ → ℝ → ℝ := fun k v => 2 ^ lam * Gamma lam * ((k : ℝ) + lam) * ε k *
    besselGegenbauerTerm lam k v z with ht
  set K := 2 ^ lam * Gamma lam * (1 + lam) * z ^ (-lam)
  have hb : ∀ k, ∀ v ∈ Icc (-1 : ℝ) 1, |t k v| ≤ K * (2 * B) ^ k * |besselJ (k + lam) z| := by
    intro k v hv
    have hC := abs_gegenbauerPolynomial_eval_le_pow lam (abs_le.2 hv) k
    have hk : (k : ℝ) + lam ≤ (1 + lam) * 2 ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast this
      have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    simp only [ht, besselGegenbauerTerm, abs_mul, abs_of_pos hu, abs_of_pos hG,
      abs_of_pos (by positivity : (0 : ℝ) < k + lam), abs_of_pos (rpow_pos_of_pos hz _)]
    calc 2 ^ lam * Gamma lam * ((k : ℝ) + lam) * |ε k| *
          (z ^ (-lam) * |besselJ (k + lam) z| * |(gegenbauerPolynomial lam k).eval v|)
        ≤ 2 ^ lam * Gamma lam * ((1 + lam) * 2 ^ k) * 1 *
          (z ^ (-lam) * |besselJ (k + lam) z| * B ^ k) := by gcongr; exact hε k
      _ = _ := by rw [mul_pow]; ring
  have hMs : Summable fun k : ℕ => K * (2 * B) ^ k * |besselJ (k + lam) z| :=
    summable_mul_pow_mul_abs_besselJ hlam.le hz K (by positivity)
  have hsum : ∀ v ∈ Icc (-1 : ℝ) 1, Summable fun k => t k v := fun v hv =>
    Summable.of_norm_bounded hMs fun k => by rw [Real.norm_eq_abs]; exact hb k v hv
  have hcont : ∀ k, ContinuousOn (t k) (Icc (-1) 1) := fun k => by
    simp only [ht, besselGegenbauerTerm]; exact (by fun_prop : Continuous _).continuousOn
  have hS : ContinuousOn (fun v => ∑' k, t k v) (Icc (-1) 1) :=
    continuousOn_tsum hcont hMs fun k v hv => by rw [Real.norm_eq_abs]; exact hb k v hv
  have hW : IntervalIntegrable (fun v : ℝ => (1 - v ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_gegenbauerWeight (by linarith)
  have hzero := eq_zero_of_forall_integral_mul_gegenbauer_eq_zero (μ := lam) (by linarith)
    hlam.ne' (hf.sub hS) (fun j => ?_) w hw
  · simp only [Pi.sub_apply, sub_eq_zero] at hzero
    rw [hzero]; exact (hsum w hw).hasSum
  have hGj : IntervalIntegrable (fun v => (1 - v ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam j).eval v) volume (-1) 1 :=
    intervalIntegrable_gegenbauerIntegrand (by linarith) _
  have hi1 : IntervalIntegrable (fun v => f v * ((1 - v ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam j).eval v)) volume (-1) 1 :=
    hGj.continuousOn_mul (by rw [uIcc_of_le (by norm_num)]; exact hf)
  have hi2 : IntervalIntegrable (fun v => (∑' k, t k v) * ((1 - v ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam j).eval v)) volume (-1) 1 :=
    hGj.continuousOn_mul (by rw [uIcc_of_le (by norm_num)]; exact hS)
  have e : ∀ v, (f - fun v => ∑' k, t k v) v * (gegenbauerPolynomial lam j).eval v *
      (1 - v ^ 2) ^ (lam - 1 / 2) = f v * ((1 - v ^ 2) ^ (lam - 1 / 2) *
        (gegenbauerPolynomial lam j).eval v) - (∑' k, t k v) * ((1 - v ^ 2) ^ (lam - 1 / 2) *
          (gegenbauerPolynomial lam j).eval v) := fun v => by simp only [Pi.sub_apply]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero, hmom j]
  have hR := hasSum_integral_mul_of_norm_le hcont hb hMs (fun v hv => (hsum v hv).hasSum) hGj
  have hterm : ∀ k, ∫ v in (-1 : ℝ)..1, t k v * ((1 - v ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam j).eval v) =
      if k = j then 2 ^ lam * Gamma lam * ((j : ℝ) + lam) * ε j * (z ^ (-lam) *
        besselJ (j + lam) z) * (2 ^ (1 - 2 * lam) * π * Gamma (j + 2 * lam) /
          ((j + lam) * Gamma lam ^ 2 * (j ! : ℝ))) else 0 := by
    intro k
    have e2 : ∀ v, t k v * ((1 - v ^ 2) ^ (lam - 1 / 2) * (gegenbauerPolynomial lam j).eval v) =
        2 ^ lam * Gamma lam * ((k : ℝ) + lam) * ε k * (z ^ (-lam) * besselJ (k + lam) z) *
          ((1 - v ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPolynomial lam k).eval v *
            (gegenbauerPolynomial lam j).eval v)) := fun v => by
      simp only [ht, besselGegenbauerTerm]; ring
    simp_rw [e2]
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hkj
    · subst hkj
      rw [← integral_gegenbauerPolynomial_sq (by linarith) hlam.ne' k]
      congr 1
      refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    · rw [integral_gegenbauerPolynomial_mul_gegenbauerPolynomial (by linarith) hkj, mul_zero]
  simp_rw [hterm] at hR
  rw [← (hasSum_ite_eq j _).unique hR]
  have e3 : (2 : ℝ) ^ (1 - 2 * lam) = 2 ^ (1 - lam) / 2 ^ lam := by
    rw [show 1 - 2 * lam = 1 - lam - lam by ring, rpow_sub two_pos]
  have hj : (0 : ℝ) < j + lam := by positivity
  rw [e3]
  field_simp

/-- **The plane wave expansion** [DBDS11, §1, F4], [Watson, §11.5]: for `λ > 0`, `z > 0`,
`|w| ≤ 1`, `e^{−izw} = 2^λ Γ(λ) ∑_k (k + λ) (−i)^k z^{−λ} J_{k+λ}(z) C_k^λ(w)`. -/
theorem hasSum_cexp_neg_mul_gegenbauer {lam : ℝ} (hlam : 0 < lam) {z w : ℝ} (hz : 0 < z)
    (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => ((2 ^ lam * Gamma lam * ((k : ℝ) + lam) *
        besselGegenbauerTerm lam k w z : ℝ) : ℂ) * (-Complex.I) ^ k)
      (Complex.exp (-(Complex.I * z * w))) := by
  have hmom := fun k : ℕ => integral_cexp_neg_mul_gegenbauer hlam k hz
  have hint : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => Complex.exp (-(Complex.I * z * t)) *
      (((1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPolynomial lam k).eval t : ℝ) : ℂ))
      volume (-1) 1 := fun k => by
    have hg := intervalIntegrable_gegenbauerIntegrand (μ := lam) (by linarith)
      (gegenbauerPolynomial lam k)
    have hg' : IntervalIntegrable (fun t : ℝ =>
        (((1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPolynomial lam k).eval t : ℝ) : ℂ))
        volume (-1) 1 := ⟨hg.1.ofReal, hg.2.ofReal⟩
    exact hg'.continuousOn_mul (by fun_prop)
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), (∀ r : ℝ, ∀ c : ℂ, L (c * r) = L c * r) →
      (∀ k : ℕ, |L ((-Complex.I) ^ k)| ≤ 1) →
      HasSum (fun k : ℕ => 2 ^ lam * Gamma lam * ((k : ℝ) + lam) * L ((-Complex.I) ^ k) *
        besselGegenbauerTerm lam k w z) (L (Complex.exp (-(Complex.I * z * w)))) := by
    intro L hL hb
    refine hasSum_of_integral_mul_gegenbauer hlam hz hb
      (f := fun t : ℝ => L (Complex.exp (-(Complex.I * z * t))))
      (L.continuous.comp (by fun_prop)).continuousOn (fun k => ?_) hw
    have hL2 : ∀ (r : ℝ) (c : ℂ), L ((r : ℂ) * c) = r * L c := fun r c => by
      rw [mul_comm, hL, mul_comm]
    have h := congrArg L (hmom k)
    rw [← L.intervalIntegral_comp_comm (hint k), hL2] at h
    rw [show (fun t : ℝ => L (Complex.exp (-(Complex.I * z * t))) *
        ((1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPolynomial lam k).eval t)) =
        fun t : ℝ => L (Complex.exp (-(Complex.I * z * t)) *
          (((1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPolynomial lam k).eval t : ℝ) : ℂ)) from
      funext fun t => (hL _ _).symm]
    rw [h]
  have hre := hpart Complex.reCLM (fun r c => by simp) (fun k => by
    simpa using Complex.abs_re_le_norm ((-Complex.I) ^ k))
  have him := hpart Complex.imCLM (fun r c => by simp) (fun k => by
    simpa using Complex.abs_im_le_norm ((-Complex.I) ^ k))
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [Complex.hasSum_iff]
  constructor
  · refine hre.congr_fun fun k => ?_
    simp only [Complex.re_ofReal_mul]
    ring
  · refine him.congr_fun fun k => ?_
    simp only [Complex.im_ofReal_mul]
    ring

end ClassicalAnalysis
