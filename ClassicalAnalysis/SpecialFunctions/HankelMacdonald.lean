/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.MacdonaldFunction
public import ClassicalAnalysis.SpecialFunctions.HankelLaguerre
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The Hankel transform of `(1 + r²)^{−s}`

Clifford-free.  [BDeSS04b, §4.2, p. 16], citing Ditkin–Prudnikov: for `ν ≥ −1/2`, `s > ν + 1` and
`ρ > 0`,

`∫₀^∞ r^{ν+1} (1 + r²)^{−s} J_ν(ρr) dr = ρ^{s−1} K_{ν−s+1}(ρ)/(2^{s−1} Γ(s))`

(`integral_rpow_mul_one_add_sq_rpow_mul_besselJ`), by Gaussian subordination
`(1 + r²)^{−s} = Γ(s)⁻¹ ∫₀^∞ τ^{s−1} e^{−τ(1 + r²)} dτ`, Weber's integral
`∫₀^∞ e^{−τr²} r^{ν+1} J_ν(ρr) dr = ρ^ν (2τ)^{−ν−1} e^{−ρ²/(4τ)}`
(`integral_exp_neg_mul_sq_mul_rpow_mul_besselJ`, the case `n = 0` of the Hankel transform of the
Laguerre functions, rescaled) and the Bessel–Laplace integral of `K`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set

namespace ClassicalAnalysis

/-- `|J_ν(z)| ≤ (z/2)^ν/Γ(ν + 1)` for `ν ≥ −1/2`, `z > 0`. -/
theorem abs_besselJ_le {ν : ℝ} (hν : -1 / 2 ≤ ν) {z : ℝ} (hz : 0 < z) :
    |besselJ ν z| ≤ (z / 2) ^ ν / Gamma (ν + 1) := by
  rw [besselJ_eq_rpow_mul_normalizedBessel ν hz, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (half_pos hz) ν),
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (abs_normalizedBessel_le_inv_gamma hν (sq_nonneg z))
    (Real.rpow_pos_of_pos (half_pos hz) ν).le

theorem continuousOn_besselJ_Ioi {ν : ℝ} (hν : -1 < ν) : ContinuousOn (besselJ ν) (Ioi 0) := by
  refine ContinuousOn.congr (fun z hz => ?_) fun z hz => besselJ_eq_rpow_mul_normalizedBessel ν hz
  have hz : (0 : ℝ) < z := hz
  exact (((continuousAt_id.div_const 2).rpow_const (Or.inl (half_pos hz).ne')).mul
    ((contDiff_normalizedBessel hν).continuous.continuousAt.comp
      (continuousAt_id.pow 2))).continuousWithinAt

/-- **Weber's integral**: `∫₀^∞ e^{−τr²} r^{ν+1} J_ν(ρr) dr = ρ^ν (2τ)^{−ν−1} e^{−ρ²/(4τ)}` for
`ν > −1`, `τ, ρ > 0`. -/
theorem integral_exp_neg_mul_sq_mul_rpow_mul_besselJ {ν τ ρ : ℝ} (hν : -1 < ν) (hτ : 0 < τ)
    (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(τ * r ^ 2)) * r ^ (ν + 1) * besselJ ν (ρ * r) =
      ρ ^ ν * (2 * τ) ^ (-ν - 1) * Real.exp (-(ρ ^ 2 / (4 * τ))) := by
  set c : ℝ := √(2 * τ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcc : c ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  have hx : 0 < ρ ^ 2 / (2 * τ) := by positivity
  have h := integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ hν hx 0
  simp only [generalizedLaguerre_zero, Polynomial.eval_one, mul_one, pow_zero, one_mul] at h
  -- substitute `r = s/c`
  have hsub := integral_comp_mul_left_Ioi
    (fun r => Real.exp (-(τ * r ^ 2)) * r ^ (ν + 1) * besselJ ν (ρ * r)) 0 (inv_pos.2 hc0)
  rw [mul_zero, smul_eq_mul] at hsub
  have hsq : √(ρ ^ 2 / (2 * τ)) = ρ / c := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hρ.le]
  have hpt : ∀ s ∈ Ioi (0 : ℝ), Real.exp (-(τ * (c⁻¹ * s) ^ 2)) * (c⁻¹ * s) ^ (ν + 1) *
      besselJ ν (ρ * (c⁻¹ * s)) =
        c ^ (-(ν + 1)) * (Real.exp (-s ^ 2 / 2) * s ^ (ν + 1) * besselJ ν (s * √(ρ ^ 2 / (2 * τ)))) :=
    fun s hs => by
      have hs : (0 : ℝ) < s := hs
      rw [hsq, Real.mul_rpow (inv_pos.2 hc0).le hs.le, Real.inv_rpow hc0.le, Real.rpow_neg hc0.le]
      have e1 : τ * (c⁻¹ * s) ^ 2 = s ^ 2 / 2 := by
        rw [mul_pow, inv_pow, hcc]; field_simp
      have e2 : ρ * (c⁻¹ * s) = s * (ρ / c) := by field_simp
      rw [e1, e2, neg_div]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, h, inv_inv] at hsub
  have hI : (∫ r in Ioi (0 : ℝ), Real.exp (-(τ * r ^ 2)) * r ^ (ν + 1) * besselJ ν (ρ * r)) =
      c⁻¹ * (c ^ (-(ν + 1)) * ((ρ ^ 2 / (2 * τ)) ^ (ν / 2) * Real.exp (-(ρ ^ 2 / (2 * τ)) / 2))) := by
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  rw [hI]
  rw [show -(ρ ^ 2 / (2 * τ)) / 2 = -(ρ ^ 2 / (4 * τ)) by field_simp; ring]
  have hpow : (ρ ^ 2 / (2 * τ)) ^ (ν / 2) = ρ ^ ν / c ^ ν := by
    rw [Real.div_rpow (sq_nonneg ρ) (by positivity), ← hcc, ← Real.rpow_natCast ρ 2,
      ← Real.rpow_natCast c 2, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hc0.le]
    push_cast; ring_nf
  have hcτ' : (2 * τ) ^ (-ν - 1) = c ^ (-(ν + 1)) * c ^ (-(ν + 1)) := by
    rw [← Real.rpow_add hc0, ← hcc, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc0.le]
    push_cast; ring_nf
  rw [hpow, hcτ', Real.rpow_neg hc0.le, Real.rpow_add hc0, Real.rpow_one]
  have : c ^ ν ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
  field_simp

/-- The subordination integrand `τ^{s−1} e^{−τ} e^{−τr²} r^{ν+1} J_ν(ρr)`. -/
def hankelSubordinationIntegrand (ν s ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (s - 1) * Real.exp (-p.1) * (Real.exp (-(p.1 * p.2 ^ 2)) * p.2 ^ (ν + 1) * besselJ ν (ρ * p.2))

theorem integrable_hankelSubordinationIntegrand {ν s ρ : ℝ} (hν : -1 / 2 ≤ ν) (hs : ν + 1 < s)
    (hρ : 0 < ρ) :
    Integrable (hankelSubordinationIntegrand ν s ρ)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  set C : ℝ := (ρ / 2) ^ ν / Gamma (ν + 1) with hC
  set B : ℝ × ℝ → ℝ := fun p => C * (p.1 ^ (s - 1) * Real.exp (-p.1) *
    (p.2 ^ (2 * ν + 1) * Real.exp (-p.1 * p.2 ^ (2 : ℝ)))) with hB
  have hprod : (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := Measure.prod_restrict _ _
  have hmeasB : AEStronglyMeasurable B
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [hprod]
    refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
    obtain ⟨h1, h2⟩ := hp
    have h1 : (0 : ℝ) < p.1 := h1
    have h2 : (0 : ℝ) < p.2 := h2
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hB]
    refine continuousAt_const.mul ((((continuous_fst.continuousAt.rpow_const (Or.inl h1.ne')).mul
      (by fun_prop)).mul ((continuous_snd.continuousAt.rpow_const (Or.inl h2.ne')).mul (by fun_prop))))
  have hB_int : Integrable B ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hmeasB).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ : (0 : ℝ) < τ := hτ
      simp only [hB]
      refine Integrable.const_mul (Integrable.const_mul ?_ _) _
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * ν + 1) (b := τ)
        (by linarith) two_pos hτ
      exact this
    · have hval : ∀ τ ∈ Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), ‖B (τ, r)‖ =
          C * (τ ^ (s - 1) * Real.exp (-τ) * (τ ^ (-(ν + 1)) * (1 / 2) * Gamma (ν + 1))) := by
        intro τ hτ
        have hτ : (0 : ℝ) < τ := hτ
        have hpos : ∀ r ∈ Ioi (0 : ℝ), ‖B (τ, r)‖ = C * (τ ^ (s - 1) * Real.exp (-τ) *
            (r ^ (2 * ν + 1) * Real.exp (-τ * r ^ (2 : ℝ)))) := fun r hr => by
          have hr : (0 : ℝ) < r := hr
          simp only [hB]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul, integral_const_mul,
          integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hτ]
        congr 3
        · congr 1; ring_nf
        · congr 1; ring
      refine Integrable.congr ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => (hval τ hτ).symm)
      refine Integrable.const_mul ?_ _
      have hint := (Real.GammaIntegral_convergent (s := s - (ν + 1)) (by linarith)).const_mul
        ((1 / 2) * Gamma (ν + 1))
      refine IntegrableOn.congr_fun hint (fun τ hτ => ?_) measurableSet_Ioi
      have hτ : (0 : ℝ) < τ := hτ
      rw [show s - (ν + 1) - 1 = (s - 1) + -(ν + 1) by ring, Real.rpow_add hτ]
      ring
  refine hB_int.mono' ?_ ?_
  · rw [hprod]
    refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
    obtain ⟨h1, h2⟩ := hp
    have h1 : (0 : ℝ) < p.1 := h1
    have h2 : (0 : ℝ) < p.2 := h2
    have hJ : ContinuousWithinAt (fun q : ℝ × ℝ => besselJ ν (ρ * q.2)) (Ioi 0 ×ˢ Ioi 0) p :=
      ((continuousOn_besselJ_Ioi (by linarith)).comp (continuous_const.mul continuous_snd).continuousOn
        (fun q hq => by have : (0 : ℝ) < q.2 := hq.2; exact mul_pos hρ this)) p ⟨h1, h2⟩
    unfold hankelSubordinationIntegrand
    exact (((continuous_fst.continuousAt.rpow_const (Or.inl h1.ne')).mul
      (by fun_prop)).continuousWithinAt).mul
      ((((by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (-(q.1 * q.2 ^ 2))).continuousAt.mul
        (continuous_snd.continuousAt.rpow_const (Or.inl h2.ne'))).continuousWithinAt).mul hJ)
  · rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    obtain ⟨h1, h2⟩ := hp
    have h1 : (0 : ℝ) < p.1 := h1
    have h2 : (0 : ℝ) < p.2 := h2
    have hJ := abs_besselJ_le hν (mul_pos hρ h2)
    rw [Real.div_rpow (mul_pos hρ h2).le two_pos.le, Real.mul_rpow hρ.le h2.le] at hJ
    unfold hankelSubordinationIntegrand
    simp only [hB, hC]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos h2 _)]
    have hpow : p.2 ^ (2 * ν + 1) = p.2 ^ (ν + 1) * p.2 ^ ν := by
      rw [← Real.rpow_add h2]; ring_nf
    rw [hpow, Real.div_rpow hρ.le two_pos.le]
    have hJ' : |besselJ ν (ρ * p.2)| ≤ ρ ^ ν * p.2 ^ ν / 2 ^ ν / Gamma (ν + 1) := hJ
    calc p.1 ^ (s - 1) * Real.exp (-p.1) * (Real.exp (-(p.1 * p.2 ^ 2)) * p.2 ^ (ν + 1) *
          |besselJ ν (ρ * p.2)|)
        ≤ p.1 ^ (s - 1) * Real.exp (-p.1) * (Real.exp (-(p.1 * p.2 ^ 2)) * p.2 ^ (ν + 1) *
          (ρ ^ ν * p.2 ^ ν / 2 ^ ν / Gamma (ν + 1))) := by gcongr
      _ = _ := by rw [neg_mul, Real.rpow_two]; ring

/-- **The Hankel transform of `(1 + r²)^{−s}`** [BDeSS04b, §4.2, p. 16], citing Ditkin–Prudnikov:
for `ν ≥ −1/2`, `s > ν + 1`, `ρ > 0`,
`∫₀^∞ r^{ν+1} (1 + r²)^{−s} J_ν(ρr) dr = ρ^{s−1} K_{ν−s+1}(ρ)/(2^{s−1} Γ(s))`. -/
theorem integral_rpow_mul_one_add_sq_rpow_mul_besselJ {ν s ρ : ℝ} (hν : -1 / 2 ≤ ν) (hs : ν + 1 < s)
    (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r) =
      ρ ^ (s - 1) * macdonaldK (ν - s + 1) ρ / (2 ^ (s - 1) * Gamma s) := by
  have hs0 : 0 < s := by linarith
  have hGs : 0 < Gamma s := Gamma_pos_of_pos hs0
  have hint := integrable_hankelSubordinationIntegrand hν hs hρ
  have hswap := integral_integral_swap (f := fun τ r => hankelSubordinationIntegrand ν s ρ (τ, r))
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ))) hint
  -- the `τ`-integral first: `Γ(s)(1 + r²)^{−s} r^{ν+1} J_ν(ρr)`
  have hτfirst : ∀ r ∈ Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), hankelSubordinationIntegrand ν s ρ (τ, r) =
      Gamma s * (r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r)) := by
    intro r hr
    have hpt : ∀ τ ∈ Ioi (0 : ℝ), hankelSubordinationIntegrand ν s ρ (τ, r) =
        (r ^ (ν + 1) * besselJ ν (ρ * r)) * (τ ^ (s - 1) * Real.exp (-((1 + r ^ 2) * τ))) :=
      fun τ _ => by
        unfold hankelSubordinationIntegrand
        rw [show -((1 + r ^ 2) * τ) = -τ + -(τ * r ^ 2) by ring, Real.exp_add]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + r ^ 2), Real.div_rpow zero_le_one
        (by positivity : (0 : ℝ) ≤ 1 + r ^ 2), Real.one_rpow, one_div]
    ring
  -- the `r`-integral first: Weber, then the Bessel–Laplace integral
  have hrfirst : ∀ τ ∈ Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), hankelSubordinationIntegrand ν s ρ (τ, r) =
      ρ ^ ν * 2 ^ (-ν - 1) * (τ ^ (s - ν - 1 - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ))) := by
    intro τ hτ
    have hτ : (0 : ℝ) < τ := hτ
    simp only [hankelSubordinationIntegrand]
    rw [integral_const_mul, integral_exp_neg_mul_sq_mul_rpow_mul_besselJ (by linarith) hτ hρ,
      Real.mul_rpow two_pos.le hτ.le, show s - ν - 1 - 1 = (s - 1) + (-ν - 1) by ring,
      Real.rpow_add hτ, sub_eq_add_neg (-τ), Real.exp_add]
    ring
  have hL : ∫ τ in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), hankelSubordinationIntegrand ν s ρ (τ, r) =
      ρ ^ (s - 1) * 2 ^ (1 - s) * macdonaldK (ν - s + 1) ρ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrfirst, integral_const_mul,
      integral_rpow_mul_exp_neg_sub_div _ hρ, show ν - s + 1 = -(s - ν - 1) by ring, macdonaldK_neg,
      Real.div_rpow hρ.le two_pos.le]
    have e1 : ρ ^ ν * ρ ^ (s - ν - 1) = ρ ^ (s - 1) := by rw [← Real.rpow_add hρ]; ring_nf
    have e2 : (2 : ℝ) ^ (-ν - 1) * 2 / 2 ^ (s - ν - 1) = 2 ^ (1 - s) := by
      rw [show (2 : ℝ) ^ (-ν - 1) * 2 / 2 ^ (s - ν - 1) =
          2 ^ (-ν - 1) * 2 ^ (1 : ℝ) * 2 ^ (-(s - ν - 1)) by
        rw [Real.rpow_one, Real.rpow_neg two_pos.le]; ring,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      ring_nf
    calc ρ ^ ν * 2 ^ (-ν - 1) * (2 * (ρ ^ (s - ν - 1) / 2 ^ (s - ν - 1)) * macdonaldK (s - ν - 1) ρ)
        = (ρ ^ ν * ρ ^ (s - ν - 1)) * ((2 : ℝ) ^ (-ν - 1) * 2 / 2 ^ (s - ν - 1)) *
            macdonaldK (s - ν - 1) ρ := by ring
      _ = _ := by rw [e1, e2]
  have hR : ∫ r in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), hankelSubordinationIntegrand ν s ρ (τ, r) =
      Gamma s * ∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hτfirst, integral_const_mul]
  rw [hL, hR] at hswap
  have h21 : (2 : ℝ) ^ (1 - s) * 2 ^ (s - 1) = 1 := by rw [← Real.rpow_add two_pos]; norm_num
  rw [eq_div_iff (by positivity)]
  calc (∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r)) *
        (2 ^ (s - 1) * Gamma s)
      = (Gamma s * ∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r)) *
          2 ^ (s - 1) := by ring
    _ = ρ ^ (s - 1) * macdonaldK (ν - s + 1) ρ * (2 ^ (1 - s) * 2 ^ (s - 1)) := by rw [← hswap]; ring
    _ = _ := by rw [h21, mul_one]

end ClassicalAnalysis
