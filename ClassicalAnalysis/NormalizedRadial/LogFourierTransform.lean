/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# The Fourier transform of `ln r`

On a Euclidean space `V` of dimension `d`, with `F[f](ξ) = ∫ f(x)e^{−2πi⟨x,ξ⟩} dx`:
**`F[ln r] = −(1/a_d) Fp r^{−d} + ½(ψ(d/2) − γ − 2 ln π) δ`**, `a_d = 2π^{d/2}/Γ(d/2)`,
`ψ = Γ′/Γ` (`Complex.digamma`), the finite part cut at `r = 1`,
`⟨Fp r^{−d}, φ⟩ = ∫|x|^{−d}(φ(x) − φ(0)𝟙_{|x|<1}) dx`. It is the derivative `λ = 0` of `F[T*_λ] = T*_{−λ−d}` (`fourier_tStar`): at `λ = 0` the normalizer
`N(λ) = π^{(λ+d)/2}/Γ((λ+d)/2)` gives `N′(0) = ½N(0)(ln π − ψ(d/2))`; at `λ = −d`, where `N` vanishes
and `∫|x|^λφ` has its pole `a_dφ(0)/(λ + d)`, the identity theorem continues `N(λ)∫|x|^λφ` to
`Re λ > −d − 1` through the finite part, with derivative `½ Fp∫|x|^{−d}φ + a_dφ(0)(ln π + γ)/4`.

* `cutAtOne`, `integral_cpow_norm_indicator_ball` — `φ − φ(0)𝟙_{|x|<1}` and
  `∫_{|x|<1}|x|^λ dx = a_d/(λ + d)`;
* `hasDerivAt_tStar_apply_neg_finrank`, `hasDerivAt_tStar_apply_zero` — the derivatives of
  `λ ↦ ⟨T*_λ, φ⟩` at `λ = −d` and `λ = 0`;
* `integral_log_mul_fourier` — **`F[ln r]`** on Schwartz functions; `integral_log_mul_fourier_one` —
  the line, `F[ln|x|] = −½ Fp|ξ|^{−1} − (γ + ln 2π)δ`;
* `logPowDist`, `logPowDirDist`, `finitePartNormPow` — `|x|ᵖ ln|x|`, `|x|ᵖ ln|x| ⟨ω, v⟩` and
  `Fp r^{−d}` as tempered distributions;
* `fourier_logPowDist_zero` — **`F[ln r]`** in `𝓢′`;
* `lineDerivOp_logPowDist_succ` — `∂_v(|x|^{p+1} ln|x|) = (p + 1)|x|ᵖ ln|x| ⟨ω, v⟩ + N(p + 1)⁻¹U*_{p,v}`,
  the derivative in `λ` of `∂_vT*_λ = λU*_{λ−1}`.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- `φ − φ(0)𝟙_{|x|<1}`, the integrand of the finite part cut at `|x| = 1`. -/
def cutAtOne (φ : 𝓢(V, ℂ)) (x : V) : ℂ :=
  φ x - (Metric.ball (0 : V) 1).indicator (fun _ => φ 0) x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem norm_cutAtOne_le_of_lt (φ : 𝓢(V, ℂ)) {x : V} (hx : ‖x‖ < 1) :
    ‖cutAtOne φ x‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ * ‖x‖ := by
  have hx' : x ∈ Metric.ball (0 : V) 1 := by rwa [mem_ball_zero_iff]
  rw [cutAtOne, indicator_of_mem hx']
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (s := univ) (x := 0)
    (y := x) (C := SchwartzMap.seminorm ℂ 0 1 φ) (fun z _ => φ.differentiableAt)
    (fun z _ => by
      have := SchwartzMap.le_seminorm ℂ 0 1 φ z
      rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this) convex_univ (mem_univ _)
    (mem_univ _)
  simpa using h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem cutAtOne_of_le (φ : 𝓢(V, ℂ)) {x : V} (hx : 1 ≤ ‖x‖) : cutAtOne φ x = φ x := by
  have hx' : x ∉ Metric.ball (0 : V) 1 := by rw [mem_ball_zero_iff]; linarith
  rw [cutAtOne, indicator_of_notMem hx', sub_zero]

omit [Nontrivial V] in
theorem aestronglyMeasurable_cutAtOne (φ : 𝓢(V, ℂ)) : AEStronglyMeasurable (cutAtOne φ) :=
  φ.continuous.aestronglyMeasurable.sub
    ((aestronglyMeasurable_const).indicator measurableSet_ball)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The pointwise bound `|x|^σ |φ − φ(0)𝟙_{|x|<1}| ≤ S 2ᵏ |x|^{σ+1}(1 + |x|)^{−k} + |x|^{|σ|} |φ|`,
`S` the seminorm of `φ′`. -/
theorem norm_rpow_mul_cutAtOne_le (φ : 𝓢(V, ℂ)) (σ : ℝ) (k : ℕ) (x : V) :
    ‖x‖ ^ σ * ‖cutAtOne φ x‖ ≤
      SchwartzMap.seminorm ℂ 0 1 φ * 2 ^ k * (‖x‖ ^ (σ + 1) * (1 + ‖x‖) ^ (-(k : ℝ))) +
        ‖x‖ ^ |σ| * ‖φ x‖ := by
  have hS : 0 ≤ SchwartzMap.seminorm ℂ 0 1 φ := apply_nonneg _ _
  have hA : 0 ≤ SchwartzMap.seminorm ℂ 0 1 φ * 2 ^ k * (‖x‖ ^ (σ + 1) * (1 + ‖x‖) ^ (-(k : ℝ))) :=
    by positivity
  have hB : 0 ≤ ‖x‖ ^ |σ| * ‖φ x‖ := by positivity
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · refine le_trans ?_ (le_add_of_nonneg_right hB)
    rcases eq_or_ne x 0 with rfl | hx0
    · have h0 : cutAtOne φ 0 = 0 := by simp [cutAtOne]
      rw [h0, norm_zero (E := ℂ), mul_zero]; exact hA
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h3 : (1 : ℝ) ≤ 2 ^ k * (1 + ‖x‖) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀
        (by positivity), one_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ‖x‖ ^ σ * ‖cutAtOne φ x‖ ≤ ‖x‖ ^ σ * (SchwartzMap.seminorm ℂ 0 1 φ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_cutAtOne_le_of_lt φ hx) (by positivity)
      _ = SchwartzMap.seminorm ℂ 0 1 φ * ‖x‖ ^ (σ + 1) * 1 := by
          rw [Real.rpow_add hxp, Real.rpow_one]; ring
      _ ≤ SchwartzMap.seminorm ℂ 0 1 φ * ‖x‖ ^ (σ + 1) * (2 ^ k * (1 + ‖x‖) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left hA)
    rw [cutAtOne_of_le φ hx]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (le_abs_self σ))
      (norm_nonneg _)

/-- `|x|^σ |φ − φ(0)𝟙_{|x|<1}|` is integrable for `σ > −d − 1`. -/
theorem integrable_norm_rpow_mul_cutAtOne (φ : 𝓢(V, ℂ)) {σ : ℝ}
    (hσ : -(finrank ℝ V : ℝ) - 1 < σ) :
    Integrable (fun x : V => ‖x‖ ^ σ * ‖cutAtOne φ x‖) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((finrank ℝ V : ℝ) + max (σ + 1) 0)
  have h1 := (integrable_norm_rpow_mul_one_add_rpow_neg (V := V) (σ := σ + 1) (k := k)
    (by linarith) hk).const_mul (SchwartzMap.seminorm ℂ 0 1 φ * 2 ^ k)
  have h2 := integrable_norm_rpow_mul_schwartz φ (σ := |σ|) (by
    have := abs_nonneg σ; have := finrank_pos_real (V := V); linarith)
  refine (h1.add h2).mono' ((measurable_norm.pow_const σ).aestronglyMeasurable.mul
    (aestronglyMeasurable_cutAtOne φ).norm) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_rpow_mul_cutAtOne_le φ σ k x

/-- `s ↦ ∫ |x|^s (φ − φ(0)𝟙_{|x|<1})` has the derivative `∫ |x|^s ln|x| (φ − φ(0)𝟙_{|x|<1})` on
`Re s > −d − 1`. -/
theorem hasDerivAt_integral_cpow_mul_cutAtOne (φ : 𝓢(V, ℂ)) {s0 : ℂ}
    (hs0 : -(finrank ℝ V : ℝ) - 1 < s0.re) :
    HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * cutAtOne φ x)
      (∫ x, (‖x‖ : ℂ) ^ s0 * Complex.log ‖x‖ * cutAtOne φ x) s0 :=
  hasDerivAt_integral_cpow_mul Module.finrank_pos (aestronglyMeasurable_cutAtOne φ)
    (fun _ hσ => integrable_norm_rpow_mul_cutAtOne φ hσ) hs0

/-- `∫_{|x|<1} |x|^s dx = a_d/(s + d)` for `Re s > −d`, `a_d = 2π^{d/2}/Γ(d/2)`. -/
theorem integral_cpow_norm_indicator_ball {s : ℂ} (hs : -(finrank ℝ V : ℝ) < s.re) :
    ∫ x : V, (‖x‖ : ℂ) ^ s * (Metric.ball (0 : V) 1).indicator (fun _ => (1 : ℂ)) x =
      2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2) /
        (s + finrank ℝ V) := by
  set d := finrank ℝ V with hd
  have hd0 : 0 < d := Module.finrank_pos
  have e : ∀ x : V, (‖x‖ : ℂ) ^ s * (Metric.ball (0 : V) 1).indicator (fun _ => (1 : ℂ)) x =
      (fun r : ℝ => (r : ℂ) ^ s * (Iio (1 : ℝ)).indicator (fun _ => (1 : ℂ)) r) ‖x‖ := fun x => by
    simp only [indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  rw [show (fun x : V => (‖x‖ : ℂ) ^ s * (Metric.ball (0 : V) 1).indicator (fun _ => (1 : ℂ)) x) =
      fun x => (fun r : ℝ => (r : ℂ) ^ s * (Iio (1 : ℝ)).indicator (fun _ => (1 : ℂ)) r) ‖x‖ from
      funext e]
  have hpolar := integral_fun_norm_addHaar (volume : Measure V)
    (fun r : ℝ => (r : ℂ) ^ s * (Iio (1 : ℝ)).indicator (fun _ => (1 : ℂ)) r)
  rw [← hd] at hpolar
  rw [hpolar]
  have hI : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • ((y : ℂ) ^ s * (Iio (1 : ℝ)).indicator
      (fun _ => (1 : ℂ)) y) = 1 / (s + d) := by
    have h1 : ∀ y ∈ Ioi (0 : ℝ), y ^ (d - 1) • ((y : ℂ) ^ s * (Iio (1 : ℝ)).indicator
        (fun _ => (1 : ℂ)) y) = (Iio (1 : ℝ)).indicator (fun y => (y : ℂ) ^ (s + (d - 1 : ℕ))) y :=
      fun y hy => by
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hy)
        by_cases h : y ∈ Iio (1 : ℝ)
        · rw [indicator_of_mem h, indicator_of_mem h, mul_one, Complex.real_smul,
            Complex.cpow_add _ _ hy0, Complex.cpow_natCast]
          push_cast; ring
        · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, smul_zero]
    have hre : -1 < (s + ((d - 1 : ℕ) : ℂ)).re := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      rw [Complex.add_re, Complex.natCast_re, Nat.cast_sub (by omega)]
      push_cast; linarith
    rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl hre)]
    have hr : s + ((d - 1 : ℕ) : ℂ) + 1 = s + d := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsd : s + (d : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [hr, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hsd,
      sub_zero]
  rw [hI, Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul, Complex.real_smul]
  have hπ : (0 : ℝ) ≤ π := pi_pos.le
  have hdr : (d : ℝ) / 2 ≠ 0 := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.Gamma_add_one hdr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ]
  rw [show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring]
  have e1 : (((π ^ ((d : ℝ) / 2) / ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) : ℝ)) : ℂ) =
      (π : ℂ) ^ ((d : ℂ) / 2) / ((d : ℂ) / 2 * Complex.Gamma ((d : ℂ) / 2)) := by
    rw [Complex.ofReal_div, Complex.ofReal_cpow hπ, Complex.ofReal_mul, ← Complex.Gamma_ofReal]
    push_cast; ring_nf
  rw [e1]
  have hG' : Complex.Gamma ((d : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `N(s) = (s + d)·π^{(s+d)/2}/(2Γ((s + d)/2 + 1))`: the zero of the normalizer at `s = −d`. -/
theorem radialNormalizer_eq_mul (s : ℂ) :
    radialNormalizer V s = (s + finrank ℝ V) *
      ((π : ℂ) ^ ((s + finrank ℝ V) / 2) * (Complex.Gamma ((s + finrank ℝ V) / 2 + 1))⁻¹ / 2) := by
  rw [radialNormalizer, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  ring

/-- **The derivative of `s ↦ ⟨T*_s, φ⟩` at `s = −d`**: `½ Fp∫|x|^{−d}φ + a_d φ(0)(ln π + γ)/4`,
the finite part cut at `|x| = 1`, `Fp∫|x|^{−d}φ = ∫|x|^{−d}(φ − φ(0)𝟙_{|x|<1})`,
`a_d = 2π^{d/2}/Γ(d/2)`. -/
theorem hasDerivAt_tStar_apply_neg_finrank (φ : 𝓢(V, ℂ)) :
    HasDerivAt (fun s => tStar V s φ)
      ((1 / 2 : ℂ) * (∫ x, (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x) +
        2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2) * φ 0 *
          ((Real.log π + Real.eulerMascheroniConstant : ℝ) / 4)) (-(finrank ℝ V : ℂ)) := by
  set m := finrank ℝ V with hm
  have hd := finrank_pos_real (V := V)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  obtain ⟨J, hJ⟩ : ∃ J : ℂ → ℂ, J = fun s => ∫ x, (‖x‖ : ℂ) ^ s * cutAtOne φ x := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ → ℂ, M = fun s : ℂ => (π : ℂ) ^ ((s + m) / 2) *
      (Complex.Gamma ((s + m) / 2 + 1))⁻¹ / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = 2 * (π : ℂ) ^ ((m : ℂ) / 2) / Complex.Gamma ((m : ℂ) / 2) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => (s + m) * M s * J s + A * φ 0 * M s := ⟨_, rfl⟩
  set U : Set ℂ := {s | -(m : ℝ) - 1 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hMd : Differentiable ℂ M := by
    rw [hM]
    intro s
    exact ((((differentiableAt_id.add_const _).div_const 2).const_cpow (Or.inl hπ)).mul
      (Complex.differentiable_one_div_Gamma.comp
        (((differentiable_id.add_const _).div_const 2).add_const 1) s)).div_const 2
  have hJd : ∀ s ∈ U, HasDerivAt J (∫ x, (‖x‖ : ℂ) ^ s * Complex.log ‖x‖ * cutAtOne φ x) s :=
    fun s hs => hJ ▸ hasDerivAt_integral_cpow_mul_cutAtOne φ hs
  have hGd : DifferentiableOn ℂ G U := by
    rw [hG]
    intro s hs
    exact (((((differentiableAt_id.add_const _).mul (hMd s)).mul
      (hJd s hs).differentiableAt).add ((hMd s).const_mul _))).differentiableWithinAt
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ s) := fun s =>
    ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const s).aestronglyMeasurable
  have heq : ∀ s : ℂ, -(m : ℝ) < s.re → tStar V s φ = G s := by
    intro s hs
    have hint1 : Integrable (fun x => (‖x‖ : ℂ) ^ s * cutAtOne φ x) :=
      (integrable_norm_rpow_mul_cutAtOne φ (σ := s.re) (by linarith)).mono'
        ((hmeas s).mul (aestronglyMeasurable_cutAtOne φ)) (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_ofReal_cpow_le (norm_nonneg x) s)
            (norm_nonneg _))
    have hint2 : Integrable (fun x => (‖x‖ : ℂ) ^ s * φ x) :=
      (integrable_norm_rpow_mul_schwartz φ hs).mono'
        ((hmeas s).mul φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_ofReal_cpow_le (norm_nonneg x) s)
            (norm_nonneg _))
    have hsplit : ∀ x : V, (‖x‖ : ℂ) ^ s * φ x = (‖x‖ : ℂ) ^ s * cutAtOne φ x +
        φ 0 * ((‖x‖ : ℂ) ^ s * (Metric.ball (0 : V) 1).indicator (fun _ => (1 : ℂ)) x) := by
      intro x
      simp only [cutAtOne]
      by_cases hx : x ∈ Metric.ball (0 : V) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring
    have hint3 : Integrable (fun x => φ 0 * ((‖x‖ : ℂ) ^ s *
        (Metric.ball (0 : V) 1).indicator (fun _ => (1 : ℂ)) x)) :=
      (hint2.sub hint1).congr (Eventually.of_forall fun x => by
        simp only [Pi.sub_apply]; rw [hsplit x]; ring)
    have hsm : s + (m : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [tStar_apply_of_lt hs, radialPowerFunctional_apply hs, integral_congr_ae
      (Eventually.of_forall hsplit), integral_add hint1 hint3, integral_const_mul,
      integral_cpow_norm_indicator_ball hs, radialNormalizer_eq_mul, hG, ← hm]
    simp only [hJ, hA, hM]
    field_simp
  have hEq : EqOn (fun s => tStar V s φ) G U :=
    eqOn_of_eqOn_real_Ioo hUo hUc (differentiable_tStar φ).differentiableOn hGd
      (a := -(m : ℝ)) (b := -(m : ℝ) + 1) (by linarith)
      (fun x hx _ => by simp only [hU, mem_ofPred_eq, Complex.ofReal_re]; linarith)
      (fun x hx _ => heq x (by simpa using hx))
  have hM0 : M (-(m : ℂ)) = 1 / 2 := by
    rw [hM]; simp [Complex.Gamma_one]
  have hM' : HasDerivAt M ((Real.log π + Real.eulerMascheroniConstant : ℝ) / 4) (-(m : ℂ)) := by
    have h1 : HasDerivAt (fun s : ℂ => (s + m) / 2) (1 / 2) (-(m : ℂ)) :=
      ((hasDerivAt_id' _).add_const _).div_const 2
    have h2 := h1.const_cpow (c := (π : ℂ)) (Or.inl hπ)
    have h3 : HasDerivAt (fun s : ℂ => Complex.Gamma ((s + m) / 2 + 1))
        (-(Real.eulerMascheroniConstant : ℂ) * (1 / 2)) (-(m : ℂ)) :=
      HasDerivAt.comp_of_eq (-(m : ℂ)) Complex.hasDerivAt_Gamma_one (h1.add_const 1) (by ring)
    have h4 := h3.inv (by simp [Complex.Gamma_one])
    have h5 := (h2.mul h4).div_const 2
    convert h5 using 1
    simp [Complex.Gamma_one, Complex.ofReal_log pi_pos.le]
    ring
  have hmU : -(m : ℂ) ∈ U := by
    rw [hU, mem_ofPred_eq, Complex.neg_re, Complex.natCast_re]
    linarith
  have hJ0 := hJd (-(m : ℂ)) hmU
  have hGder := ((((hasDerivAt_id' (-(m : ℂ))).add_const (m : ℂ)).mul hM').mul hJ0).add
    (hM'.const_mul (A * φ 0))
  have hGder' : HasDerivAt G ((1 / 2 : ℂ) * J (-(m : ℂ)) +
      A * φ 0 * ((Real.log π + Real.eulerMascheroniConstant : ℝ) / 4)) (-(m : ℂ)) := by
    rw [hG]
    convert hGder using 1
    simp only [Pi.mul_apply, neg_add_cancel, zero_mul, add_zero, hM0]
    ring
  have hnhds : (fun s => tStar V s φ) =ᶠ[𝓝 (-(m : ℂ))] G :=
    Filter.eventually_of_mem (hUo.mem_nhds hmU) hEq
  rw [hJ, hA] at hGder'
  exact hGder'.congr_of_eventuallyEq hnhds

omit [MeasurableSpace V] [BorelSpace V] in
/-- `d/2` is not a pole of `Γ`. -/
theorem half_finrank_ne_neg_natCast (n : ℕ) : (finrank ℝ V : ℂ) / 2 ≠ -n := fun h => by
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) < finrank ℝ V := finrank_pos_real
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The derivative of `s ↦ ⟨T*_s, ψ⟩` at `s = 0`**:
`N(0)(½(ln π − ψ(d/2))∫ψ + ∫ ln|x| ψ)`, `ψ = Γ′/Γ`, `N(0) = π^{d/2}/Γ(d/2)`. -/
theorem hasDerivAt_tStar_apply_zero (ψ : 𝓢(V, ℂ)) :
    HasDerivAt (fun s => tStar V s ψ)
      (radialNormalizer V 0 * ((Real.log π - Complex.digamma ((finrank ℝ V : ℂ) / 2)) / 2 *
          (∫ x, ψ x) +
        ∫ x, Complex.log ‖x‖ * ψ x)) 0 := by
  rw [Complex.digamma_def, logDeriv_apply]
  set m := finrank ℝ V with hm
  have hd := finrank_pos_real (V := V)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hs0 : -(m : ℝ) < (0 : ℂ).re := by simp only [Complex.zero_re]; linarith
  have hI := hasDerivAt_integral_cpow_mul Module.finrank_pos ψ.continuous.aestronglyMeasurable
    (fun σ hσ => integrable_norm_rpow_mul_schwartz ψ hσ) hs0
  have h1 : HasDerivAt (fun s : ℂ => (s + m) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id' _).add_const _).div_const 2
  have h2 := h1.const_cpow (c := (π : ℂ)) (Or.inl hπ)
  have hΓ : HasDerivAt Complex.Gamma (deriv Complex.Gamma ((m : ℂ) / 2)) ((m : ℂ) / 2) :=
    (Complex.differentiableAt_Gamma _ half_finrank_ne_neg_natCast).hasDerivAt
  have hG0 : Complex.Gamma ((m : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have h3 : HasDerivAt (fun s : ℂ => Complex.Gamma ((s + m) / 2))
      (deriv Complex.Gamma ((m : ℂ) / 2) * (1 / 2)) 0 :=
    HasDerivAt.comp_of_eq (0 : ℂ) hΓ h1 (by simp)
  have h4 := h3.inv (by simpa using hG0)
  have hN : HasDerivAt (radialNormalizer V) (radialNormalizer V 0 *
      ((Real.log π - deriv Complex.Gamma ((m : ℂ) / 2) / Complex.Gamma ((m : ℂ) / 2)) / 2)) 0 := by
    have h5 := h2.mul h4
    convert h5 using 1
    · funext s; rfl
    rw [radialNormalizer, zero_add, Complex.ofReal_log pi_pos.le, ← hm]
    simp only [Pi.inv_apply, zero_add]
    field_simp
    ring
  have hU : IsOpen {s : ℂ | -(m : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hE : (fun s => tStar V s ψ) =ᶠ[𝓝 0]
      (radialNormalizer V * fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * ψ x) := by
    filter_upwards [hU.mem_nhds hs0] with s hs
    rw [tStar_apply_of_lt hs, radialPowerFunctional_apply hs]; rfl
  convert (hN.mul hI).congr_of_eventuallyEq hE using 1
  simp only [Complex.cpow_zero, one_mul]
  ring

/-- **The Fourier transform of `ln r`** on a Euclidean space of dimension `d`, with
`F[f](ξ) = ∫ f(x)e^{−2πi⟨x,ξ⟩} dx`: `F[ln r] = −(1/a_d) Fp r^{−d} + ½(ψ(d/2) − γ − 2 ln π) δ`,
`a_d = 2π^{d/2}/Γ(d/2)`, `ψ = Γ′/Γ` (`Complex.digamma`), the finite part cut at `r = 1`:
`∫ ln|x| 𝓕φ(x) dx = −Γ(d/2)/(2π^{d/2}) ∫|x|^{−d}(φ − φ(0)𝟙_{|x|<1}) + ½(ψ(d/2) − γ − 2 ln π)φ(0)`
for every Schwartz `φ`; the derivative at `λ = 0` of `F[T*_λ] = T*_{−λ−d}`. -/
theorem integral_log_mul_fourier (φ : 𝓢(V, ℂ)) :
    ∫ x, Complex.log ‖x‖ * 𝓕 φ x =
      -(Complex.Gamma ((finrank ℝ V : ℂ) / 2) / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2))) *
          (∫ x, (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x) +
        (Complex.digamma ((finrank ℝ V : ℂ) / 2) -
          Real.eulerMascheroniConstant - 2 * Real.log π) / 2 * φ 0 := by
  set m := finrank ℝ V with hm
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp := pi_cpow_ne_zero ((m : ℂ) / 2)
  have hG0 : Complex.Gamma ((m : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hF : ∀ s : ℂ, tStar V s (𝓕 φ) = tStar V (-s - m) φ := fun s => by
    rw [← TemperedDistribution.fourier_apply, fourier_tStar]
  have h1 := hasDerivAt_tStar_apply_zero (V := V) (𝓕 φ)
  have h2 : HasDerivAt (fun s : ℂ => tStar V (-s - m) φ) (-((1 / 2 : ℂ) *
      (∫ x, (‖x‖ : ℂ) ^ (-(m : ℂ)) * cutAtOne φ x) +
        2 * (π : ℂ) ^ ((m : ℂ) / 2) / Complex.Gamma ((m : ℂ) / 2) * φ 0 *
          ((Real.log π + Real.eulerMascheroniConstant : ℝ) / 4))) 0 := by
    have hlin : HasDerivAt (fun s : ℂ => -s - (m : ℂ)) (-1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).neg).sub_const (m : ℂ)
    have := HasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_tStar_apply_neg_finrank (V := V) φ)
      hlin (by rw [hm]; ring)
    exact this.congr_deriv (by rw [← hm]; ring)
  rw [show (fun s => tStar V s (𝓕 φ)) = fun s : ℂ => tStar V (-s - m) φ from funext hF] at h1
  have hu := h1.unique h2
  have hint : ∫ x, (𝓕 φ : 𝓢(V, ℂ)) x = φ 0 := by
    rw [← schwartz_fourier_apply_zero, fourier_fourier_apply, neg_zero]
  rw [hint, radialNormalizer, zero_add, Complex.ofReal_add, ← hm] at hu
  have hL : ∫ x, Complex.log ‖x‖ * 𝓕 φ x = -((1 / 2 : ℂ) *
      (∫ x, (‖x‖ : ℂ) ^ (-(m : ℂ)) * cutAtOne φ x) + 2 * (π : ℂ) ^ ((m : ℂ) / 2) /
        Complex.Gamma ((m : ℂ) / 2) * φ 0 * (((Real.log π : ℂ) + Real.eulerMascheroniConstant) / 4)) /
        ((π : ℂ) ^ ((m : ℂ) / 2) * (Complex.Gamma ((m : ℂ) / 2))⁻¹) -
      ((Real.log π : ℂ) - Complex.digamma ((m : ℂ) / 2)) / 2 *
        φ 0 := by
    rw [← hu]
    field_simp
    ring
  rw [hL]
  field_simp
  ring

/-! ## `|x|ᵖ ln|x|` as a tempered distribution -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
theorem norm_cpow_mul_log_mul (p : ℕ) (g : V → ℂ) (x : V) :
    ‖(‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * g x‖ = ‖x‖ ^ p * |Real.log ‖x‖| * ‖g x‖ := by
  rw [Complex.cpow_natCast, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, ← Complex.ofReal_log (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
/-- Near the origin `|x|ᵖ |ln|x|| |g| ≤ 4C|x|^{−1/2}`. -/
theorem norm_indicator_ball_cpow_mul_log_le (p : ℕ) {g : V → ℂ} {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (x : V) :
    ‖(Metric.ball (0 : V) 1).indicator (fun x => (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * g x) x‖ ≤
      4 * C * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  by_cases hx : x ∈ Metric.ball (0 : V) 1
  · rw [indicator_of_mem hx, norm_cpow_mul_log_mul]
    rw [mem_ball_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : ‖x‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) hx.le
    have h2 := abs_log_le_rpow_add_rpow_neg hxp (δ := 1 / 2) (by norm_num)
    have h3 : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hxp hx.le (by norm_num)
    have h4 : |Real.log ‖x‖| ≤ 4 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
      have : (‖x‖ ^ (1 / 2 : ℝ) + ‖x‖ ^ (-(1 / 2 : ℝ))) / (1 / 2) =
          2 * (‖x‖ ^ (1 / 2 : ℝ) + ‖x‖ ^ (-(1 / 2 : ℝ))) := by ring
      linarith
    calc ‖x‖ ^ p * |Real.log ‖x‖| * ‖g x‖ ≤ 1 * (4 * ‖x‖ ^ (-(1 / 2 : ℝ))) * C :=
          mul_le_mul (mul_le_mul h1 h4 (abs_nonneg _) zero_le_one) (hC x) (norm_nonneg _)
            (by positivity)
      _ = 4 * C * ‖x‖ ^ (-(1 / 2 : ℝ)) := by ring
  · rw [indicator_of_notMem hx, norm_zero]; positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
/-- Away from the origin `|x|ᵖ |ln|x|| |g| ≤ C|x|^{p+1}`. -/
theorem norm_indicator_compl_ball_cpow_mul_log_le (p : ℕ) {g : V → ℂ} {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (x : V) :
    ‖(Metric.ball (0 : V) 1)ᶜ.indicator
        (fun x => (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * g x) x‖ ≤
      C * ‖x‖ ^ ((p + 1 : ℕ) : ℝ) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  by_cases hx : x ∈ (Metric.ball (0 : V) 1)ᶜ
  · rw [indicator_of_mem hx, norm_cpow_mul_log_mul]
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    have hxp : 0 < ‖x‖ := by linarith
    have h4 : |Real.log ‖x‖| ≤ ‖x‖ := by
      rw [abs_of_nonneg (Real.log_nonneg hx)]
      linarith [Real.log_le_sub_one_of_pos hxp]
    rw [Real.rpow_natCast, pow_succ]
    calc ‖x‖ ^ p * |Real.log ‖x‖| * ‖g x‖ ≤ ‖x‖ ^ p * ‖x‖ * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (hC x) (norm_nonneg _)
            (by positivity)
      _ = C * (‖x‖ ^ p * ‖x‖) := by ring
  · rw [indicator_of_notMem hx, norm_zero]; positivity

omit [Nontrivial V] in
theorem aestronglyMeasurable_cpow_mul_log_mul (p : ℕ) {g : V → ℂ} (hg : AEStronglyMeasurable g) :
    AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * g x) :=
  ((((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const _).mul
    (Complex.continuous_ofReal.comp continuous_norm).measurable.clog).aestronglyMeasurable).mul hg

omit [MeasurableSpace V] [BorelSpace V] in
theorem neg_half_gt_neg_finrank : -(finrank ℝ V : ℝ) < -(1 / 2 : ℝ) := by
  have : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast Module.finrank_pos
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem natCast_gt_neg_finrank (p : ℕ) : -(finrank ℝ V : ℝ) < ((p + 1 : ℕ) : ℝ) := by
  have : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  linarith [(Nat.cast_nonneg (finrank ℝ V) : (0 : ℝ) ≤ finrank ℝ V)]

/-- `φ ↦ ∫ |x|ᵖ ln|x| g(x)φ(x) dx` for a bounded `g`, a tempered functional: the sum of the
weighted integrals near and away from the origin. -/
def logWeightCLM (p : ℕ) {g : V → ℂ} (hg : AEStronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  weightCLM ((aestronglyMeasurable_cpow_mul_log_mul p hg).indicator measurableSet_ball)
      neg_half_gt_neg_finrank (norm_indicator_ball_cpow_mul_log_le p hC) +
    weightCLM ((aestronglyMeasurable_cpow_mul_log_mul p hg).indicator measurableSet_ball.compl)
      (natCast_gt_neg_finrank p) (norm_indicator_compl_ball_cpow_mul_log_le p hC)

theorem logWeightCLM_apply (p : ℕ) {g : V → ℂ} (hg : AEStronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (φ : 𝓢(V, ℂ)) :
    logWeightCLM p hg hC φ = ∫ x, (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * g x * φ x := by
  rw [logWeightCLM, add_apply, weightCLM_apply, weightCLM_apply,
    ← integral_add (integrable_weight_mul_schwartz
      ((aestronglyMeasurable_cpow_mul_log_mul p hg).indicator measurableSet_ball)
      neg_half_gt_neg_finrank (norm_indicator_ball_cpow_mul_log_le p hC) φ)
      (integrable_weight_mul_schwartz
        ((aestronglyMeasurable_cpow_mul_log_mul p hg).indicator measurableSet_ball.compl)
        (natCast_gt_neg_finrank p) (norm_indicator_compl_ball_cpow_mul_log_le p hC) φ)]
  congr 1
  funext x
  rw [← add_mul, indicator_self_add_compl_apply]

variable (V) in
/-- `φ ↦ ∫ |x|ᵖ ln|x| φ`. -/
def logPowCLM (p : ℕ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  logWeightCLM p (g := fun _ => 1) aestronglyMeasurable_const (C := 1) fun _ => by simp

variable (V) in
/-- **`|x|ᵖ ln|x|` as a tempered distribution**, `p ∈ ℕ`; at `p = 0` the distribution `ln r`. -/
def logPowDist (p : ℕ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (logPowCLM V p)

theorem logPowDist_apply (p : ℕ) (φ : 𝓢(V, ℂ)) :
    logPowDist V p φ = ∫ x, (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * φ x := by
  change logPowCLM V p φ = _
  rw [logPowCLM, logWeightCLM_apply]
  simp only [mul_one]

theorem logPowDist_zero_apply (φ : 𝓢(V, ℂ)) :
    logPowDist V 0 φ = ∫ x, Complex.log ‖x‖ * φ x := by
  rw [logPowDist_apply]
  simp

variable (V) in
/-- `φ ↦ ∫ |x|ᵖ ln|x| ⟨ω, v⟩ φ`. -/
def logPowDirCLM (v : V) (p : ℕ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  logWeightCLM p (g := fun x => ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp ((continuous_id.inner continuous_const).measurable.div
      measurable_norm)).aestronglyMeasurable
    (C := ‖v‖) fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_inner_div_norm_le x v

variable (V) in
/-- **`|x|ᵖ ln|x| ⟨ω, v⟩` as a tempered distribution**, `ω = x/|x|`, `p ∈ ℕ`. -/
def logPowDirDist (v : V) (p : ℕ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (logPowDirCLM V v p)

theorem logPowDirDist_apply (v : V) (p : ℕ) (φ : 𝓢(V, ℂ)) :
    logPowDirDist V v p φ =
      ∫ x, (‖x‖ : ℂ) ^ (p : ℂ) * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * φ x) := by
  change logPowDirCLM V v p φ = _
  rw [logPowDirCLM, logWeightCLM_apply]
  simp only [mul_assoc]

/-! ## The finite part `Fp r^{−d}` and the Fourier transform of `ln r` -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem cutAtOne_add (φ ψ : 𝓢(V, ℂ)) (x : V) :
    cutAtOne (φ + ψ) x = cutAtOne φ x + cutAtOne ψ x := by
  simp only [cutAtOne, add_apply]
  by_cases hx : x ∈ Metric.ball (0 : V) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]; ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem cutAtOne_smul (c : ℂ) (φ : 𝓢(V, ℂ)) (x : V) :
    cutAtOne (c • φ) x = c * cutAtOne φ x := by
  simp only [cutAtOne, smul_apply, smul_eq_mul]
  by_cases hx : x ∈ Metric.ball (0 : V) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring

/-- `|x|^{−d}(φ − φ(0)𝟙_{|x|<1})` is integrable. -/
theorem integrable_cpow_neg_finrank_mul_cutAtOne (φ : 𝓢(V, ℂ)) :
    Integrable (fun x : V => (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x) :=
  (integrable_norm_rpow_mul_cutAtOne φ (σ := -(finrank ℝ V : ℝ)) (by linarith)).mono'
    ((((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const _).aestronglyMeasurable).mul
      (aestronglyMeasurable_cutAtOne φ)) (Eventually.of_forall fun x => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_ofReal_cpow_le (norm_nonneg x) _).trans
          (le_of_eq ?_)) (norm_nonneg _)
        simp)

/-- The seminorm bound of `φ ↦ Fp∫|x|^{−d}φ`. -/
theorem exists_bound_finitePart : ∃ (t : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓢(V, ℂ),
    ‖∫ x, (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x‖ ≤
      C * t.sup (schwartzSeminormFamily ℂ V ℂ) φ := by
  set m := finrank ℝ V with hm
  have hd : (1 : ℝ) ≤ m := by exact_mod_cast Module.finrank_pos
  have h1 := integrable_norm_rpow_mul_one_add_rpow_neg (V := V) (σ := -(m : ℝ) + 1)
    (k := ((2 * m + 1 : ℕ) : ℝ)) (by linarith) (by push_cast; rw [max_eq_right (by linarith)]; linarith)
  have h2 := integrable_norm_rpow_mul_one_add_rpow_neg (V := V) (σ := (m : ℝ))
    (k := ((2 * m + 1 : ℕ) : ℝ)) (by linarith) (by push_cast; rw [max_eq_left (by linarith)]; linarith)
  set I1 := ∫ x : V, ‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))
  set I2 := ∫ x : V, ‖x‖ ^ (m : ℝ) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))
  have hI1 : 0 ≤ I1 := integral_nonneg fun x => by positivity
  have hI2 : 0 ≤ I2 := integral_nonneg fun x => by positivity
  refine ⟨Finset.Iic (2 * m + 1, 1), 2 ^ (2 * m + 1) * (I1 + I2), by positivity, fun φ => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, (Finset.Iic (2 * m + 1, 1)).sup (schwartzSeminormFamily ℂ V ℂ) φ = S :=
    ⟨_, rfl⟩
  rw [hS]
  have hS1 : schwartzSeminormFamily ℂ V ℂ (0, 1) φ ≤ S := by
    rw [← hS]
    exact Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨Nat.zero_le _, le_rfl⟩))
  have hS2 : (Finset.Iic (2 * m + 1, 0)).sup (schwartzSeminormFamily ℂ V ℂ) φ ≤ S :=
    by
    rw [← hS]
    exact Seminorm.le_def.1 (Finset.sup_mono (Finset.Iic_subset_Iic.2
      (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le _⟩))) φ
  have hb : ∀ x : V, ‖(‖x‖ : ℂ) ^ (-(m : ℂ)) * cutAtOne φ x‖ ≤
      S * 2 ^ (2 * m + 1) * (‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) +
        S * 2 ^ (2 * m + 1) * (‖x‖ ^ (m : ℝ) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) := by
    intro x
    rw [norm_mul]
    have e0 : ‖(‖x‖ : ℂ) ^ (-(m : ℂ))‖ ≤ ‖x‖ ^ (-(m : ℝ)) :=
      (norm_ofReal_cpow_le (norm_nonneg x) _).trans (le_of_eq (by simp))
    have e1 := norm_rpow_mul_cutAtOne_le φ (-(m : ℝ)) (2 * m + 1) x
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at e1
    have e2 := norm_le_one_add_rpow_neg_schwartz_complex φ (2 * m + 1) x
    have hS1' : SchwartzMap.seminorm ℂ 0 1 φ ≤ S := hS1
    have f1 : SchwartzMap.seminorm ℂ 0 1 φ * 2 ^ (2 * m + 1) *
        (‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) ≤
        S * 2 ^ (2 * m + 1) *
          (‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS1' (by positivity))
        (by positivity)
    have f2 : ‖x‖ ^ (m : ℝ) * ‖φ x‖ ≤
        S * 2 ^ (2 * m + 1) * (‖x‖ ^ (m : ℝ) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) := by
      calc ‖x‖ ^ (m : ℝ) * ‖φ x‖ ≤ ‖x‖ ^ (m : ℝ) * (2 ^ (2 * m + 1) *
            (Finset.Iic (2 * m + 1, 0)).sup (schwartzSeminormFamily ℂ V ℂ) φ *
              (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ ‖x‖ ^ (m : ℝ) * (2 ^ (2 * m + 1) * S * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS2 (by positivity)) (by positivity)) (by positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right e0 (norm_nonneg _)).trans (e1.trans (add_le_add f1 f2))
  have hi1 : Integrable (fun x : V => S * 2 ^ (2 * m + 1) *
      (‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ)))) := h1.const_mul _
  have hi2 : Integrable (fun x : V => S * 2 ^ (2 * m + 1) *
      (‖x‖ ^ (m : ℝ) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ)))) := h2.const_mul _
  refine (norm_integral_le_of_norm_le (hi1.add hi2) (Eventually.of_forall hb)).trans
    (le_of_eq ?_)
  rw [show (∫ x : V, ((fun x : V => S * 2 ^ (2 * m + 1) *
      (‖x‖ ^ (-(m : ℝ) + 1) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ)))) + fun x : V =>
        S * 2 ^ (2 * m + 1) * (‖x‖ ^ (m : ℝ) * (1 + ‖x‖) ^ (-((2 * m + 1 : ℕ) : ℝ)))) x) =
      _ from integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  ring

variable (V) in
/-- `φ ↦ Fp∫|x|^{−d}φ = ∫|x|^{−d}(φ − φ(0)𝟙_{|x|<1})`. -/
def finitePartCLM : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ => ∫ x, (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x)
    (fun φ ψ => by
      simp only [cutAtOne_add, mul_add]
      exact integral_add (integrable_cpow_neg_finrank_mul_cutAtOne φ)
        (integrable_cpow_neg_finrank_mul_cutAtOne ψ))
    (fun c φ => by
      simp only [cutAtOne_smul, RingHom.id_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; funext x; ring)
    exists_bound_finitePart

variable (V) in
/-- **`Fp r^{−d}`**, the finite part of `|x|^{−d}` cut at `|x| = 1`, a tempered distribution:
`⟨Fp r^{−d}, φ⟩ = ∫|x|^{−d}(φ(x) − φ(0)𝟙_{|x|<1}) dx`. -/
def finitePartNormPow : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (finitePartCLM V)

theorem finitePartNormPow_apply (φ : 𝓢(V, ℂ)) :
    finitePartNormPow V φ = ∫ x, (‖x‖ : ℂ) ^ (-(finrank ℝ V : ℂ)) * cutAtOne φ x := rfl

/-- **The Fourier transform of `ln r`**: `F[ln r] = −(1/a_d) Fp r^{−d} + ½(ψ(d/2) − γ − 2 ln π) δ`,
`a_d = 2π^{d/2}/Γ(d/2)`, `ψ = Γ′/Γ` (`Complex.digamma`), the finite part cut at `r = 1`. -/
theorem fourier_logPowDist_zero :
    𝓕 (logPowDist V 0) =
      (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2) / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2)))) •
          finitePartNormPow V +
        ((Complex.digamma ((finrank ℝ V : ℂ) / 2) -
          Real.eulerMascheroniConstant - 2 * Real.log π) / 2) • TemperedDistribution.delta 0 := by
  ext φ
  rw [TemperedDistribution.fourier_apply, logPowDist_zero_apply, integral_log_mul_fourier]
  simp only [add_apply, smul_apply, smul_eq_mul, finitePartNormPow_apply,
    TemperedDistribution.delta_apply]

omit [Nontrivial V] in
/-- **The line**: `F[ln|x|] = −½ Fp|ξ|^{−1} − (γ + ln 2π)δ` on `ℝ`, the case
`d = 1` of `integral_log_mul_fourier`, with `ψ(1/2) = −γ − 2 ln 2` (`Complex.digamma_one_half`). -/
theorem integral_log_mul_fourier_one (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∫ x, Complex.log ‖x‖ * 𝓕 φ x =
      -(1 / 2 : ℂ) * (∫ x, (‖x‖ : ℂ) ^ (-1 : ℂ) * cutAtOne φ x) -
        (Real.eulerMascheroniConstant + Real.log (2 * π)) * φ 0 := by
  have h := integral_log_mul_fourier φ
  rw [finrank_euclideanSpace_fin, Nat.cast_one, Complex.digamma_one_half,
    Complex.Gamma_one_half_eq] at h
  rw [h, Real.log_mul two_ne_zero pi_ne_zero]
  have hp := pi_cpow_ne_zero (1 / 2 : ℂ)
  have h2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log two_pos.le]; norm_num
  rw [h2]
  field_simp
  push_cast
  ring

/-! ## The derivative of `|x|^{p+1} ln|x|` -/


/-- **The derivative of `s ↦ ⟨T*_s, ψ⟩`** on `Re s > −d`: `N′(s)∫|x|^sψ + N(s)∫|x|^s ln|x| ψ`. -/
theorem hasDerivAt_tStar_apply_deriv (ψ : 𝓢(V, ℂ)) {s0 : ℂ} (hs0 : -(finrank ℝ V : ℝ) < s0.re) :
    HasDerivAt (fun s => tStar V s ψ)
      (deriv (radialNormalizer V) s0 * (∫ x, (‖x‖ : ℂ) ^ s0 * ψ x) +
        radialNormalizer V s0 * ∫ x, (‖x‖ : ℂ) ^ s0 * Complex.log ‖x‖ * ψ x) s0 := by
  have hI := hasDerivAt_integral_cpow_mul Module.finrank_pos ψ.continuous.aestronglyMeasurable
    (fun σ hσ => integrable_norm_rpow_mul_schwartz ψ hσ) hs0
  have hN := ((differentiable_radialNormalizer (V := V)) s0).hasDerivAt
  have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
    Complex.continuous_re
  have hE : (fun s => tStar V s ψ) =ᶠ[𝓝 s0]
      (radialNormalizer V * fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * ψ x) := by
    filter_upwards [hU.mem_nhds hs0] with s hs
    rw [tStar_apply_of_lt hs, radialPowerFunctional_apply hs]; rfl
  exact (hN.mul hI).congr_of_eventuallyEq hE

/-- **The derivative of `s ↦ ⟨U*_{s−1}, ψ⟩_v`** on `Re s > 1 − d`:
`N′(s)∫|x|^{s−1}⟨ω, v⟩ψ + N(s)∫|x|^{s−1} ln|x| ⟨ω, v⟩ψ`. -/
theorem hasDerivAt_uStar_sub_one_apply (v : V) (ψ : 𝓢(V, ℂ)) {s0 : ℂ}
    (hs0 : -(finrank ℝ V : ℝ) < (s0 - 1).re) :
    HasDerivAt (fun s => uStar V v (s - 1) ψ)
      (deriv (radialNormalizer V) s0 *
          (∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) +
        radialNormalizer V s0 *
          ∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) s0 := by
  have hI := hasDerivAt_integral_cpow_mul Module.finrank_pos
      ((aestronglyMeasurable_inner_div_norm v).mul ψ.continuous.aestronglyMeasurable)
      (fun σ hσ => ((integrable_norm_rpow_mul_schwartz ψ hσ).const_mul ‖v‖).mono'
        ((measurable_norm.pow_const σ).aestronglyMeasurable.mul
          ((aestronglyMeasurable_inner_div_norm v).mul
            ψ.continuous.aestronglyMeasurable).norm)
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (by positivity), norm_mul]
          nlinarith [mul_le_mul_of_nonneg_right (norm_inner_div_norm_le x v)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) σ) (norm_nonneg (ψ x)))])) hs0
  have hI' := HasDerivAt.comp_of_eq s0 hI ((hasDerivAt_id' s0).sub_const 1) rfl
  have hN := ((differentiable_radialNormalizer (V := V)) s0).hasDerivAt
  have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < (s - 1).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.sub continuous_const))
  refine ((hN.mul hI').congr_of_eventuallyEq ?_).congr_deriv (by simp)
  filter_upwards [hU.mem_nhds hs0] with s hs
  rw [uStar_apply_of_lt _ hs, radialDirFunctional_apply _ hs, sub_add_cancel]
  simp only [Pi.mul_apply, Function.comp_apply]
  congr 1; congr 1; funext x; ring

/-- **`∂_v(|x|^{p+1} ln|x|) = (p + 1)|x|ᵖ ln|x| ⟨ω, v⟩ + |x|ᵖ⟨ω, v⟩`**, the second term
`N(p + 1)⁻¹U*_{p,v}`: the derivative in `s` at `s = p + 1` of `∂_vT*_s = sU*_{s−1}`. -/
theorem lineDerivOp_logPowDist_succ (v : V) (p : ℕ) :
    ∂_{v} (logPowDist V (p + 1)) = ((p + 1 : ℕ) : ℂ) • logPowDirDist V v p +
      (radialNormalizer V ((p + 1 : ℕ) : ℂ))⁻¹ • uStar V v p := by
  have hd := finrank_pos_real (V := V)
  ext ψ
  set s0 : ℂ := ((p + 1 : ℕ) : ℂ) with hs0
  have hs1 : s0 - 1 = (p : ℂ) := by rw [hs0]; push_cast; ring
  have hre0 : -(finrank ℝ V : ℝ) < s0.re := by
    rw [hs0, Complex.natCast_re]; linarith [(Nat.cast_nonneg (p + 1) : (0 : ℝ) ≤ (p + 1 : ℕ))]
  have hre1 : -(finrank ℝ V : ℝ) < (s0 - 1).re := by
    rw [hs1, Complex.natCast_re]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hN0 : radialNormalizer V s0 ≠ 0 := radialNormalizer_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.natCast_re, Complex.natCast_re]; positivity)
  have hc : ∀ s, tStar V s (∂_{v} ψ) = -(s * uStar V v (s - 1) ψ) := fun s => by
    have := congrArg (fun T : 𝓢'(V, ℂ) => T ψ) (lineDerivOp_tStar (V := V) v s)
    simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, smul_apply,
      smul_eq_mul] at this
    rw [← this, neg_neg]
  have hA := hasDerivAt_tStar_apply_deriv (∂_{v} ψ) hre0
  have hB : HasDerivAt (fun s => tStar V s (∂_{v} ψ)) (-(1 * uStar V v (s0 - 1) ψ + s0 *
      (deriv (radialNormalizer V) s0 *
          (∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) +
        radialNormalizer V s0 *
          ∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)))) s0 := by
    rw [show (fun s => tStar V s (∂_{v} ψ)) = fun s => -(s * uStar V v (s - 1) ψ) from funext hc]
    exact ((hasDerivAt_id' s0).mul (hasDerivAt_uStar_sub_one_apply v ψ hre1)).neg
  have hu := hA.unique hB
  have h0 := hc s0
  rw [tStar_apply_of_lt hre0, radialPowerFunctional_apply hre0, uStar_apply_of_lt _ hre1,
    radialDirFunctional_apply _ hre1, sub_add_cancel] at h0
  have h0' : (∫ x, (‖x‖ : ℂ) ^ s0 * (∂_{v} ψ) x) =
      -(s0 * ∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) := by
    have e : (∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x) =
        ∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x) := by
      congr 1; funext x; ring
    rw [e] at h0
    apply mul_left_cancel₀ hN0
    linear_combination h0
  rw [h0', uStar_apply_of_lt _ hre1, radialDirFunctional_apply _ hre1, sub_add_cancel] at hu
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, add_apply, smul_apply,
    smul_eq_mul, logPowDist_apply, logPowDirDist_apply, uStar_apply_of_lt _ (show
      -(finrank ℝ V : ℝ) < (p : ℂ).re by rw [← hs1]; exact hre1), radialDirFunctional_apply _ (show
      -(finrank ℝ V : ℝ) < (p : ℂ).re by rw [← hs1]; exact hre1)]
  rw [← hs0, ← hs1]
  have e : (∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x) =
      ∫ x, (‖x‖ : ℂ) ^ (s0 - 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x) := by
    congr 1; funext x; ring
  rw [e, sub_add_cancel, inv_mul_cancel_left₀ hN0]
  rw [e] at hu
  apply mul_left_cancel₀ hN0
  linear_combination -hu

end ClassicalAnalysis
