/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.FourierExtension

/-!
# The Poisson kernel of the upper half space

The Poisson kernel `P_z(x) = c_n z/(z² + |x|²)^{(n+1)/2}`, `c_n = Γ((n + 1)/2)/π^{(n+1)/2}`, of the
upper half space `ℝⁿ × (0, ∞)` (`halfSpacePoisson`), with mathlib's normalization
`𝓕⁻ g(x) = ∫ e^{2πi⟨ξ, x⟩} g(ξ) dξ`:

* `fourier_exp_neg_abs`, `integrable_exp_neg_abs`, `integral_cauchyPDFReal_mul_exp` — the Fourier
  transform `2/(1 + 4π² w²)` of `e^{−|x|}` and, by Fourier inversion, that of the Cauchy kernel,
  `∫ e^{isu}/(π(1 + u²)) du = e^{−|s|}`;
* `integral_integral_gaussian_mixture` — **the inverse Fourier transform of a Gaussian mixture**,
  `∫_v ∫₀^∞ w(t) e^{−b(t)|v|² + 2πi⟨x, v⟩} dt dv = ∫₀^∞ w(t) (π/b(t))^{d/2} e^{−π²|x|²/b(t)} dt`, by
  Fubini and mathlib's Fourier transform of the Gaussian;
* `integral_rpow_mul_exp_mul_exp_neg_div` — **subordination**,
  `∫₀^∞ t^{−1/2} e^{−t} e^{−s²/(4t)} dt = √π e^{−|s|}`: the Cauchy kernel `(1 + u²)⁻¹` is the Gaussian
  mixture `∫₀^∞ e^{−t(1 + u²)} dt`, and its Fourier transform is `π e^{−|s|}`
  (`integral_cauchyPDFReal_mul_exp`);
* `halfSpacePoisson_pos`, `halfSpacePoisson_neg`, `halfSpacePoisson_eq_inv_pow_mul` — `P_z > 0`, `P_z`
  is even, and the scaling `P_z(x) = z^{−n} P_1(x/z)`;
* `integrable_halfSpacePoisson`, `memLp_halfSpacePoisson` — `P_z ∈ L¹ ∩ L²` for `z > 0`;
* `integrable_halfSpacePoisson_smul` — `P_z(x − ·) f ∈ L¹` for `f ∈ L²`, by Hölder;
* `integrable_exp_neg_norm`, `memLp_exp_neg_norm` — `e^{−2π|ξ|z} ∈ L¹ ∩ L²` for `z > 0`;
* `fourierInv_exp_neg_norm` — **the Fourier transform of the Poisson kernel**,
  `𝓕⁻(e^{−2π|ξ|z})(x) = P_z(x)` for `z > 0`, by subordination of `e^{−2π|ξ|z}`, the Gaussian mixture
  and the Gamma integral;
* `integral_halfSpacePoisson` — `∫ P_z = 1`, by Fourier inversion at `0`;
* `halfSpaceExt_eq_integral_poisson` — **the Poisson representation of the extension**: for
  `G ∈ L²(ℝⁿ; F)` and `z > 0`, `𝓕⁻(e^{−2π|ξ|z} G)(x) = ∫ P_z(x − y) (𝓕⁻ G)(y) dy`, by Plancherel's
  theorem against `e^{−2πi⟨ξ, x⟩} e^{−2π|ξ|z} e` for every `e ∈ F`.

Clifford-free. Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Real Set Filter

namespace ClassicalAnalysis

/-- The Fourier transform of `e^{−|x|}` is `2/(1 + 4π² w²)`. -/
theorem fourier_exp_neg_abs (w : ℝ) :
    𝓕 (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) w = 2 / (1 + 4 * π ^ 2 * w ^ 2) := by
  rw [fourier_real_eq_integral_exp_smul]
  set a₁ : ℂ := -1 - 2 * π * w * Complex.I
  set a₂ : ℂ := 1 - 2 * π * w * Complex.I
  have h1 : ∀ v ∈ Ioi (0 : ℝ), Complex.exp (↑(-2 * π * v * w) * Complex.I) • ((rexp (-|v|) : ℝ) : ℂ)
      = Complex.exp (a₁ * v) := fun v (hv : 0 < v) => by
    rw [abs_of_pos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∀ v ∈ Iic (0 : ℝ), Complex.exp (↑(-2 * π * v * w) * Complex.I) • ((rexp (-|v|) : ℝ) : ℂ)
      = Complex.exp (a₂ * v) := fun v (hv : v ≤ 0) => by
    rw [abs_of_nonpos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have ha₁ : a₁.re < 0 := by simp [a₁]
  have ha₂ : 0 < a₂.re := by simp [a₂]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      ((integrableOn_exp_mul_complex_Iic ha₂ 0).congr_fun (fun v hv => (h2 v hv).symm)
        measurableSet_Iic)
      ((integrableOn_exp_mul_complex_Ioi ha₁ 0).congr_fun (fun v hv => (h1 v hv).symm)
        measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic h2, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_exp_mul_complex_Iic ha₂, integral_exp_mul_complex_Ioi ha₁]
  have n1 : a₁ ≠ 0 := fun h => by simp [h] at ha₁
  have n2 : a₂ ≠ 0 := fun h => by simp [h] at ha₂
  have n3 : (1 + 4 * π ^ 2 * w ^ 2 : ℂ) ≠ 0 := by
    norm_cast; positivity
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  simp only [a₁, a₂]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `e^{−|x|}` is integrable. -/
theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) := by
  have h1 : IntegrableOn (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0).congr_fun (fun v (hv : v ≤ 0) => by
      simp [abs_of_nonpos hv, Complex.ofReal_exp]) measurableSet_Iic
  have h2 : IntegrableOn (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0).congr_fun (fun v (hv : 0 < v) => by
      rw [abs_of_pos hv, Complex.ofReal_exp]; push_cast; ring_nf) measurableSet_Ioi
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- **The characteristic function of the standard Cauchy law** in integral form:
`∫ e^{isu}/(π(1 + u²)) du = e^{−|s|}`, by Fourier inversion of `e^{−|x|}`. -/
theorem integral_cauchyPDFReal_mul_exp (s : ℝ) :
    ∫ u : ℝ, ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I) = rexp (-|s|) := by
  have hF : Integrable (𝓕 (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ))) := by
    rw [funext fourier_exp_neg_abs]
    have h := (integrable_inv_one_add_sq.comp_mul_left' (two_pi_pos.ne')).const_mul 2
    refine (h.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun w => ?_)
    change ((2 * (1 + (2 * π * w) ^ 2)⁻¹ : ℝ) : ℂ) = _
    push_cast
    ring
  have hc : Continuous (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) := by fun_prop
  have h := integrable_exp_neg_abs.fourierInv_fourier_eq hF hc.continuousAt (v := s)
  rw [fourierInv_eq', funext fourier_exp_neg_abs] at h
  rw [← h]
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have e := Measure.integral_comp_mul_left (fun u : ℝ =>
    ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I)) (2 * π)
  rw [abs_of_pos (inv_pos.2 hpi)] at e
  rw [show (∫ u : ℝ, ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I))
      = (2 * π) • ∫ x : ℝ, ((π⁻¹ * ((2 * π * x) ^ 2 + 1)⁻¹ : ℝ) : ℂ)
          * Complex.exp (s * ↑(2 * π * x) * Complex.I) by
    rw [e, smul_smul, mul_inv_cancel₀ hpi.ne', one_smul], ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
  have hp := Real.pi_pos.ne'
  have n3 : (1 + 4 * π ^ 2 * w ^ 2 : ℂ) ≠ 0 := by norm_cast; positivity
  have n4 : ((2 * π * w) ^ 2 + 1 : ℂ) ≠ 0 := by norm_cast; positivity
  push_cast
  field_simp
  ring_nf

/-- **The inverse Fourier transform of a Gaussian mixture**: for measurable `w ≥ 0`, `b > 0` on
`(0, ∞)` with `w(t) (π/b(t))^{d/2}` integrable, `d = dim V`,
`∫_v ∫₀^∞ w(t) e^{−b(t)|v|² + 2πi⟨x, v⟩} dt dv = ∫₀^∞ w(t) (π/b(t))^{d/2} e^{−π²|x|²/b(t)} dt`. -/
theorem integral_integral_gaussian_mixture {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {w b : ℝ → ℝ} (hw : Measurable w) (hb : Measurable b)
    (hw0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ w t) (hb0 : ∀ t ∈ Ioi (0 : ℝ), 0 < b t)
    (hint : IntegrableOn (fun t => w t * (π / b t) ^ (Module.finrank ℝ V / 2 : ℝ)) (Ioi 0))
    (x : V) :
    ∫ v : V, ∫ t in Ioi (0 : ℝ), (w t : ℂ) *
        Complex.exp (-(b t : ℂ) * (‖v‖ : ℂ) ^ 2 + (2 * π * Complex.I) * (inner ℝ x v : ℂ)) =
      ∫ t in Ioi (0 : ℝ), (((w t * (π / b t) ^ (Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(π ^ 2 * ‖x‖ ^ 2 / b t : ℝ)) := by
  set f : V → ℝ → ℂ := fun v t => (w t : ℂ) *
    Complex.exp (-(b t : ℂ) * (‖v‖ : ℂ) ^ 2 + (2 * π * Complex.I) * (inner ℝ x v : ℂ))
  have hnorm : ∀ v t, ‖f v t‖ = |w t| * rexp (-b t * ‖v‖ ^ 2) := by
    intro v t
    simp only [f, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
    congr 2
    simp [Complex.add_re, Complex.mul_re]
    left; norm_cast
  have hmeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume : Measure V).prod (volume.restrict (Ioi 0))) := by
    apply Measurable.aestronglyMeasurable
    simp only [f, Function.uncurry_def]
    fun_prop
  have hint2 : Integrable (Function.uncurry f)
      ((volume : Measure V).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Function.uncurry_apply_pair, f]
      exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b t : ℂ))
        (by simpa using hb0 t ht) _ x).const_mul _
    · refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Function.uncurry_apply_pair, hnorm]
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (hb0 t ht), abs_of_nonneg (hw0 t ht)]
  rw [integral_integral_swap hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hbt := hb0 t ht
  simp only [f]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (b t : ℂ)) (by simpa using hbt), Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), mul_assoc (w t : ℂ)]
  have hb' : (b t : ℂ) ≠ 0 := by exact_mod_cast hbt.ne'
  congr 2
  · push_cast; rfl
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf

/-- **Subordination**: `∫₀^∞ t^{−1/2} e^{−t} e^{−s²/(4t)} dt = √π e^{−|s|}`, from the characteristic
function of the Cauchy law and the Gaussian mixture `(1 + u²)⁻¹ = ∫₀^∞ e^{−t(1 + u²)} dt`. -/
theorem integral_rpow_mul_exp_mul_exp_neg_div (s : ℝ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * rexp (-t) * rexp (-(s ^ 2 / (4 * t))) =
      √π * rexp (-|s|) := by
  have hπ : 0 < π := Real.pi_pos
  have h1 := integral_cauchyPDFReal_mul_exp s
  have hint : IntegrableOn (fun t : ℝ => rexp (-t) * (π / t) ^ (Module.finrank ℝ ℝ / 2 : ℝ))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun ((GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul √π)
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only [Module.finrank_self, Nat.cast_one]
    rw [Real.div_rpow hπ.le ht.le, Real.sqrt_eq_rpow, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg ht.le]
    ring
  have h2 := integral_integral_gaussian_mixture (V := ℝ) (w := fun t => rexp (-t))
    (b := fun t => t) (by fun_prop) measurable_id (fun t _ => (Real.exp_pos _).le)
    (fun t ht => ht) hint (s / (2 * π))
  -- the left side: the Cauchy kernel as a mixture of Gaussians
  have hL : ∀ u : ℝ, ∫ t in Ioi (0 : ℝ), (rexp (-t) : ℂ) *
      Complex.exp (-(t : ℂ) * (‖u‖ : ℂ) ^ 2 + (2 * π * Complex.I) * (inner ℝ (s / (2 * π)) u : ℂ)) =
      (((u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I) := by
    intro u
    have hr : 0 < u ^ 2 + 1 := by positivity
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hr
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at hG
    rw [one_div] at hG
    rw [← hG, ← integral_complex_ofReal, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show ((‖u‖ : ℝ) : ℂ) ^ 2 = (u : ℂ) ^ 2 by norm_cast; simp]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hL] at h2
  have h3 : ∫ u : ℝ, (((u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I) =
      π * rexp (-|s|) := by
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    push_cast
    field_simp
  rw [h3] at h2
  have h4 : ∫ t in Ioi (0 : ℝ), (((rexp (-t) * (π / t) ^ (Module.finrank ℝ ℝ / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(π ^ 2 * ‖s / (2 * π)‖ ^ 2 / t : ℝ)) =
      ((√π * ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * rexp (-t) * rexp (-(s ^ 2 / (4 * t))) : ℝ) :
        ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [Module.finrank_self, Nat.cast_one]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow hπ.le ht.le, Real.sqrt_eq_rpow, Real.rpow_neg ht.le, Real.norm_eq_abs,
      sq_abs, show -(π ^ 2 * (s / (2 * π)) ^ 2 / t) = -(s ^ 2 / (4 * t)) by field_simp; ring]
    ring
  rw [h4] at h2
  have hs : 0 < √π := Real.sqrt_pos.2 hπ
  have h6 := Complex.ofReal_injective (h2.symm.trans (by push_cast; rfl :
    ((π : ℂ) * (rexp (-|s|) : ℂ)) = ((π * rexp (-|s|) : ℝ) : ℂ)))
  refine mul_left_cancel₀ hs.ne' ?_
  rw [h6, ← mul_assoc, Real.mul_self_sqrt hπ.le]

/-- **The Poisson kernel of the upper half space** `ℝⁿ × (0, ∞)`:
`P_z(x) = c_n z/(z² + |x|²)^{(n+1)/2}`, `c_n = Γ((n + 1)/2)/π^{(n+1)/2}`. -/
def halfSpacePoisson (n : ℕ) (z : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * z /
    (z ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)

variable {n : ℕ}

/-- **The Fourier transform of the Poisson kernel**: `𝓕⁻(e^{−2π|ξ|z})(x) = P_z(x)` for `z > 0`, by
subordination, `e^{−2π|ξ|z} = π^{−1/2} ∫₀^∞ t^{−1/2} e^{−t} e^{−π²z²|ξ|²/t} dt`, the Gaussian mixture
and the Gamma integral. -/
theorem fourierInv_exp_neg_norm {z : ℝ} (hz : 0 < z) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) => ((Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) : ℝ) : ℂ)) x =
      (halfSpacePoisson n z x : ℂ) := by
  have hπ : 0 < π := Real.pi_pos
  set w : ℝ → ℝ := fun t => t ^ (-(1 / 2) : ℝ) * rexp (-t) with hw
  set b : ℝ → ℝ := fun t => π ^ 2 * z ^ 2 / t with hb
  set s : ℝ := ((n : ℝ) + 1) / 2 with hs
  have hs0 : 0 < s := by positivity
  -- the mixture weights, on `t > 0`
  have hwb : ∀ t : ℝ, 0 < t → w t * (π / b t) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℝ)
      = (π * z ^ 2) ^ (-((n : ℝ) / 2)) * (rexp (-t) * t ^ (s - 1)) := by
    intro t ht
    simp only [hw, hb, finrank_euclideanSpace_fin]
    rw [show π / (π ^ 2 * z ^ 2 / t) = t / (π * z ^ 2) by field_simp,
      Real.div_rpow ht.le (by positivity), Real.rpow_neg (x := π * z ^ 2) (by positivity)]
    have : t ^ (-(1 / 2) : ℝ) * t ^ ((n : ℝ) / 2) = t ^ (s - 1) := by
      rw [← Real.rpow_add ht, hs]; congr 1; ring
    rw [div_eq_mul_inv, ← this]
    ring_nf
  have hint : IntegrableOn
      (fun t => w t * (π / b t) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℝ))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((GammaIntegral_convergent hs0).const_mul _)
      (fun t (ht : 0 < t) => (hwb t ht).symm) measurableSet_Ioi
  have hmix := integral_integral_gaussian_mixture (V := EuclideanSpace ℝ (Fin n)) (w := w) (b := b)
    (by simp only [hw]; fun_prop) (by simp only [hb]; fun_prop)
    (fun t (ht : 0 < t) => by simp only [hw]; positivity)
    (fun t (ht : 0 < t) => by simp only [hb]; positivity) hint x
  -- subordination of `e^{−2π|ξ|z}`
  have hsub : ∀ ξ : EuclideanSpace ℝ (Fin n),
      𝐞 (inner ℝ ξ x) • ((rexp (-(2 * π * ‖ξ‖ * z)) : ℝ) : ℂ) =
        ((√π)⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), (w t : ℂ) *
          Complex.exp (-(b t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + (2 * π * Complex.I) * (inner ℝ x ξ : ℂ)) := by
    intro ξ
    have h := integral_rpow_mul_exp_mul_exp_neg_div (2 * π * ‖ξ‖ * z)
    rw [abs_of_nonneg (by positivity)] at h
    have hs' : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
    rw [show rexp (-(2 * π * ‖ξ‖ * z)) = (√π)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) *
        rexp (-t) * rexp (-((2 * π * ‖ξ‖ * z) ^ 2 / (4 * t))) by rw [h]; field_simp,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.ofReal_mul (√π)⁻¹,
      ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [hw, hb]
    push_cast
    rw [Complex.exp_add, real_inner_comm]
    ring_nf
  rw [Real.fourierInv_eq, funext hsub, integral_const_mul, hmix]
  have hr : 0 < 1 + ‖x‖ ^ 2 / z ^ 2 := by positivity
  have hI : ∫ t in Ioi (0 : ℝ),
      w t * (π / b t) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℝ) *
        rexp (-(π ^ 2 * ‖x‖ ^ 2 / b t)) =
      (π * z ^ 2) ^ (-((n : ℝ) / 2)) * ((1 / (1 + ‖x‖ ^ 2 / z ^ 2)) ^ s * Real.Gamma s) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [hwb t ht, show rexp (-((1 + ‖x‖ ^ 2 / z ^ 2) * t)) =
      rexp (-t) * rexp (-(π ^ 2 * ‖x‖ ^ 2 / b t)) by
        rw [← Real.exp_add]; congr 1; simp only [hb]; field_simp; ring]
    ring
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, hI, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  set A := z ^ 2 + ‖x‖ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hz2 : z ^ 2 = z ^ (2 : ℝ) := by norm_cast
  have e1 : (π * z ^ 2) ^ (-((n : ℝ) / 2)) = (π ^ ((n : ℝ) / 2))⁻¹ * (z ^ (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.mul_rpow hπ.le (by positivity), mul_inv, hz2,
      ← Real.rpow_mul hz.le]
    congr 3
    ring
  have e2 : (1 / (1 + ‖x‖ ^ 2 / z ^ 2)) ^ s = z ^ (n : ℝ) * z / A ^ s := by
    rw [show 1 / (1 + ‖x‖ ^ 2 / z ^ 2) = z ^ 2 / A by rw [hA]; field_simp,
      Real.div_rpow (by positivity) hA0.le, hz2, ← Real.rpow_mul hz.le,
      show 2 * s = (n : ℝ) + 1 by rw [hs]; ring, Real.rpow_add hz, Real.rpow_one]
  have e3 : π ^ s = √π * π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hπ, hs]
    congr 1
    ring
  simp only [halfSpacePoisson]
  rw [← hs, ← hA, e1, e2, e3]
  have : (0 : ℝ) < √π := Real.sqrt_pos.2 hπ
  field_simp

/-- **The Poisson kernel is positive** for `z > 0`. -/
theorem halfSpacePoisson_pos {z : ℝ} (hz : 0 < z) (x : EuclideanSpace ℝ (Fin n)) :
    0 < halfSpacePoisson n z x := by
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)
  unfold halfSpacePoisson
  positivity

/-- **The Poisson kernel is even**: `P_z(−x) = P_z(x)`. -/
theorem halfSpacePoisson_neg (z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpacePoisson n z (-x) = halfSpacePoisson n z x := by
  simp [halfSpacePoisson]

/-- **Scaling**: `P_z(x) = z^{−n} P_1(x/z)` for `z > 0`. -/
theorem halfSpacePoisson_eq_inv_pow_mul {z : ℝ} (hz : 0 < z) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpacePoisson n z x = z⁻¹ ^ n * halfSpacePoisson n 1 (z⁻¹ • x) := by
  have hπ : 0 < π := Real.pi_pos
  set s : ℝ := ((n : ℝ) + 1) / 2 with hs
  set A := z ^ 2 + ‖x‖ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have e : (1 : ℝ) ^ 2 + ‖z⁻¹ • x‖ ^ 2 = A / z ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz.le), hA]
    field_simp
  have e2 : (A / z ^ 2) ^ s = A ^ s / (z ^ (n : ℝ) * z) := by
    rw [Real.div_rpow hA0.le (by positivity), show z ^ 2 = z ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hz.le, show 2 * s = (n : ℝ) + 1 by rw [hs]; ring, Real.rpow_add hz,
      Real.rpow_one]
  simp only [halfSpacePoisson]
  rw [← hs, ← hA, e, e2, inv_pow, ← Real.rpow_natCast]
  have : 0 < A ^ s := by positivity
  have : 0 < z ^ (n : ℝ) := by positivity
  field_simp

/-- **The Poisson kernel is integrable** for `z > 0`. -/
theorem integrable_halfSpacePoisson {z : ℝ} (hz : 0 < z) :
    Integrable (halfSpacePoisson n z) := by
  have h1 : Integrable (halfSpacePoisson n 1) := by
    have h := (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
      (μ := volume) (r := (n : ℝ) + 1) (by simp)).const_mul
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [halfSpacePoisson, one_pow]
    rw [neg_div, Real.rpow_neg (by positivity)]
    ring
  rw [funext (halfSpacePoisson_eq_inv_pow_mul hz)]
  exact (h1.comp_smul (inv_ne_zero hz.ne')).const_mul _

/-- **`e^{−2π|ξ|z}` is integrable** for `z > 0`. -/
theorem integrable_exp_neg_norm {z : ℝ} (hz : 0 < z) :
    Integrable fun ξ : EuclideanSpace ℝ (Fin n) => rexp (-(2 * π * ‖ξ‖ * z)) := by
  have h := memLp_one_add_norm_mul_exp (n := n) (half_pos hz)
  refine (h.integrable_mul h).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.mul_apply]
  have h1 : rexp (-(2 * π * ‖ξ‖ * z)) = rexp (-(2 * π * ‖ξ‖ * (z / 2))) *
      rexp (-(2 * π * ‖ξ‖ * (z / 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [h1]
  gcongr <;> exact le_mul_of_one_le_left (Real.exp_pos _).le h2

/-- **`e^{−2π|ξ|z}` is square integrable** for `z > 0`. -/
theorem memLp_exp_neg_norm {z : ℝ} (hz : 0 < z) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) => rexp (-(2 * π * ‖ξ‖ * z))) 2 :=
  (memLp_one_add_norm_mul_exp hz).of_le (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (Real.exp_pos _).le
        (le_add_of_nonneg_right (norm_nonneg _)))

/-- **The Poisson kernel has integral one**: `∫ P_z = 1` for `z > 0`, by Fourier inversion of
`e^{−2π|ξ|z}` at `0`. -/
theorem integral_halfSpacePoisson {z : ℝ} (hz : 0 < z) :
    ∫ x, halfSpacePoisson n z x = 1 := by
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => ((rexp (-(2 * π * ‖ξ‖ * z)) : ℝ) : ℂ)
  have hg : Integrable g := (integrable_exp_neg_norm hz).ofReal
  have hF : 𝓕 g = fun ξ => (halfSpacePoisson n z ξ : ℂ) := funext fun ξ => by
    rw [← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg, fourierInv_exp_neg_norm hz,
      halfSpacePoisson_neg, neg_neg]
  have h := hg.fourierInv_fourier_eq (by rw [hF]; exact (integrable_halfSpacePoisson hz).ofReal)
    (by fun_prop : Continuous g).continuousAt (v := 0)
  rw [hF, Real.fourierInv_eq] at h
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, g, norm_zero, mul_zero,
    zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, integral_complex_ofReal] at h
  exact_mod_cast h

/-- **The Poisson kernel is square integrable** for `z > 0`, as the inverse Fourier transform of
`e^{−2π|ξ|z} ∈ L¹ ∩ L²`. -/
theorem memLp_halfSpacePoisson {z : ℝ} (hz : 0 < z) : MemLp (halfSpacePoisson n z) 2 := by
  have h : MemLp (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
      ((rexp (-(2 * π * ‖ξ‖ * z)) : ℝ) : ℂ))) 2 :=
    (Lp.memLp _).ae_eq (coeFn_fourierInv_toLp_ae_eq (integrable_exp_neg_norm hz).ofReal
      ((memLp_exp_neg_norm hz).ofReal (K := ℂ)))
  rw [funext (fourierInv_exp_neg_norm hz)] at h
  refine h.norm.ae_eq (ae_of_all _ fun x => ?_)
  simp [abs_of_pos (halfSpacePoisson_pos hz x)]

/-- **The Poisson integrand is integrable**: `P_z(x − ·) f ∈ L¹` for `f ∈ L²`, `z > 0`, by Hölder
against `P_z ∈ L²`. -/
theorem integrable_halfSpacePoisson_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemLp f 2) {z : ℝ} (hz : 0 < z)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y => halfSpacePoisson n z (x - y) • f y :=
  memLp_one_iff_integrable.1 (((memLp_halfSpacePoisson hz).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).smul hf)

/-- **The Poisson representation of the extension**: for `G ∈ L²` and `z > 0`,
`𝓕⁻(e^{−2π|ξ|z} G)(x) = ∫ P_z(x − y) (𝓕⁻ G)(y) dy`, with `𝓕⁻ G` the `L²` inverse Fourier transform;
paired with each `e ∈ F`, by Plancherel's theorem against `e^{−2πi⟨ξ, x⟩} e^{−2π|ξ|z} e`. -/
theorem halfSpaceExt_eq_integral_poisson {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {G : EuclideanSpace ℝ (Fin n) → F}
    (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceExt G (x, z) = ∫ y, halfSpacePoisson n z (x - y) •
      ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : EuclideanSpace ℝ (Fin n) → F) y := by
  set Ĝ := ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : EuclideanSpace ℝ (Fin n) → F)
  set ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ =>
    (𝐞 (inner ℝ ξ x) : ℂ) * ((rexp (-(2 * π * ‖ξ‖ * z)) : ℝ) : ℂ)
  have hψ : ∀ ξ, ‖ψ ξ‖ = rexp (-(2 * π * ‖ξ‖ * z)) := fun ξ => by
    simp only [ψ, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hψc : Continuous ψ := by
    simp only [ψ, Real.fourierChar_apply]
    fun_prop
  have hL : halfSpaceExt G (x, z) = ∫ ξ, ψ ξ • G ξ := by
    simp only [halfSpaceExt, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [ψ]
    rw [Circle.smul_def, ← Complex.coe_smul, smul_smul]
  have hint : Integrable (fun ξ => ψ ξ • G ξ) :=
    (integrable_exp_smul hG hz).norm.mono' (hψc.aestronglyMeasurable.smul hG.aestronglyMeasurable)
      (ae_of_all _ fun ξ => le_of_eq (by
        rw [norm_smul, hψ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]))
  have hint3 : Integrable (fun y => halfSpacePoisson n z (x - y) • Ĝ y) :=
    integrable_halfSpacePoisson_smul (Lp.memLp _) hz x
  refine ext_inner_left ℂ fun e => ?_
  have hφm : AEStronglyMeasurable (fun ξ => starRingEnd ℂ (ψ ξ) • e) volume :=
    ((Complex.continuous_conj.comp hψc).smul continuous_const).aestronglyMeasurable
  have hφn : ∀ ξ, ‖starRingEnd ℂ (ψ ξ) • e‖ = rexp (-(2 * π * ‖ξ‖ * z)) * ‖e‖ := fun ξ => by
    rw [norm_smul, RCLike.norm_conj, hψ]
  have hφ1 : Integrable (fun ξ => starRingEnd ℂ (ψ ξ) • e) :=
    ((integrable_exp_neg_norm hz).mul_const ‖e‖).mono' hφm
      (ae_of_all _ fun ξ => (hφn ξ).le)
  have hφ2 : MemLp (fun ξ => starRingEnd ℂ (ψ ξ) • e) 2 :=
    ((memLp_exp_neg_norm hz).mul_const ‖e‖).of_le hφm
      (ae_of_all _ fun ξ => by
        rw [hφn, Real.norm_of_nonneg (by positivity)])
  have hφF : ∀ y, 𝓕⁻ (fun ξ => starRingEnd ℂ (ψ ξ) • e) y =
      (halfSpacePoisson n z (x - y) : ℂ) • e := by
    intro y
    rw [Real.fourierInv_eq]
    have h : ∀ ξ : EuclideanSpace ℝ (Fin n), 𝐞 (inner ℝ ξ y) • (starRingEnd ℂ (ψ ξ) • e) =
        (𝐞 (inner ℝ ξ (y - x)) • ((rexp (-(2 * π * ‖ξ‖ * z)) : ℝ) : ℂ)) • e := by
      intro ξ
      simp only [ψ, map_mul, Complex.conj_ofReal, Circle.smul_def, smul_eq_mul, smul_smul]
      rw [← mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv,
        ← AddChar.map_sub_eq_div, inner_sub_right]
    simp_rw [h]
    rw [integral_smul_const, ← Real.fourierInv_eq, fourierInv_exp_neg_norm hz, ← neg_sub,
      halfSpacePoisson_neg]
  calc inner ℂ e (halfSpaceExt G (x, z))
      = ∫ ξ, inner ℂ (starRingEnd ℂ (ψ ξ) • e) (G ξ) := by
        rw [hL, ← integral_inner hint]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only
        rw [inner_smul_right, inner_smul_left, Complex.conj_conj]
    _ = inner ℂ (hφ2.toLp _) (hG.toLp G) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ2.coeFn_toLp, hG.coeFn_toLp] with ξ h1 h2
        rw [h1, h2]
    _ = inner ℂ (𝓕⁻ (hφ2.toLp _) : Lp F 2 volume) (𝓕⁻ (hG.toLp G)) :=
        ((Lp.fourierTransformₗᵢ _ F).symm.inner_map_map (hφ2.toLp _) (hG.toLp G)).symm
    _ = ∫ y, inner ℂ ((halfSpacePoisson n z (x - y) : ℂ) • e) (Ĝ y) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierInv_toLp_ae_eq hφ1 hφ2] with y hy
        rw [hy, hφF]
    _ = ∫ y, inner ℂ e (halfSpacePoisson n z (x - y) • Ĝ y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [inner_smul_left, Complex.conj_ofReal, ← Complex.coe_smul, inner_smul_right]
    _ = inner ℂ e (∫ y, halfSpacePoisson n z (x - y) • Ĝ y) := integral_inner hint3 e

end ClassicalAnalysis
