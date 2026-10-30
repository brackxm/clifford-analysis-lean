/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianLogSobolev
public import CliffordAnalysis.Analysis.Gaussian.GaussianTails


/-!
# Stein's characterization of the Gaussian

A probability measure `μ` on `ℝ` with a first moment is the standard Gaussian `γ` iff
`∫ f′ dμ = ∫ x f(x) dμ(x)` for every bounded `f` with bounded derivative:

* `integral_deriv_eq_integral_id_mul` — **Stein's identity** `∫ f′ dγ = ∫ x f dγ` for `f′` bounded,
  Gaussian integration by parts (`integral_id_mul_comp`);
* `hasDerivAt_charFun_real` — `φ_μ′(t) = ∫ i x e^{itx} dμ(x)` when `μ` has a first moment, by
  differentiation under the integral;
* `eq_gaussianReal_of_stein`, `eq_gaussianReal_iff_stein` — **Stein's characterization**: testing
  the identity on `cos(t·)` and `sin(t·)` gives `φ_μ′ = −t φ_μ`, so `φ_μ(t) e^{t²/2}` is constant,
  `φ_μ(t) = e^{−t²/2}` is the characteristic function of `γ`, and `μ = γ`.
* `steinSolution`, `hasDerivAt_steinSolution`, `abs_integral_Iic_le`, `abs_steinSolution_le`,
  `eq_gaussianReal_of_stein_equation` — **Stein's equation**: for bounded continuous `h`,
  `f_h(x) = φ(x)⁻¹ ∫_{−∞}^x (h − ∫ h dγ) φ` solves `f′ − x f = h − ∫ h dγ` with `|f_h| ≤ 12 sup |h|`
  and `|x f_h(x)| ≤ 2 sup |h|`, by the Mills ratio; so the characterization holds without a moment
  assumption.
* `abs_integral_sub_integral_le_of_stein` — **Stein's bound**: a Stein discrepancy at most `ε` on the
  class `|f| ≤ 12`, `|f′| ≤ 4`, `|x f| ≤ 2` gives `|∫ h dμ − ∫ h dγ| ≤ ε` for continuous `|h| ≤ 1`.
* `abs_integral_gaussianReal_sub_le` — for instance `|∫ h dN(0, v) − ∫ h dγ| ≤ 4 |1 − v|`.
* `eq_gaussianReal_iff_stein_of_ne_zero` — **every Gaussian `N(m, v)`, `v > 0`**: `μ = N(m, v)` iff
  `v ∫ f′ dμ = ∫ (x − m) f(x) dμ(x)`, by the affine change of variables `x ↦ (x − m)/√v`.

Classical (Stein); the moments and the characterizations through them are in
`Analysis/Gaussian/GaussianMoments.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex Polynomial
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- `‖e^{iab}‖ = 1`. -/
theorem norm_cexp_mul_mul_I (a b : ℝ) : ‖cexp ((a : ℂ) * b * I)‖ = 1 := by
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- `d/ds e^{isx} = i x e^{isx}`. -/
theorem hasDerivAt_cexp_mul_mul_I (x s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp ((s : ℂ) * x * I)) ((x * I) * cexp ((s : ℂ) * x * I)) s := by
  have h1 : HasDerivAt (fun z : ℂ => z * ((x : ℂ) * I)) ((x : ℂ) * I) ((s : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id (s : ℂ)).mul_const ((x : ℂ) * I)
  have h2 := h1.cexp.comp_ofReal
  convert h2 using 1
  · funext r; ring_nf
  · ring_nf

/-- **The derivative of the characteristic function**: `φ_μ′(t) = ∫ i x e^{itx} dμ(x)` for `μ` with a
first moment. -/
theorem hasDerivAt_charFun_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : Integrable (fun x : ℝ => x) μ) (t : ℝ) :
    HasDerivAt (fun t => charFun μ t) (∫ x, (x * I) * cexp (t * x * I) ∂μ) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t)
    (F := fun (s : ℝ) (x : ℝ) => cexp ((s : ℂ) * x * I))
    (F' := fun (s : ℝ) (x : ℝ) => ((x : ℂ) * I) * cexp ((s : ℂ) * x * I))
    (bound := fun x => |x|) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun (s : ℝ) =>
      (by fun_prop : Continuous fun x : ℝ => cexp ((s : ℂ) * x * I)).aestronglyMeasurable)
    (Integrable.of_bound (C := 1) (by fun_prop : Continuous fun x : ℝ => cexp ((t : ℂ) * x * I)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_cexp_mul_mul_I t x).le))
    ((by fun_prop : Continuous fun x : ℝ => ((x : ℂ) * I) * cexp ((t : ℂ) * x * I)).aestronglyMeasurable)
    (ae_of_all _ fun x (s : ℝ) _ => by
      rw [norm_mul, norm_cexp_mul_mul_I, mul_one, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs])
    hX.abs
    (ae_of_all _ fun x (s : ℝ) _ => hasDerivAt_cexp_mul_mul_I x s)
  have e : (fun t : ℝ => charFun μ t) = fun (s : ℝ) => ∫ x, cexp ((s : ℂ) * x * I) ∂μ := by
    funext s; rw [charFun_apply_real]
  rw [e]
  exact h.2

/-- `e^{iab} = cos(ab) + i sin(ab)`. -/
theorem cexp_mul_mul_I_eq (a b : ℝ) :
    cexp ((a : ℂ) * b * I) = (Real.cos (a * b) : ℂ) + (Real.sin (a * b) : ℂ) * I := by
  rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Stein's lemma, the hard direction**: a probability measure `μ` on `ℝ` with a first moment and
`∫ f′ dμ = ∫ x f(x) dμ(x)` for every bounded `f` with bounded derivative is `γ`; testing on `cos(t·)`,
`sin(t·)` gives `φ′ = −t φ` for the characteristic function, so `φ(t) = e^{−t²/2}`. -/
theorem eq_gaussianReal_of_stein {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : Integrable (fun x : ℝ => x) μ)
    (hS : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f' x| ≤ C) →
      (∀ x, |f x| ≤ C) → ∫ x, f' x ∂μ = ∫ x, x * f x ∂μ) :
    μ = γ := by
  -- `φ′ = −t φ`
  have hcos_int : ∀ t : ℝ, Integrable (fun x : ℝ => Real.cos (t * x)) μ := fun t =>
    Integrable.of_bound (C := 1) (by fun_prop : Continuous fun x : ℝ => Real.cos (t * x)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : ∀ t : ℝ, Integrable (fun x : ℝ => Real.sin (t * x)) μ := fun t =>
    Integrable.of_bound (C := 1) (by fun_prop : Continuous fun x : ℝ => Real.sin (t * x)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hxcos : ∀ t : ℝ, Integrable (fun x : ℝ => x * Real.cos (t * x)) μ := fun t =>
    (hX.mul_bdd (c := 1) (by fun_prop : Continuous fun x : ℝ => Real.cos (t * x)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  have hxsin : ∀ t : ℝ, Integrable (fun x : ℝ => x * Real.sin (t * x)) μ := fun t =>
    (hX.mul_bdd (c := 1) (by fun_prop : Continuous fun x : ℝ => Real.sin (t * x)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
  have hcosS : ∀ t : ℝ, ∫ x, -(Real.sin (t * x) * t) ∂μ = ∫ x, x * Real.cos (t * x) ∂μ := fun t =>
    hS (fun x => Real.cos (t * x)) (fun x => -(Real.sin (t * x) * t)) (|t| + 1)
      (fun x => by
        have := ((hasDerivAt_id x).const_mul t).cos
        simpa [mul_comm] using this)
      (fun x => by
        rw [abs_neg, abs_mul]
        nlinarith [Real.abs_sin_le_one (t * x), abs_nonneg t, abs_nonneg (Real.sin (t * x))])
      (fun x => by linarith [Real.abs_cos_le_one (t * x), abs_nonneg t])
  have hsinS : ∀ t : ℝ, ∫ x, Real.cos (t * x) * t ∂μ = ∫ x, x * Real.sin (t * x) ∂μ := fun t =>
    hS (fun x => Real.sin (t * x)) (fun x => Real.cos (t * x) * t) (|t| + 1)
      (fun x => by
        have := ((hasDerivAt_id x).const_mul t).sin
        simpa [mul_comm] using this)
      (fun x => by
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one (t * x), abs_nonneg t, abs_nonneg (Real.cos (t * x))])
      (fun x => by linarith [Real.abs_sin_le_one (t * x), abs_nonneg t])
  have hφ : ∀ t : ℝ, charFun μ t = ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) +
      ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) * I := fun t => by
    rw [charFun_apply_real]
    simp_rw [cexp_mul_mul_I_eq]
    rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    · exact (hcos_int t).ofReal
    · exact (hsin_int t).ofReal.mul_const I
  have hderiv : ∀ t : ℝ, ∫ x, (x * I) * cexp (t * x * I) ∂μ = -(t : ℂ) * charFun μ t := fun t => by
    have e : ∀ x : ℝ, ((x : ℂ) * I) * cexp ((t : ℂ) * x * I) =
        ((x * Real.cos (t * x) : ℝ) : ℂ) * I - ((x * Real.sin (t * x) : ℝ) : ℂ) := fun x => by
      rw [cexp_mul_mul_I_eq]; push_cast; ring_nf; rw [I_sq]; ring
    simp_rw [e]
    rw [integral_sub, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, ← hcosS t, ← hsinS t,
      integral_neg, integral_mul_const, integral_mul_const, hφ t]
    · push_cast; ring
    · exact (hxcos t).ofReal.mul_const I
    · exact (hxsin t).ofReal
  -- `φ(t) e^{t²/2}` is constant
  set ψ : ℝ → ℂ := fun t => charFun μ t * cexp ((t : ℂ) ^ 2 / 2)
  have hψd : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t => by
    have h1 := hasDerivAt_charFun_real hX t
    rw [hderiv t] at h1
    have h2 : HasDerivAt (fun t : ℝ => cexp ((t : ℂ) ^ 2 / 2)) (cexp ((t : ℂ) ^ 2 / 2) * t) t := by
      have h3 : HasDerivAt (fun z : ℂ => z ^ 2 / 2) (t : ℂ) (t : ℂ) := by
        have := ((hasDerivAt_pow 2 (t : ℂ)).div_const 2)
        convert this using 1; push_cast; ring
      exact h3.cexp.comp_ofReal
    convert h1.mul h2 using 1
    ring
  have hψc : ∀ t, ψ t = ψ 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hψd s).differentiableAt) (fun s => (hψd s).deriv) t 0
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  -- conclusion
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h := hψc t
  rw [hψ0] at h
  simp only [ψ] at h
  rw [charFun_gaussianReal]
  have hne : cexp ((t : ℂ) ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
  have : charFun μ t = cexp (-((t : ℂ) ^ 2 / 2)) := by
    rw [Complex.exp_neg]; exact eq_inv_of_mul_eq_one_left h
  rw [this]
  congr 1
  push_cast; ring

/-- **Stein's identity**: `∫ f′ dγ = ∫ x f(x) dγ(x)` for `f` with bounded derivative. -/
theorem integral_deriv_eq_integral_id_mul {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ}
    (hC : ∀ x, |f' x| ≤ C) : ∫ x, f' x ∂γ = ∫ x, x * f x ∂γ := by
  simpa using (integral_id_mul_comp hd hC 0 1).symm

/-- **Stein's characterization of the Gaussian**: a probability measure `μ` on `ℝ` with a first moment
is `γ` iff `∫ f′ dμ = ∫ x f(x) dμ(x)` for every bounded `f` with bounded derivative. -/
theorem eq_gaussianReal_iff_stein {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : Integrable (fun x : ℝ => x) μ) :
    μ = γ ↔ ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f' x| ≤ C) →
      (∀ x, |f x| ≤ C) → ∫ x, f' x ∂μ = ∫ x, x * f x ∂μ := by
  refine ⟨?_, eq_gaussianReal_of_stein hX⟩
  rintro rfl f f' C hd hC -
  exact integral_deriv_eq_integral_id_mul hd hC

/-- **The solution of Stein's equation** `f′ − x f = h − ∫ h dγ`:
`f_h(x) = φ(x)⁻¹ ∫_{−∞}^x (h − ∫ h dγ) φ`, `φ` the standard Gaussian density. -/
def steinSolution (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 x)⁻¹ * ∫ t in Iic x, (h t - ∫ s, h s ∂γ) * gaussianPDFReal 0 1 t

/-- `f_h′ = x f_h + h − ∫ h dγ` for bounded continuous `h`. -/
theorem hasDerivAt_steinSolution {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (x : ℝ) : HasDerivAt (steinSolution h)
      (x * steinSolution h x + (h x - ∫ s, h s ∂γ)) x := by
  set c := ∫ s, h s ∂γ
  set G : ℝ → ℝ := fun t => (h t - c) * gaussianPDFReal 0 1 t
  have hφc : Continuous (gaussianPDFReal 0 1) := continuous_gaussianPDFReal_zero_one
  have hGc : Continuous G := (hc.sub continuous_const).mul hφc
  have hGi : Integrable G := by
    refine Integrable.bdd_mul (c := M + |c|) (integrable_gaussianPDFReal 0 1)
      (hc.sub continuous_const).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hM t])
  set J : ℝ → ℝ := fun y => ∫ t in Iic y, G t
  have hJ : ∀ y, J y = J 0 + ∫ t in (0 : ℝ)..y, G t := fun y => by
    rw [← intervalIntegral.integral_Iic_sub_Iic hGi.integrableOn hGi.integrableOn]; ring
  have hJd : HasDerivAt J (G x) x := by
    rw [show J = fun y => J 0 + ∫ t in (0 : ℝ)..y, G t from funext hJ]
    exact (intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_add _
  have hφ0 : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hinv : HasDerivAt (fun y => (gaussianPDFReal 0 1 y)⁻¹) (x / gaussianPDFReal 0 1 x) x := by
    have := (hasDerivAt_gaussianPDFReal_zero_one x).inv hφ0
    convert this using 1
    field_simp
  have := hinv.mul hJd
  convert this using 1
  · funext y; rfl
  · simp only [steinSolution, G, J, c]
    field_simp

/-- `γ(r, ∞)/φ(r) ≤ 6` for `r ≥ 0`, and `r γ(r, ∞) ≤ φ(r)`. -/
theorem measureReal_gaussianReal_Ioi_le_six {r : ℝ} (hr : 0 ≤ r) :
    (γ).real (Ioi r) ≤ 6 * gaussianPDFReal 0 1 r := by
  rcases le_or_gt 1 r with h1 | h1
  · have := measureReal_gaussianReal_Ioi_le (by linarith : 0 < r)
    have hφ := gaussianPDFReal_pos 0 1 r one_ne_zero
    calc (γ).real (Ioi r) ≤ gaussianPDFReal 0 1 r / r := this
      _ ≤ gaussianPDFReal 0 1 r / 1 := div_le_div_of_nonneg_left hφ.le one_pos h1
      _ ≤ 6 * gaussianPDFReal 0 1 r := by linarith
  · have hle : (γ).real (Ioi r) ≤ 1 := measureReal_le_one
    have hφ1 : 1 / 6 ≤ gaussianPDFReal 0 1 r := by
      rw [gaussianPDFReal_zero_one]
      have he : rexp (-(1 : ℝ) / 2) ≤ rexp (-(r ^ 2) / 2) := Real.exp_le_exp.2 (by nlinarith)
      have hs : √(2 * π) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_le_four]
      have he2 : 1 / 2 ≤ rexp (-(1 : ℝ) / 2) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / 2); linarith
      have hpos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      rw [le_inv_mul_iff₀ hpos]
      nlinarith
    linarith

/-- **The tail bound**: `|∫_{−∞}^x (h − ∫ h dγ) φ| ≤ 2M γ(|x|, ∞)` for `|h| ≤ M`. -/
theorem abs_integral_Iic_le {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (x : ℝ) :
    |∫ t in Iic x, (h t - ∫ s, h s ∂γ) * gaussianPDFReal 0 1 t| ≤ 2 * M * (γ).real (Ioi |x|) := by
  set c := ∫ s, h s ∂γ
  set G : ℝ → ℝ := fun t => (h t - c) * gaussianPDFReal 0 1 t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hcM : |c| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun t => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hM t
  have hGb : ∀ t, |G t| ≤ 2 * M * gaussianPDFReal 0 1 t := fun t => by
    simp only [G]
    rw [abs_mul, abs_of_pos (gaussianPDFReal_pos 0 1 t one_ne_zero)]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_pos 0 1 t one_ne_zero).le
    linarith [abs_sub (h t) c, hM t]
  have hGi : Integrable G := by
    refine Integrable.bdd_mul (c := M + |c|) (integrable_gaussianPDFReal 0 1)
      (hc.sub continuous_const).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hM t])
  have hφi := integrable_gaussianPDFReal 0 1
  have hset : ∀ S : Set ℝ, MeasurableSet S →
      |∫ t in S, G t| ≤ 2 * M * ∫ t in S, gaussianPDFReal 0 1 t := fun S hS => by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on hGi.integrableOn.abs
      (hφi.integrableOn.const_mul _) hS fun t _ => hGb t)
  have hG0 : ∫ t, G t = 0 := by
    have hhi : Integrable h γ := Integrable.of_bound (C := M) hc.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hM t)
    have := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := fun t => h t - c)
      one_ne_zero
    simp only [smul_eq_mul] at this
    have hc' : ∫ t, (h t - c) ∂γ = 0 := by
      rw [integral_sub hhi (integrable_const _)]; simp [c]
    rw [hc'] at this
    simp only [G]
    rw [show (fun t => (h t - c) * gaussianPDFReal 0 1 t) =
      fun t => gaussianPDFReal 0 1 t * (h t - c) from funext fun t => mul_comm _ _, ← this]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := x) hGi.integrableOn hGi.integrableOn
    rw [hG0] at hsplit
    rw [show ∫ t in Iic x, G t = -∫ t in Ioi x, G t by linarith, abs_neg, measureReal_gaussianReal_Ioi]
    exact hset _ measurableSet_Ioi
  · rw [abs_of_neg hx, measureReal_gaussianReal_Ioi]
    refine (hset _ measurableSet_Iic).trans_eq ?_
    congr 1
    rw [← integral_comp_neg_Iic]
    simp_rw [gaussianPDFReal_zero_one_neg]

/-- **The bounds of Stein's solution**: `|f_h| ≤ 12M` and `|x f_h(x)| ≤ 2M` for `|h| ≤ M`. -/
theorem abs_steinSolution_le {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (x : ℝ) : |steinSolution h x| ≤ 12 * M ∧ |x * steinSolution h x| ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hT := abs_integral_Iic_le hc hM x
  have hf : |steinSolution h x| ≤ 2 * M * (γ).real (Ioi |x|) / gaussianPDFReal 0 1 x := by
    rw [steinSolution, abs_mul, abs_inv, abs_of_pos hφ, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hT hφ.le
  refine ⟨hf.trans ?_, ?_⟩
  · rw [div_le_iff₀ hφ]
    have := measureReal_gaussianReal_Ioi_le_six (abs_nonneg x)
    rw [gaussianPDFReal_zero_one_abs] at this
    nlinarith
  · rw [abs_mul]
    rcases eq_or_ne x 0 with h0 | h0
    · simp [h0]; positivity
    · have hx : 0 < |x| := abs_pos.2 h0
      have hmills := measureReal_gaussianReal_Ioi_le hx
      rw [gaussianPDFReal_zero_one_abs, le_div_iff₀ hx] at hmills
      calc |x| * |steinSolution h x| ≤ |x| * (2 * M * (γ).real (Ioi |x|) / gaussianPDFReal 0 1 x) :=
            mul_le_mul_of_nonneg_left hf (abs_nonneg _)
        _ = 2 * M * ((γ).real (Ioi |x|) * |x|) / gaussianPDFReal 0 1 x := by ring
        _ ≤ 2 * M * gaussianPDFReal 0 1 x / gaussianPDFReal 0 1 x := by gcongr
        _ = 2 * M := by field_simp

/-- **Stein's characterization through Stein's equation**, without a moment assumption: a probability
measure `μ` on `ℝ` with `∫ f′ dμ = ∫ x f(x) dμ(x)` for every bounded `f` with bounded derivative is
`γ`. For bounded continuous `h`, Stein's solution `f_h` and `x f_h` are bounded, so
`∫ h dμ − ∫ h dγ = ∫ (f_h′ − x f_h) dμ = 0`. -/
theorem eq_gaussianReal_of_stein_equation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hS : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f' x| ≤ C) →
      (∀ x, |f x| ≤ C) → ∫ x, f' x ∂μ = ∫ x, x * f x ∂μ) :
    μ = γ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  set h : ℝ → ℝ := fun x => g x
  have hc : Continuous h := g.continuous
  set M := ‖g‖
  have hM : ∀ x, |h x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x
  have hM0 : 0 ≤ M := norm_nonneg _
  set c := ∫ s, h s ∂γ
  have hcM : |c| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun t => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hM t
  set f := steinSolution h
  have hd := hasDerivAt_steinSolution hc hM
  have hb := abs_steinSolution_le hc hM
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 := hS f (fun x => x * f x + (h x - c)) (12 * M) hd
    (fun x => by
      refine (abs_add_le _ _).trans ?_
      linarith [(hb x).2, abs_sub (h x) c, hM x])
    (fun x => (hb x).1)
  have hi1 : Integrable (fun x => x * f x) μ := Integrable.of_bound (C := 2 * M)
    (continuous_id.mul hfc).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (hb x).2)
  have hi2 : Integrable (fun x => h x - c) μ := Integrable.of_bound (C := M + |c|)
    (hc.sub continuous_const).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hM x]))
  rw [integral_add hi1 hi2] at h1
  have h2 : ∫ x, (h x - c) ∂μ = 0 := by linarith
  rw [integral_sub (Integrable.of_bound (C := M) hc.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)) (integrable_const _)] at h2
  have hconst : ∫ _x, c ∂μ = c := by simp
  rw [hconst] at h2
  change ∫ x, h x ∂μ = c
  linarith

/-- **Stein's bound**: if the Stein discrepancy `|∫ f′ dμ − ∫ x f dμ|` is at most `ε` on the class
`|f| ≤ 12`, `|f′| ≤ 4`, `|x f| ≤ 2`, then `|∫ h dμ − ∫ h dγ| ≤ ε` for every continuous `h` with
`|h| ≤ 1`, by Stein's equation. -/
theorem abs_integral_sub_integral_le_of_stein {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ}
    (hS : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f x| ≤ 12) → (∀ x, |f' x| ≤ 4) →
      (∀ x, |x * f x| ≤ 2) → |∫ x, f' x ∂μ - ∫ x, x * f x ∂μ| ≤ ε)
    {h : ℝ → ℝ} (hc : Continuous h) (hM : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂γ| ≤ ε := by
  set c := ∫ s, h s ∂γ
  have hcM : |c| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun t => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hM t
  set f := steinSolution h
  have hd := hasDerivAt_steinSolution hc hM
  have hb := abs_steinSolution_le hc hM
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 := hS f (fun x => x * f x + (h x - c)) hd (fun x => by simpa using (hb x).1)
    (fun x => by
      refine (abs_add_le _ _).trans ?_
      linarith [(hb x).2, abs_sub (h x) c, hM x])
    (fun x => by simpa using (hb x).2)
  have hi1 : Integrable (fun x => x * f x) μ := Integrable.of_bound (C := 2 * 1)
    (continuous_id.mul hfc).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (hb x).2)
  have hhi : Integrable h μ := Integrable.of_bound (C := 1) hc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hi2 : Integrable (fun x => h x - c) μ := hhi.sub (integrable_const c)
  rw [integral_add hi1 hi2, integral_sub hhi (integrable_const c)] at h1
  have hconst : ∫ _x, c ∂μ = c := by simp
  rw [hconst, add_sub_cancel_left] at h1
  exact h1

/-- **Stein's characterization of `N(m, v)`**, `v > 0`: a probability measure `μ` on `ℝ` with a first
moment is `N(m, v)` iff `v ∫ f′ dμ = ∫ (x − m) f(x) dμ(x)` for every bounded `f` with bounded
derivative. -/
theorem eq_gaussianReal_iff_stein_of_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : Integrable (fun x : ℝ => x) μ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    μ = gaussianReal m v ↔ ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) →
      (∀ x, |f' x| ≤ C) → (∀ x, |f x| ≤ C) → v * ∫ x, f' x ∂μ = ∫ x, (x - m) * f x ∂μ := by
  set σ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  set T : ℝ → ℝ := fun x => (x - m) / σ
  set A : ℝ → ℝ := fun y => m + σ * y
  have hAT : A ∘ T = id := funext fun x => by simp only [Function.comp, A, T, id]; field_simp; ring
  have hT : Measurable T := by fun_prop
  have hA : Measurable A := by fun_prop
  set ν := μ.map T
  have : IsProbabilityMeasure ν := inferInstance
  have hμ : μ = ν.map A := by rw [Measure.map_map hA hT, hAT, Measure.map_id]
  constructor
  · rintro rfl f f' C hd hC -
    have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    rw [integral_gaussianReal_eq hm', integral_gaussianReal_eq (h := fun x => (x - m) * f x)
      ((measurable_id.sub_const m).mul hfc.measurable)]
    have h := integral_id_mul_comp hd hC m σ
    simp only [add_sub_cancel_left]
    simp_rw [mul_assoc]
    rw [integral_const_mul, h, ← mul_assoc, ← sq, hσ2]
  · intro hS
    have hXν : Integrable (fun y : ℝ => y) ν := by
      rw [integrable_map_measure (by fun_prop) hT.aemeasurable]
      exact ((hX.sub (integrable_const m)).div_const σ)
    suffices hν : ν = γ by rw [hμ, hν, ← gaussianReal_eq_map]
    refine eq_gaussianReal_of_stein hXν fun g g' C hd hC hg => ?_
    have hm' : Measurable g' := (funext fun x => (hd x).deriv.symm : g' = deriv g) ▸ measurable_deriv g
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    have hdf : ∀ x, HasDerivAt (fun x => g (T x)) (g' (T x) / σ) x := fun x => by
      convert (hd (T x)).comp x (((hasDerivAt_id x).sub_const m).div_const σ) using 1
      · rfl
      · ring
    have h := hS (fun x => g (T x)) (fun x => g' (T x) / σ) (max C (C / σ)) hdf
      (fun x => by
        rw [abs_div, abs_of_pos hσ]
        exact (div_le_div_of_nonneg_right (hC _) hσ.le).trans (le_max_right _ _))
      (fun x => (hg _).trans (le_max_left _ _))
    rw [integral_map hT.aemeasurable hm'.aestronglyMeasurable,
      integral_map (f := fun y => y * g y) hT.aemeasurable (by fun_prop)]
    have e : ∀ x, (x - m) * g (T x) = σ * (T x * g (T x)) := fun x => by
      simp only [T]; field_simp
    simp_rw [e] at h
    rw [integral_const_mul, integral_div, ← hσ2] at h
    have : σ * ∫ x, g' (T x) ∂μ = σ * ∫ x, T x * g (T x) ∂μ := by
      have h' : σ ^ 2 * ((∫ x, g' (T x) ∂μ) / σ) = σ * ∫ x, g' (T x) ∂μ := by field_simp
      rw [← h', h]
    exact mul_left_cancel₀ hσ.ne' this

/-- **Gaussians of nearby variance are close**: `|∫ h dN(0, v) − ∫ h dγ| ≤ 4 |1 − v|` for every
continuous `h` with `|h| ≤ 1`, by Stein's bound, as the Stein discrepancy of `N(0, v)` is
`(1 − v) ∫ f′ dN(0, v)`. -/
theorem abs_integral_gaussianReal_sub_le (v : ℝ≥0) {h : ℝ → ℝ} (hc : Continuous h)
    (hM : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂(gaussianReal 0 v) - ∫ x, h x ∂γ| ≤ 4 * |1 - (v : ℝ)| := by
  refine abs_integral_sub_integral_le_of_stein (fun f f' hd hf hf' _ => ?_) hc hM
  have hint : |∫ x, f' x ∂(gaussianReal 0 v)| ≤ 4 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 4) (ae_of_all _ fun t => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hf' t
  have key : ∫ x, f' x ∂(gaussianReal 0 v) - ∫ x, x * f x ∂(gaussianReal 0 v) =
      (1 - v) * ∫ x, f' x ∂(gaussianReal 0 v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [gaussianReal_zero_var]
    · have hS := (eq_gaussianReal_iff_stein_of_ne_zero (μ := gaussianReal 0 v)
        ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl) 0 hv).1 rfl
        f f' 12 hd (fun x => (hf' x).trans (by norm_num)) hf
      simp only [sub_zero] at hS
      rw [← hS]; ring
  rw [key, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hint (abs_nonneg _)

end CliffordAnalysis
