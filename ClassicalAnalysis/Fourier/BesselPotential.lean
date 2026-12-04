/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.MacdonaldFunction
public import ClassicalAnalysis.Fourier.UnitaryFourier

/-!
# The Fourier transform of `(1 + |x|²)^{−s}` times a homogeneous function

Clifford-free.  With `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` on `ℝᵐ`, valued in a complex Banach space: if `Q`
is continuous, homogeneous of degree `d` and the Gaussian `e^{−|x|²/2} Q` has the Hecke transform
`(2π)^{m/2} (−i)^d e^{−|u|²/2} Q(u)`, then for `s > (m + d)/2` and `u ≠ 0`

`∫ e^{−i⟨x, u⟩} (1 + |x|²)^{−s} Q(x) dx = (−i)^d (2π)^{m/2} 2^{1−s}/Γ(s) |u|^{s−m/2−d} K_{m/2+d−s}(|u|) Q(u)`

(`integral_cexp_smul_one_add_sq_rpow_smul`), [BDeSS04b, §§4.2, 5.2, pp. 16, 24–26].  The proof is
Gaussian subordination: `(1 + |x|²)^{−s} = Γ(s)⁻¹ ∫₀^∞ τ^{s−1} e^{−τ} e^{−τ|x|²} dτ`, Fubini, the
dilated Hecke transform `(2π)^{m/2} (2τ)^{−m/2−d} (−i)^d e^{−|u|²/(4τ)} Q(u)`
(`integral_cexp_smul_exp_neg_mul_smul`) and the Bessel–Laplace integral of `K`.  The cases used are
`Q = 1` (`d = 0`) and `Q` a (Clifford-valued) solid harmonic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

local notation "E" => EuclideanSpace ℝ (Fin m)

omit [CompleteSpace G] in
/-- **The dilated Hecke transform**: if `e^{−|y|²/2} Q` has the transform
`(2π)^{m/2} (−i)^d e^{−|v|²/2} Q(v)` and `Q` is homogeneous of degree `d`, then
`∫ e^{−i⟨x, u⟩} e^{−τ|x|²} Q(x) dx = (2π)^{m/2} (2τ)^{−m/2−d} (−i)^d e^{−|u|²/(4τ)} Q(u)`, `τ > 0`. -/
theorem integral_cexp_smul_exp_neg_mul_smul {Q : E → G} {d : ℕ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Q (c • x) = (c ^ d : ℝ) • Q x)
    (hgauss : ∀ v : E, ∫ y : E, Complex.exp (-(Complex.I * ⟪y, v⟫)) • (Real.exp (-(‖y‖ ^ 2) / 2) • Q y) =
      ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ d * (Real.exp (-(‖v‖ ^ 2) / 2) : ℂ)) • Q v)
    {τ : ℝ} (hτ : 0 < τ) (u : E) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) • (Real.exp (-(τ * ‖x‖ ^ 2)) • Q x) =
      ((((2 * π) ^ ((m : ℝ) / 2) * (2 * τ) ^ (-((m : ℝ) / 2) - d) * Real.exp (-(‖u‖ ^ 2 / (4 * τ))) : ℝ) :
        ℂ) * (-Complex.I) ^ d) • Q u := by
  set R : ℝ := √(2 * τ) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRR : R ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  set f : E → G := fun y => Complex.exp (-(Complex.I * ⟪y, R⁻¹ • u⟫)) •
    (Real.exp (-(‖y‖ ^ 2) / 2) • Q y) with hf
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure E)) f R
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hR0 m)] at h
  have hpt : ∀ x : E, f (R • x) = ((R ^ d : ℝ) : ℂ) • (Complex.exp (-(Complex.I * ⟪x, u⟫)) •
      (Real.exp (-(τ * ‖x‖ ^ 2)) • Q x)) := fun x => by
    simp only [hf]
    rw [hhom R hR0, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR0,
      mul_pow, hRR]
    have e1 : (starRingEnd ℝ) R * (R⁻¹ * ⟪x, u⟫) = ⟪x, u⟫ := by
      rw [conj_trivial, ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
    rw [e1, show -(2 * τ * ‖x‖ ^ 2) / 2 = -(τ * ‖x‖ ^ 2) by ring]
    simp only [← Complex.coe_smul, smul_smul]
    congr 1
    ring
  simp only [hpt] at h
  rw [integral_smul, hgauss] at h
  have hRd : ((R ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hR0 d).ne'
  have hQu : Q (R⁻¹ • u) = ((R⁻¹ ^ d : ℝ)) • Q u := hhom _ (inv_pos.2 hR0) u
  rw [hQu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0), mul_pow, inv_pow, hRR] at h
  have hI := congrArg (fun z : G => (((R ^ d : ℝ) : ℂ))⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ hRd, one_smul] at hI
  rw [hI]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  have hRm : R ^ m ≠ 0 := (pow_pos hR0 m).ne'
  have e2 : (2 * τ) ^ (-((m : ℝ) / 2) - d) = (R ^ m)⁻¹ * ((R ^ d)⁻¹ * (R ^ d)⁻¹) := by
    have h3 : (R ^ m)⁻¹ * ((R ^ d)⁻¹ * (R ^ d)⁻¹) = R ^ ((-(m : ℝ)) + (-(d : ℝ) + -(d : ℝ))) := by
      rw [Real.rpow_add hR0, Real.rpow_add hR0, Real.rpow_neg hR0.le, Real.rpow_neg hR0.le,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [h3, ← hRR, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le]
    push_cast; ring_nf
  have hexp : -((2 * τ)⁻¹ * ‖u‖ ^ 2) / 2 = -(‖u‖ ^ 2 / (4 * τ)) := by field_simp; ring
  rw [e2, hexp]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  push_cast
  simp only [inv_pow]
  field_simp

/-- `(1 + t²)^{−a} ≤ 2^a (1 + t)^{−2a}` for `a ≥ 0`. -/
theorem one_add_sq_rpow_neg_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ (-a) ≤ 2 ^ a * (1 + t) ^ (-(2 * a)) := by
  have h1 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
  have hA : 0 < (1 + t ^ 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
  have hB : 0 < (1 + t) ^ (2 * a) := Real.rpow_pos_of_pos (by positivity) _
  have key : (1 + t) ^ (2 * a) ≤ 2 ^ a * (1 + t ^ 2) ^ a := by
    rw [Real.rpow_mul (by positivity), ← Real.mul_rpow two_pos.le (by positivity)]
    gcongr
    rw [Real.rpow_two]; exact h1
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ hB, inv_mul_eq_div, div_le_iff₀ hA]
  linarith

/-- `x ↦ (1 + |x|²)^{−s} |x|^d` is integrable on `ℝᵐ` for `2s > m + d`. -/
theorem integrable_one_add_sq_rpow_mul_pow {d : ℕ} {s : ℝ} (hs : ((m : ℝ) + d) / 2 < s) :
    Integrable fun x : E => (1 + ‖x‖ ^ 2) ^ (-s) * ‖x‖ ^ d := by
  have ha : 0 ≤ s - d / 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hint := (integrable_one_add_norm (μ := (volume : Measure E)) (r := 2 * (s - d / 2))
    (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul (2 ^ (s - d / 2))
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hx := norm_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ d ≤ (1 + ‖x‖ ^ 2) ^ ((d : ℝ) / 2) := by
    have e : ‖x‖ ^ d = (‖x‖ ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx, ← Real.rpow_natCast ‖x‖ d]
      push_cast; ring_nf
    rw [e]
    gcongr
    linarith
  calc (1 + ‖x‖ ^ 2) ^ (-s) * ‖x‖ ^ d ≤ (1 + ‖x‖ ^ 2) ^ (-s) * (1 + ‖x‖ ^ 2) ^ ((d : ℝ) / 2) := by
        gcongr
    _ = (1 + ‖x‖ ^ 2) ^ (-(s - d / 2)) := by rw [← Real.rpow_add (by positivity)]; ring_nf
    _ ≤ 2 ^ (s - d / 2) * (1 + ‖x‖) ^ (-(2 * (s - d / 2))) := one_add_sq_rpow_neg_le ha _ hx

/-- `∫₀^∞ τ^{s−1} e^{−τ} e^{−τa} dτ = Γ(s) (1 + a)^{−s}`, `a ≥ 0`. -/
theorem integral_rpow_mul_exp_neg_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * a)) = Gamma s * (1 + a) ^ (-s) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs (r := 1 + a) (by linarith)
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * a)) =
      τ ^ (s - 1) * Real.exp (-((1 + a) * τ)) := fun τ _ => by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, h, Real.div_rpow zero_le_one (by linarith),
    Real.one_rpow, Real.rpow_neg (by linarith)]
  ring

/-- **The Fourier transform of `(1 + |x|²)^{−s} Q`** for `Q` continuous, homogeneous of degree `d`,
with the Hecke transform of `e^{−|x|²/2} Q`: for `s > (m + d)/2` and `u ≠ 0`,
`∫ e^{−i⟨x, u⟩} (1 + |x|²)^{−s} Q(x) dx
  = (−i)^d (2π)^{m/2} 2^{1−s}/Γ(s) |u|^{s−m/2−d} K_{m/2+d−s}(|u|) Q(u)`. -/
theorem integral_cexp_smul_one_add_sq_rpow_smul {Q : E → G} {d : ℕ} (hQc : Continuous Q)
    {C : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ C * ‖x‖ ^ d)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Q (c • x) = (c ^ d : ℝ) • Q x)
    (hgauss : ∀ v : E, ∫ y : E, Complex.exp (-(Complex.I * ⟪y, v⟫)) • (Real.exp (-(‖y‖ ^ 2) / 2) • Q y) =
      ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ d * (Real.exp (-(‖v‖ ^ 2) / 2) : ℂ)) • Q v)
    {s : ℝ} (hs : ((m : ℝ) + d) / 2 < s) {u : E} (hu : u ≠ 0) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((1 + ‖x‖ ^ 2) ^ (-s) • Q x) =
      (((-Complex.I) ^ d * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 - s) / Gamma s * ‖u‖ ^ (s - m / 2 - d) *
        macdonaldK (m / 2 + d - s) ‖u‖ : ℝ) : ℂ))) • Q u := by
  have hs0 : 0 < s := by
    have : (0 : ℝ) ≤ m + d := by positivity
    linarith
  have hGs : 0 < Gamma s := Gamma_pos_of_pos hs0
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  set H : ℝ × E → G := fun p => Real.exp (-p.1) • (Complex.exp (-(Complex.I * ⟪p.2, u⟫)) •
    (Real.exp (-(p.1 * ‖p.2‖ ^ 2)) • Q p.2)) with hH
  have hHc : Continuous H :=
    Continuous.smul (f := fun p : ℝ × E => Real.exp (-p.1)) (by fun_prop)
      (Continuous.smul (Complex.continuous_exp.comp (by fun_prop))
      (Continuous.smul (f := fun p : ℝ × E => Real.exp (-(p.1 * ‖p.2‖ ^ 2))) (by fun_prop)
        (hQc.comp continuous_snd)))
  set F : ℝ → E → G := fun τ x => τ ^ (s - 1) • H (τ, x) with hF
  have hFx : ∀ τ x, F τ x = (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2))) •
      (Complex.exp (-(Complex.I * ⟪x, u⟫)) • Q x) := fun τ x => by
    simp only [hF, hH]
    rw [smul_smul, smul_comm (Complex.exp _) (Real.exp _) (Q x), smul_smul]
  have hFx' : ∀ τ x, F τ x = (τ ^ (s - 1) * Real.exp (-τ)) •
      (Complex.exp (-(Complex.I * ⟪x, u⟫)) • (Real.exp (-(τ * ‖x‖ ^ 2)) • Q x)) := fun τ x => by
    simp only [hF, hH, smul_smul]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    refine AEStronglyMeasurable.smul (f := fun p : ℝ × E => p.1 ^ (s - 1)) ?_ hHc.aestronglyMeasurable
    exact (Measurable.pow_const (f := fun p : ℝ × E => p.1) measurable_fst (s - 1)).aestronglyMeasurable
  have hnormF : ∀ τ ∈ Ioi (0 : ℝ), ∀ x : E, ‖F τ x‖ =
      τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2)) * ‖Q x‖ := fun τ hτ x => by
    have hτ : (0 : ℝ) < τ := hτ
    rw [hFx, norm_smul, norm_smul, norm_cexp_neg_I_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hval : ∀ x : E, ∫ τ in Ioi (0 : ℝ), ‖F τ x‖ = Gamma s * ((1 + ‖x‖ ^ 2) ^ (-s) * ‖Q x‖) := by
    intro x
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => hnormF τ hτ x), integral_mul_const,
      integral_rpow_mul_exp_neg_mul_exp_neg_mul hs0 (sq_nonneg _)]
    ring
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have h2 : IntegrableOn (fun τ : ℝ => τ ^ (s - 1) * Real.exp (-τ)) (Ioi 0) :=
        (Real.GammaIntegral_convergent hs0).congr_fun (fun τ _ => by ring) measurableSet_Ioi
      refine Integrable.mono' (h2.mul_const (‖Q x‖)) ?_ ?_
      · exact AEStronglyMeasurable.smul (f := fun τ : ℝ => τ ^ (s - 1))
          ((Measurable.pow_const (f := fun τ : ℝ => τ) measurable_id (s - 1)).aestronglyMeasurable)
          (hHc.comp (Continuous.prodMk_left x)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        simp only [Function.uncurry_apply_pair]
        rw [hnormF τ hτ x]
        have hτ : (0 : ℝ) < τ := hτ
        have : Real.exp (-(τ * ‖x‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := norm_nonneg x; nlinarith)
        have h0 : 0 ≤ τ ^ (s - 1) * Real.exp (-τ) := by positivity
        calc τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2)) * ‖Q x‖
            ≤ τ ^ (s - 1) * Real.exp (-τ) * 1 * ‖Q x‖ := by gcongr
          _ = _ := by ring
    · simp only [Function.uncurry_apply_pair, hval]
      refine Integrable.mono' ((integrable_one_add_sq_rpow_mul_pow (m := m) hs).const_mul
        (Gamma s * |C|)) (Continuous.aestronglyMeasurable (continuous_const.mul
          (((by fun_prop : Continuous fun y : E => 1 + ‖y‖ ^ 2).rpow_const
            (fun y => Or.inl (by positivity))).mul hQc.norm))) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hQ : ‖Q x‖ ≤ |C| * ‖x‖ ^ d := (hQb x).trans (by gcongr; exact le_abs_self C)
      calc Gamma s * ((1 + ‖x‖ ^ 2) ^ (-s) * ‖Q x‖) ≤ Gamma s * ((1 + ‖x‖ ^ 2) ^ (-s) * (|C| * ‖x‖ ^ d)) := by
            gcongr
        _ = _ := by ring
  have hswap := integral_integral_swap (f := F) (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := (volume : Measure E)) hint
  -- the `x`-integral first: the dilated Hecke transform
  have hxfirst : ∀ τ ∈ Ioi (0 : ℝ), ∫ x : E, F τ x =
      (τ ^ (s - 1) * Real.exp (-τ) * ((2 * π) ^ ((m : ℝ) / 2) * (2 * τ) ^ (-((m : ℝ) / 2) - d) *
        Real.exp (-(‖u‖ ^ 2 / (4 * τ))))) • ((-Complex.I) ^ d • Q u) := fun τ hτ => by
    simp only [hFx']
    rw [integral_smul, integral_cexp_smul_exp_neg_mul_smul hhom hgauss hτ u]
    simp only [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  -- the `τ`-integral first: `Γ(s)(1 + |x|²)^{−s}`
  have hτfirst : ∀ x : E, ∫ τ in Ioi (0 : ℝ), F τ x =
      Gamma s • (Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((1 + ‖x‖ ^ 2) ^ (-s) • Q x)) := fun x => by
    simp only [hFx]
    rw [integral_smul_const, integral_rpow_mul_exp_neg_mul_exp_neg_mul hs0 (sq_nonneg _), mul_smul,
      smul_comm ((1 + ‖x‖ ^ 2) ^ (-s)) (Complex.exp _) (Q x)]
  rw [setIntegral_congr_fun measurableSet_Ioi hxfirst, integral_smul_const] at hswap
  simp only [hτfirst] at hswap
  rw [integral_smul] at hswap
  -- the `τ`-integral of the dilated transforms, by the Bessel–Laplace integral
  have hK : ∫ τ in Ioi (0 : ℝ), τ ^ (s - 1) * Real.exp (-τ) * ((2 * π) ^ ((m : ℝ) / 2) *
      (2 * τ) ^ (-((m : ℝ) / 2) - d) * Real.exp (-(‖u‖ ^ 2 / (4 * τ)))) =
        (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (-((m : ℝ) / 2) - d) *
          (2 * (‖u‖ / 2) ^ (s - m / 2 - d) * macdonaldK (s - m / 2 - d) ‖u‖) := by
    rw [← integral_rpow_mul_exp_neg_sub_div _ hρ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ : (0 : ℝ) < τ := hτ
    rw [Real.mul_rpow two_pos.le hτ.le, show s - m / 2 - d - 1 = (s - 1) + (-((m : ℝ) / 2) - d) by ring,
      Real.rpow_add hτ, sub_eq_add_neg (-τ), Real.exp_add]
    ring
  rw [hK] at hswap
  have hgoal := congrArg (fun z : G => (Gamma s)⁻¹ • z) hswap
  simp only [smul_smul, inv_mul_cancel₀ hGs.ne', one_smul] at hgoal
  rw [← hgoal, ← macdonaldK_neg, show -(s - (m : ℝ) / 2 - d) = m / 2 + d - s by ring]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  have e2 : (2 : ℝ) ^ (-((m : ℝ) / 2) - d) * 2 * (‖u‖ / 2) ^ (s - m / 2 - d) =
      2 ^ (1 - s) * ‖u‖ ^ (s - m / 2 - d) := by
    rw [Real.div_rpow hρ.le two_pos.le, show (1 : ℝ) - s = (-((m : ℝ) / 2) - d) + 1 + -(s - m / 2 - d) by ring,
      Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg two_pos.le]
    field_simp
  have e3 : (Gamma s)⁻¹ * ((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (-((m : ℝ) / 2) - d) *
      (2 * (‖u‖ / 2) ^ (s - m / 2 - d) * macdonaldK (m / 2 + d - s) ‖u‖)) =
        (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 - s) / Gamma s * ‖u‖ ^ (s - m / 2 - d) *
          macdonaldK (m / 2 + d - s) ‖u‖ := by
    calc _ = (Gamma s)⁻¹ * (2 * π) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ (-((m : ℝ) / 2) - d) * 2 *
          (‖u‖ / 2) ^ (s - m / 2 - d)) * macdonaldK (m / 2 + d - s) ‖u‖ := by ring
      _ = _ := by rw [e2]; ring
  rw [e3]
  push_cast
  ring

end ClassicalAnalysis
