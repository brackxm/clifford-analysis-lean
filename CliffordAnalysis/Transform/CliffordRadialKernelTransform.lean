/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselParseval

/-!
# Transforms with a radial complex kernel and their Parseval identity

For a measurable, bounded `φ : ℝ → ℂ` with `D_φ = ∫₀^∞ |φ(r)|²/r dr < ∞` (`RadialKernel`, `radialKernelConst`) and a
symbol `Q ∈ L¹ ∩ L²(ℝᵐ; ℂ_m)`, the transform

`F_Q(a, b) = a^{m/2} (2π)^{−m} ∫ e^{i⟨b, y⟩} φ̄(a|y|) Q(y) dy`   (`radialKernelTransform`)

satisfies, by Plancherel in `b` (`integral_cliffordPairingC_integral_cexp_smul`) and Fubini in `(a, y)`,

`∫_{ℝᵐ} ∫₀^∞ F_Q(a, b)† F_R(a, b) da/a^{m+1} db = (2π)^{−m} D_φ ∫ Q† R`

(`integral_integral_radialKernelTransform_pairing`).  This is the form of the "half" continuous wavelet transforms of
[BDeSS06d, §4.3] on the Hardy spaces: there `Q = P^± f̂` and `φ` is the `P^±`-component of the axial Fourier transform
of the wavelet.  The argument follows the twin transforms of [BS02] (`Transform/CliffordBesselParseval.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **A radial kernel**: `φ` measurable and bounded, with `∫₀^∞ |φ(r)|²/r dr < ∞`. -/
structure RadialKernel (φ : ℝ → ℂ) : Prop where
  measurable : Measurable φ
  bounded : ∃ B, ∀ r, ‖φ r‖ ≤ B
  integrableOn : IntegrableOn (fun r => ‖φ r‖ ^ 2 / r) (Ioi 0)

/-- **The constant** `D_φ = ∫₀^∞ |φ(r)|²/r dr`. -/
def radialKernelConst (φ : ℝ → ℂ) : ℝ := ∫ r in Ioi (0 : ℝ), ‖φ r‖ ^ 2 / r

theorem radialKernelConst_nonneg (φ : ℝ → ℂ) : 0 ≤ radialKernelConst φ :=
  setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) => by positivity

variable (m) in
/-- **The transform** `F_Q(a, b) = a^{m/2} (2π)^{−m} ∫ e^{i⟨b, y⟩} φ̄(a|y|) Q(y) dy`. -/
def radialKernelTransform (φ : ℝ → ℂ) (Q : E → V) (a : ℝ) (b : E) : V :=
  (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) •
    ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • (starRingEnd ℂ (φ (a * ‖y‖)) • Q y)

/-! ## The integral over the scales -/

/-- `∫₀^∞ |φ(aρ)|²/a da = D_φ` for `ρ > 0`. -/
theorem integral_Ioi_norm_sq_div {φ : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ a in Ioi (0 : ℝ), ‖φ (a * ρ)‖ ^ 2 / a = radialKernelConst φ := by
  have h := integral_comp_mul_right_Ioi (fun r => ‖φ r‖ ^ 2 / r) 0 hρ
  rw [zero_mul, smul_eq_mul] at h
  rw [radialKernelConst, ← mul_inv_cancel_left₀ hρ.ne' (∫ r in Ioi (0 : ℝ), ‖φ r‖ ^ 2 / r), ← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  field_simp

theorem integrableOn_norm_sq_div {φ : ℝ → ℂ} (hφ : RadialKernel φ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun a => ‖φ (a * ρ)‖ ^ 2 / a) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun r => ‖φ r‖ ^ 2 / r) 0 hρ).2
    (by rw [zero_mul]; exact hφ.integrableOn)
  refine IntegrableOn.congr_fun (h.const_mul ρ) (fun a (ha : 0 < a) => ?_) measurableSet_Ioi
  field_simp

theorem measurable_radialWeight {φ : ℝ → ℂ} (hφ : RadialKernel φ) :
    Measurable fun p : ℝ × E => ‖φ (p.1 * ‖p.2‖)‖ ^ 2 / p.1 :=
  ((hφ.measurable.comp (measurable_fst.mul (measurable_norm.comp measurable_snd))).norm.pow_const 2).div
    measurable_fst

/-- **Fubini over scales and frequencies**: for `H` integrable, `(a, y) ↦ |φ(a|y|)|²/a H(y)` is integrable on
`(0, ∞) × ℝᵐ`. -/
theorem integrable_radialWeight_smul (hm : 1 ≤ m) {φ : ℝ → ℂ} (hφ : RadialKernel φ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E → F} (hH : Integrable H) :
    Integrable (fun p : ℝ × E => (‖φ (p.1 * ‖p.2‖)‖ ^ 2 / p.1) • H p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E => (‖φ (p.1 * ‖p.2‖)‖ ^ 2 / p.1) • H p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (measurable_radialWeight hφ).aestronglyMeasurable.smul hH.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [(volume : Measure E).ae_ne 0] with y hy
    exact (integrableOn_norm_sq_div hφ (norm_pos_iff.2 hy)).smul_const (H y)
  refine (hH.norm.const_mul (radialKernelConst φ)).congr ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with y hy
  rw [← integral_Ioi_norm_sq_div (norm_pos_iff.2 hy), ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem integral_radialWeight_smul (hm : 1 ≤ m) {φ : ℝ → ℂ} (hφ : RadialKernel φ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {H : E → F} (hH : Integrable H) :
    ∫ a in Ioi (0 : ℝ), ∫ y, (‖φ (a * ‖y‖)‖ ^ 2 / a) • H y = radialKernelConst φ • ∫ y, H y := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [integral_integral_swap (integrable_radialWeight_smul hm hφ hH), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with y hy
  rw [integral_smul_const, integral_Ioi_norm_sq_div (norm_pos_iff.2 hy)]

/-! ## The symbols -/

theorem measurable_kernel_smul {φ : ℝ → ℂ} (hφ : RadialKernel φ) (a : ℝ) {Q : E → V} (hQm : Measurable Q) :
    Measurable fun y => starRingEnd ℂ (φ (a * ‖y‖)) • Q y :=
  ((Complex.continuous_conj.measurable.comp (hφ.measurable.comp (measurable_const.mul measurable_norm)))).smul hQm

theorem norm_kernel_smul_le {φ : ℝ → ℂ} {B : ℝ} (hB : ∀ r, ‖φ r‖ ≤ B) (a : ℝ) (Q : E → V) (y : E) :
    ‖starRingEnd ℂ (φ (a * ‖y‖)) • Q y‖ ≤ B * ‖Q y‖ := by
  rw [norm_smul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem integrable_kernel_smul {φ : ℝ → ℂ} (hφ : RadialKernel φ) (a : ℝ) {Q : E → V} (hQm : Measurable Q)
    (hQ : Integrable Q) : Integrable fun y => starRingEnd ℂ (φ (a * ‖y‖)) • Q y := by
  obtain ⟨B, hB⟩ := hφ.bounded
  exact Integrable.mono' (hQ.norm.const_mul B) (measurable_kernel_smul hφ a hQm).aestronglyMeasurable
    (Eventually.of_forall (norm_kernel_smul_le hB a Q))

theorem memLp_two_kernel_smul {φ : ℝ → ℂ} (hφ : RadialKernel φ) (a : ℝ) {Q : E → V} (hQm : Measurable Q)
    (hQ : MemLp Q 2) : MemLp (fun y => starRingEnd ℂ (φ (a * ‖y‖)) • Q y) 2 := by
  obtain ⟨B, hB⟩ := hφ.bounded
  exact hQ.of_le_mul (measurable_kernel_smul hφ a hQm).aestronglyMeasurable
    (Eventually.of_forall (norm_kernel_smul_le hB a Q))

theorem cliffordPairingC_conj_smul (c : ℂ) (x z : V) :
    cliffordPairingC m (starRingEnd ℂ c • x) (starRingEnd ℂ c • z) = ((‖c‖ ^ 2 : ℝ) : ℂ) • cliffordPairingC m x z := by
  rw [cliffordPairingC_apply, cliffordPairingC_apply, cliffordDagger_smul, Complex.conj_conj,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## Measurability and square integrability of the transform -/

theorem measurable_radialKernelTransform_integrand {φ : ℝ → ℂ} (hφ : RadialKernel φ) {Q : E → V}
    (hQm : Measurable Q) :
    Measurable (Function.uncurry fun (p : E × ℝ) (y : E) =>
      Complex.exp (Complex.I * ⟪p.1, y⟫) • (starRingEnd ℂ (φ (p.2 * ‖y‖)) • Q y)) := by
  have h1 : Measurable fun q : (E × ℝ) × E => Complex.exp (Complex.I * ⟪q.1.1, q.2⟫) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_fst.comp continuous_fst).inner continuous_snd)))).measurable
  have h2 : Measurable fun q : (E × ℝ) × E => starRingEnd ℂ (φ (q.1.2 * ‖q.2‖)) :=
    Complex.continuous_conj.measurable.comp (hφ.measurable.comp
      ((measurable_snd.comp measurable_fst).mul (measurable_norm.comp measurable_snd)))
  exact h1.smul (h2.smul (hQm.comp measurable_snd))

theorem stronglyMeasurable_radialKernelTransform {φ : ℝ → ℂ} (hφ : RadialKernel φ) {Q : E → V}
    (hQm : Measurable Q) : StronglyMeasurable fun p : E × ℝ => radialKernelTransform m φ Q p.2 p.1 := by
  have hI := (measurable_radialKernelTransform_integrand hφ hQm).stronglyMeasurable.integral_prod_right
    (ν := (volume : Measure E))
  have hc : Measurable fun p : E × ℝ => p.2 ^ ((m : ℝ) / 2) / (2 * π) ^ m :=
    (measurable_snd.pow_const _).div_const _
  exact hc.stronglyMeasurable.smul hI

theorem memLp_radialKernelTransform {φ : ℝ → ℂ} (hφ : RadialKernel φ) (a : ℝ) {Q : E → V}
    (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2) :
    MemLp (radialKernelTransform m φ Q a) 2 ∧
      ∫ b, ‖radialKernelTransform m φ Q a b‖ ^ 2 =
        (a ^ ((m : ℝ) / 2) / (2 * π) ^ m) ^ 2 * (2 * π) ^ m * ∫ y, ‖φ (a * ‖y‖)‖ ^ 2 * ‖Q y‖ ^ 2 := by
  have h := memLp_integral_cexp_smul (measurable_kernel_smul hφ a hQm) (integrable_kernel_smul hφ a hQm hQ1)
    (memLp_two_kernel_smul hφ a hQm hQ2)
  refine ⟨h.1.const_smul (a ^ ((m : ℝ) / 2) / (2 * π) ^ m), ?_⟩
  have hn : ∫ y, ‖starRingEnd ℂ (φ (a * ‖y‖)) • Q y‖ ^ 2 = ∫ y, ‖φ (a * ‖y‖)‖ ^ 2 * ‖Q y‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [norm_smul, mul_pow, Complex.norm_conj])
  calc ∫ b, ‖radialKernelTransform m φ Q a b‖ ^ 2
      = ∫ b, (a ^ ((m : ℝ) / 2) / (2 * π) ^ m) ^ 2 *
          ‖∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • (starRingEnd ℂ (φ (a * ‖y‖)) • Q y)‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun b => by
          dsimp only
          rw [radialKernelTransform, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
    _ = _ := by rw [integral_const_mul, h.2, hn, mul_assoc]

/-- `a^{−(m+1)} (a^{m/2}(2π)^{−m})² (2π)^m = a^{−1} (2π)^{−m}`. -/
theorem radialKernel_weight_identity {a : ℝ} (ha : 0 < a) :
    ((a ^ (m + 1))⁻¹ : ℝ) * ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m) * (a ^ ((m : ℝ) / 2) / (2 * π) ^ m)) * (2 * π) ^ m =
      a⁻¹ * ((2 * π) ^ m)⁻¹ := by
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  have h3 : a ^ ((m : ℝ) / 2) * a ^ ((m : ℝ) / 2) = a ^ m := by
    rw [← rpow_add ha, ← rpow_natCast]; ring_nf
  field_simp
  rw [sq, h3, pow_succ]

theorem integrable_norm_sq_radialKernelTransform (hm : 1 ≤ m) {φ : ℝ → ℂ} (hφ : RadialKernel φ) {Q : E → V}
    (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2) :
    Integrable (fun p : E × ℝ => ‖((p.2 ^ (m + 1))⁻¹ : ℝ)‖ * ‖radialKernelTransform m φ Q p.2 p.1‖ ^ 2)
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hF := stronglyMeasurable_radialKernelTransform (m := m) hφ hQm
  have hmeas : AEStronglyMeasurable (fun p : E × ℝ => ‖((p.2 ^ (m + 1))⁻¹ : ℝ)‖ *
      ‖radialKernelTransform m φ Q p.2 p.1‖ ^ 2) ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (((measurable_snd.pow_const (m + 1)).inv.norm).mul (hF.measurable.norm.pow_const 2)).aestronglyMeasurable
  have hsq : Integrable fun y => ‖Q y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hQ2.aestronglyMeasurable).1 hQ2
  have hW := ((integrable_radialWeight_smul hm hφ hsq).integral_prod_left).const_mul ((2 * π) ^ m)⁻¹
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have h := (memLp_radialKernelTransform hφ a hQm hQ1 hQ2).1
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).const_mul _
  · refine hW.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    simp only [norm_mul, norm_norm, norm_pow]
    rw [integral_const_mul, (memLp_radialKernelTransform hφ a hQm hQ1 hQ2).2, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (pow_pos ha _)), ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    have := radialKernel_weight_identity (m := m) ha
    calc ((2 * π) ^ m)⁻¹ * (‖φ (a * ‖y‖)‖ ^ 2 / a * ‖Q y‖ ^ 2)
        = (a⁻¹ * ((2 * π) ^ m)⁻¹) * (‖φ (a * ‖y‖)‖ ^ 2 * ‖Q y‖ ^ 2) := by ring
      _ = _ := by rw [← this]; ring

theorem integrable_radialKernelTransform_pairing (hm : 1 ≤ m) {φ : ℝ → ℂ} (hφ : RadialKernel φ) {Q R : E → V}
    (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2)
    (hRm : Measurable R) (hR1 : Integrable R) (hR2 : MemLp R 2) :
    Integrable (fun p : E × ℝ => ((p.2 ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (radialKernelTransform m φ Q p.2 p.1) (radialKernelTransform m φ R p.2 p.1))
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hNQ := integrable_norm_sq_radialKernelTransform hm hφ hQm hQ1 hQ2
  have hNR := integrable_norm_sq_radialKernelTransform hm hφ hRm hR1 hR2
  have hFQ := (stronglyMeasurable_radialKernelTransform (m := m) hφ hQm).measurable
  have hFR := (stronglyMeasurable_radialKernelTransform (m := m) hφ hRm).measurable
  have hk : Measurable fun p : E × ℝ => ((p.2 ^ (m + 1))⁻¹ : ℝ) := (measurable_snd.pow_const (m + 1)).inv
  refine Integrable.mono' ((hNQ.add hNR).const_mul ‖cliffordPairingC m‖)
    (hk.smul (measurable_cliffordPairingC_comp hFQ hFR)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  exact norm_smul_cliffordPairingC_le _ _ _

/-- **The Parseval identity over translations and scales**: for `Q, R ∈ L¹ ∩ L²`, `m ≥ 1`,
`∫_{ℝᵐ} ∫₀^∞ F_Q(a, b)† F_R(a, b) da/a^{m+1} db = (2π)^{−m} D_φ ∫ Q† R`. -/
theorem integral_integral_radialKernelTransform_pairing (hm : 1 ≤ m) {φ : ℝ → ℂ} (hφ : RadialKernel φ)
    {Q R : E → V} (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2)
    (hRm : Measurable R) (hR1 : Integrable R) (hR2 : MemLp R 2) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (radialKernelTransform m φ Q a b) (radialKernelTransform m φ R a b) =
      (((2 * π) ^ m)⁻¹ * radialKernelConst φ) • ∫ y, cliffordPairingC m (Q y) (R y) := by
  rw [integral_integral_swap (integrable_radialKernelTransform_pairing hm hφ hQm hQ1 hQ2 hRm hR1 hR2)]
  have step : ∀ a ∈ Ioi (0 : ℝ), ∫ b, ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (radialKernelTransform m φ Q a b) (radialKernelTransform m φ R a b) =
      ((2 * π) ^ m)⁻¹ • ∫ y, (‖φ (a * ‖y‖)‖ ^ 2 / a) • cliffordPairingC m (Q y) (R y) := by
    intro a (ha : 0 < a)
    simp only [radialKernelTransform, cliffordPairingC_real_smul]
    rw [integral_smul, integral_smul, integral_cliffordPairingC_integral_cexp_smul (measurable_kernel_smul hφ a hQm)
      (integrable_kernel_smul hφ a hQm hQ1) (memLp_two_kernel_smul hφ a hQm hQ2) (measurable_kernel_smul hφ a hRm)
      (integrable_kernel_smul hφ a hRm hR1) (memLp_two_kernel_smul hφ a hRm hR2)]
    simp only [cliffordPairingC_conj_smul]
    rw [smul_smul, smul_smul, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [radialKernel_weight_identity ha, Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi step, integral_smul,
    integral_radialWeight_smul hm hφ (integrable_cliffordPairingC_of_memLp hQ2 hR2), smul_smul]

end CliffordAnalysis
