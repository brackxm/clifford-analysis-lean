/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PoissonKernel
public import ClassicalAnalysis.Sphere.Polar
public import ClassicalAnalysis.Calculus.LaplaceTransformPower

/-!
# The Poisson–Fourier extension in polar coordinates: a Laplace transform on rays

For `t > 0` and `x ∈ ℝⁿ`, in polar coordinates `ξ = ρω` the inverse Fourier integral of
`e^{−2π|ξ|t} H(ξ)` is an integral over the sphere of Laplace transforms along the rays,

`𝓕⁻(e^{−2π|ξ|t} H)(x) = ∫_{S^{n−1}} ∫₀^∞ ρ^{n−1} e^{−2π(t − i⟨x, ω⟩)ρ} H(ρω) dρ dσ(ω)`

(`fourierInv_exp_smul_eq_integral_sphere`), since `e^{2πi⟨ρω, x⟩} e^{−2πρt} = e^{−2π(t − i⟨x, ω⟩)ρ}`:

* `integral_eq_integral_sphereMeasure_integral_Ioi` — the polar integration formula on
  `EuclideanSpace ℝ (Fin n)`, read off the one on `EuclideanPoint n`;
* `ae_integrableOn_pow_smul_of_integrable` — for `f` integrable, almost every ray integral
  `∫₀^∞ ρ^{n−1} f(ρω) dρ` converges;
* `fourierInv_exp_smul_clm_eq_integral_sphere` — for `G ∈ L²` and an operator-valued symbol `B`,
  bounded, measurable and homogeneous of degree `0`, `B(ω)` comes out of the ray integral:
  `𝓕⁻(e^{−2π|ξ|t} B(ξ)G(ξ))(x) = ∫_{S^{n−1}} B(ω) 𝓛[ρ^{n−1}G(ρω)](2π(t − i⟨x, ω⟩)) dσ(ω)`;
* `fourierInv_exp_smul_homogeneous` — for `A` bounded, measurable and homogeneous of degree `0`,
  the ray integral is `𝓛[ρ^{n−1}](z) = (n − 1)!/z^n` (`integral_pow_mul_cexp_neg_mul_Ioi`), whence
  `𝓕⁻(e^{−2π|ξ|t} A)(x) = (n − 1)!/(2π)ⁿ ∫_{S^{n−1}} (t − i⟨x, ω⟩)^{−n} A(ω) dσ(ω)`.

These are [BDKD10, (44), (46), (60), (62)], in the Fourier transform `e^{−2πi⟨x, ξ⟩}`, whose
inverse carries no `(2π)^{−n}`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real FourierTransform
open scoped InnerProductSpace

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Polar coordinates on `EuclideanSpace ℝ (Fin n)`**: for `0 < n` and `f` integrable,
`∫ f(ξ) dξ = ∫_{S^{n−1}} ∫₀^∞ ρ^{n−1} f(ρω) dρ dσ(ω)`. -/
theorem integral_eq_integral_sphereMeasure_integral_Ioi (hn : 0 < n) {f : 𝔼 → F}
    (hf : Integrable f) :
    ∫ ξ, f ξ = ∫ ω, (∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) • f (ρ • (ω : 𝔼))) ∂sphereMeasure n := by
  have hf' : Integrable fun x => f ((euclideanSpaceEquiv n).symm x) :=
    (measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_emb
      (euclideanSpaceEquiv n).symm.toHomeomorph.measurableEmbedding).2 hf
  have h := integral_eq_integral_unitSphere_integral_Ioi hn hf'
  rw [← integral_euclideanSpaceEquiv] at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ← map_smul] using h

/-- Integrability against `r^k dr` on `(0, ∞)` as integrability on `Ioi 0` of `r^k f(r)`. -/
private theorem integrableOn_pow_smul_of_integrable_volumeIoiPow {k : ℕ} {g : ℝ → F}
    (hg : Integrable (fun r : Ioi (0 : ℝ) => g r) (Measure.volumeIoiPow k)) :
    IntegrableOn (fun r => r ^ k • g r) (Ioi 0) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal] at hg
  rw [integrable_withDensity_iff_integrable_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal)] at hg
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine (integrable_congr (Filter.Eventually.of_forall fun r => ?_)).1 hg
  simp only [Function.comp_apply, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.out.le _)]

/-- **Almost every ray integral converges**: for `0 < n` and `f` integrable on `ℝⁿ`, for almost
every `ω ∈ S^{n−1}`, `ρ ↦ ρ^{n−1} f(ρω)` is integrable on `(0, ∞)`. -/
theorem ae_integrableOn_pow_smul_of_integrable (hn : 0 < n) {f : 𝔼 → F} (hf : Integrable f) :
    ∀ᵐ ω : unitSphere n ∂sphereMeasure n, IntegrableOn (fun ρ : ℝ => ρ ^ (n - 1) • f (ρ • (ω : 𝔼))) (Ioi 0) := by
  have hf' : Integrable fun x => f ((euclideanSpaceEquiv n).symm x) :=
    (measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_emb
      (euclideanSpaceEquiv n).symm.toHomeomorph.measurableEmbedding).2 hf
  have : SFinite (Measure.volumeIoiPow (n - 1)) := inferInstance
  have h := ((integrable_iff_integrable_unitSphere_prod hn).1 hf').prod_right_ae
  filter_upwards [h] with ω hω
  refine integrableOn_pow_smul_of_integrable_volumeIoiPow (g := fun ρ => f (ρ • (ω : 𝔼))) ?_
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ← map_smul] using hω

/-- `e^{2πi⟨ρω, x⟩} e^{−2πρt} = e^{−2π(t − i⟨x, ω⟩)ρ}` for `|ω| = 1`, `ρ ≥ 0`. -/
private theorem cexp_mul_exp_eq (x ω : 𝔼) (hω : ‖ω‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    Complex.exp (↑(2 * π * ⟪ρ • ω, x⟫_ℝ) * Complex.I) * (rexp (-(2 * π * ‖ρ • ω‖ * t)) : ℂ) =
      Complex.exp (-(2 * π * ((t : ℂ) - ⟪x, ω⟫_ℝ * Complex.I)) * ρ) := by
  rw [norm_smul, Real.norm_of_nonneg hρ, hω, mul_one, real_inner_smul_left, real_inner_comm,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The inverse Fourier integral of `e^{−2π|ξ|t} H` in polar coordinates**, [BDKD10, (44)]: for
`0 < n` and `e^{−2π|ξ|t} H` integrable, `𝓕⁻(e^{−2π|ξ|t} H)(x) =
∫_{S^{n−1}} ∫₀^∞ ρ^{n−1} e^{−2π(t − i⟨x, ω⟩)ρ} H(ρω) dρ dσ(ω)`. -/
theorem fourierInv_exp_smul_eq_integral_sphere (hn : 0 < n) {H : 𝔼 → F} {t : ℝ}
    (hH : Integrable fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • H ξ) (x : 𝔼) :
    𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • H ξ) x =
      ∫ ω, (∫ ρ in Ioi (0 : ℝ), ((ρ : ℂ) ^ (n - 1) *
        Complex.exp (-(2 * π * ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) • H (ρ • (ω : 𝔼)))
        ∂sphereMeasure n := by
  have hI : Integrable fun ξ : 𝔼 => Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) •
      (rexp (-(2 * π * ‖ξ‖ * t)) • H ξ) :=
    hH.norm.mono' (((by fun_prop : Continuous fun ξ : 𝔼 =>
      Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I)).aestronglyMeasurable).smul hH.1)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [Real.fourierInv_eq', integral_eq_integral_sphereMeasure_integral_Ioi hn hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hω : ‖(ω : 𝔼)‖ = 1 := by simp
  rw [← Complex.coe_smul (rexp _), smul_smul, ← Complex.coe_smul (ρ ^ (n - 1)), smul_smul]
  congr 1
  rw [← cexp_mul_exp_eq x ω hω (le_of_lt hρ) t]
  push_cast
  ring

/-- `e^{−2π|ξ|t} B(ξ)G(ξ)` is integrable for `G ∈ L²`, `t > 0`, `B` bounded and measurable. -/
private theorem integrable_exp_smul_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {B : 𝔼 → F →L[ℂ] F}
    (hB : AEStronglyMeasurable B) {C : ℝ} (hC : ∀ ξ, ‖B ξ‖ ≤ C) {G : 𝔼 → F} (hG : MemLp G 2)
    {t : ℝ} (ht : 0 < t) : Integrable fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • B ξ (G ξ) := by
  refine ((integrable_exp_smul hG ht).norm.const_mul C).mono'
    ((by fun_prop : Continuous fun ξ : 𝔼 => rexp (-(2 * π * ‖ξ‖ * t))).aestronglyMeasurable.smul
      ((ContinuousLinearMap.apply ℂ F).aestronglyMeasurable_comp₂ hG.aestronglyMeasurable hB)) (Filter.Eventually.of_forall fun ξ => ?_)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((B ξ).le_of_opNorm_le (hC ξ) _) (Real.exp_pos _).le |>.trans_eq
    (by ring)

/-- **The Poisson–Fourier extension of `B G` as Laplace transforms on rays**, [BDKD10, (46),
(47)]: for `0 < n`, `G ∈ L²`, `t > 0` and an operator-valued `B`, bounded, measurable and
homogeneous of degree `0`, `𝓕⁻(e^{−2π|ξ|t} B(ξ)G(ξ))(x) =
∫_{S^{n−1}} B(ω) ∫₀^∞ ρ^{n−1} e^{−2π(t − i⟨x, ω⟩)ρ} G(ρω) dρ dσ(ω)`. -/
theorem fourierInv_exp_smul_clm_eq_integral_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (hn : 0 < n)
    {B : 𝔼 → F →L[ℂ] F} (hB : AEStronglyMeasurable B) {C : ℝ} (hC : ∀ ξ, ‖B ξ‖ ≤ C)
    (h0 : ∀ ρ : ℝ, 0 < ρ → ∀ ξ, B (ρ • ξ) = B ξ) {G : 𝔼 → F} (hG : MemLp G 2) {t : ℝ} (ht : 0 < t)
    (x : 𝔼) :
    𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • B ξ (G ξ)) x =
      ∫ ω, B ω (∫ ρ in Ioi (0 : ℝ), ((ρ : ℂ) ^ (n - 1) *
        Complex.exp (-(2 * π * ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) • G (ρ • (ω : 𝔼)))
        ∂sphereMeasure n := by
  rw [fourierInv_exp_smul_eq_integral_sphere hn (integrable_exp_smul_clm hB hC hG ht) x]
  have hI : Integrable fun ξ : 𝔼 => Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) •
      (rexp (-(2 * π * ‖ξ‖ * t)) • G ξ) :=
    (integrable_exp_smul hG ht).norm.mono' (((by fun_prop : Continuous fun ξ : 𝔼 =>
      Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I)).aestronglyMeasurable).smul
        (integrable_exp_smul hG ht).1)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  refine integral_congr_ae ?_
  filter_upwards [ae_integrableOn_pow_smul_of_integrable hn hI] with ω hω
  have hω1 : ‖(ω : 𝔼)‖ = 1 := by simp
  have e : EqOn (fun ρ : ℝ => ρ ^ (n - 1) • (Complex.exp (↑(2 * π * ⟪ρ • (ω : 𝔼), x⟫_ℝ) *
      Complex.I) • (rexp (-(2 * π * ‖ρ • (ω : 𝔼)‖ * t)) • G (ρ • (ω : 𝔼)))))
      (fun ρ : ℝ => ((ρ : ℂ) ^ (n - 1) * Complex.exp (-(2 * π * ((t : ℂ) -
        ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) • G (ρ • (ω : 𝔼))) (Ioi 0) := fun ρ hρ => by
    simp only
    rw [← Complex.coe_smul (rexp _), smul_smul, ← Complex.coe_smul (ρ ^ (n - 1)), smul_smul]
    congr 1
    rw [← cexp_mul_exp_eq x ω hω1 (le_of_lt hρ) t]
    push_cast
    ring
  rw [← (B ω).integral_comp_comm ((integrableOn_congr_fun e measurableSet_Ioi).1 hω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  simp only [h0 ρ hρ, map_smul]

/-- **The Poisson–Fourier extension of a symbol homogeneous of degree `0`**, [BDKD10, (60), (62)]:
for `0 < n`, `t > 0` and `A` bounded, measurable and homogeneous of degree `0`,
`𝓕⁻(e^{−2π|ξ|t} A)(x) = ∫_{S^{n−1}} 𝓛[ρ^{n−1}](2π(t − i⟨x, ω⟩)) A(ω) dσ(ω)
= (n − 1)!/(2π)ⁿ ∫_{S^{n−1}} (t − i⟨x, ω⟩)^{−n} A(ω) dσ(ω)`. -/
theorem fourierInv_exp_smul_homogeneous [CompleteSpace F] (hn : 0 < n) {A : 𝔼 → F} (hA : AEStronglyMeasurable A)
    {C : ℝ} (hC : ∀ ξ, ‖A ξ‖ ≤ C) (h0 : ∀ ρ : ℝ, 0 < ρ → ∀ ξ, A (ρ • ξ) = A ξ) {t : ℝ}
    (ht : 0 < t) (x : 𝔼) :
    𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • A ξ) x =
        ∫ ω, (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (n - 1) *
          Complex.exp (-(2 * π * ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) • A ω
          ∂sphereMeasure n ∧
      𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • A ξ) x =
        (((n - 1).factorial / (2 * π) ^ n : ℝ) : ℂ) •
          ∫ ω, ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I) ^ (-(n : ℤ)) • A ω ∂sphereMeasure n := by
  have hH : Integrable fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • A ξ :=
    ((integrable_exp_neg_norm ht).mul_const C).mono'
      ((by fun_prop : Continuous fun ξ : 𝔼 => rexp (-(2 * π * ‖ξ‖ * t))).aestronglyMeasurable.smul hA)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hC ξ) (Real.exp_pos _).le)
  have h1 : 𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * t)) • A ξ) x =
      ∫ ω, (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (n - 1) *
        Complex.exp (-(2 * π * ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) • A ω
        ∂sphereMeasure n := by
    rw [fourierInv_exp_smul_eq_integral_sphere hn hH x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← integral_smul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => by simp only [h0 ρ hρ]
  refine ⟨h1, ?_⟩
  rw [h1, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hz : 0 < (2 * π * ((t : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im]
    norm_num
    positivity
  have e := integral_pow_mul_cexp_neg_mul_Ioi hz (n - 1)
  simp only [neg_mul] at e ⊢
  rw [e, Nat.sub_add_cancel hn, smul_smul]
  congr 1
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [zpow_neg, zpow_natCast, mul_pow]
  push_cast
  field_simp

end ClassicalAnalysis
