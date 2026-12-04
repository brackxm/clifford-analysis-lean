/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerreFourier
public import CliffordAnalysis.Transform.CliffordWaveletRotationParsevalL2
public import ClassicalAnalysis.SpecialFunctions.FerrersLaplaceBessel

/-!
# The Fourier transform and admissibility of the Clifford–Laguerre wavelets

[BDeSS04, §§4–5], with `𝓕f(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`) and
`𝓕ψ_{l,m,α} = (−i)ˡ uˡ 𝓕(e^{−|x|}|x|^{α+2l} P⁺)` (`cliffordHat_laguerreWaveletC`):

* **display (6)** (`cliffordHat_expRpow_heavisidePos_polar`): in polar coordinates `x = rω`, `u = ρξ`,
  `𝓕(e^{−r}r^β P⁺)(ρξ) = ½∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS dr
    + (i/2)∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} ω dS dr`;
* **the sphere integrals**: `∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS = (2π)^{m/2} J_{m/2−1}(rρ)/(rρ)^{m/2−1}`
  (`integral_sphere_cexp_neg_inner`) and `∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} ω dS
  = −i(2π)^{m/2} ξ (rρ)^{1−m/2} J_{m/2}(rρ)` (`integral_sphere_cexp_neg_inner_smul`), from the
  plane-wave integral of [BS02]; the printed constant `A_{m−1} 2^{m/2−1} √π Γ((m − 1)/2)` of the second
  is refuted at `m = 3` (`not_forall_integral_sphere_cexp_neg_inner_smul_printed`);
* **the Bessel form** (`cliffordHat_expRpow_heavisidePos_bessel`): `𝓕(e^{−r}r^β P⁺)(ρξ) = A(ρ) + B(ρ)ξ`,
  `A, B = ((2π)^{m/2}/2) ρ^{1−m/2} ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2−1, m/2}(rρ) dr` real
  (`laguerreHatScalar`, `laguerreHatVector`), and their Ferrers forms through
  `ClassicalAnalysis/SpecialFunctions/FerrersLaplaceBessel.lean`;
* **display (7), corrected** (`cliffordHat_laguerreWaveletC_eq_ferrersP`): the constant of the
  second term is `π^{m/2}(α + 2l + m)`; the printed `(√π/2) Γ((m − 1)/2)(α + 2l + m) A_{m−1}` is
  refuted at `m = 3` (`not_forall_cliffordHat_laguerreWaveletC_printed`);
* **`𝓕ψ (𝓕ψ)‾` is real** [BDeSS04, §5, p. 12]: `(−i)ˡuˡ(A + Bξ) = (−ρ)ˡ(A − iB)P⁺ + ρˡ(A + iB)P⁻`
  and its product with the conjugate is `ρ^{2l}(A² + B²) = |𝓕ψ|²`
  (`cliffordHat_laguerreWaveletC_mul_dagger`);
* **the admissibility constant** `C_{l,m,α} = ∫ |𝓕ψ|²/|u|ᵐ` (`laguerreAdmissibility`) is finite for
  `l ≥ 1`, `α > −m/2` (`integrable_norm_sq_cliffordHat_laguerreWaveletC_div`: Plancherel for `|u| ≥ 1`,
  `|𝓕ψ(u)| ≤ |u|ˡ‖e^{−r}r^{α+2l}‖₁` near `0`), positive, equal to `∫ 𝓕ψ(𝓕ψ)‾/|u|ᵐ`, and in Ferrers form
  `C = 2^{m−2}Γ(α + 2l + m)² {π^m I₁ + π^m(α + 2l + m)² I₂}` with `I_j = A_{m−1} ∫₀^∞ …` the radial
  integrals of p. 13 (`laguerreAdmissibility_eq_ferrersP`, `integral_laguerreFerrersIntegrand`), both
  finite (`integrableOn_laguerreFerrersRadial`); the printed second constant
  `(π/4)(Γ((m − 1)/2)(α + 2l + m)A_{m−1})²` is refuted at `m = 3` (`laguerreAdmissibility_ne_printed`).

The paper's sufficient conditions `α ≠ −2l − 1, −2l − 2, …` for the finiteness of the two integrals
are read as `α > −m/2`, which excludes them and is the paper's standing assumption for the wavelets.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Complex Filter Topology Metric
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The sphere integrals -/

/-- `φ = A(|x|²) + B(|x|²) x` in `ℂ_m`. -/
theorem besselPrimitiveC_eq (x : E) :
    besselPrimitiveC m x = (besselProfileA m (‖x‖ ^ 2) : ℂ) • cliffordC m 1 +
      (besselProfileB m (‖x‖ ^ 2) : ℂ) • cliffordVecCL m x := by
  rw [besselPrimitiveC, besselPrimitive_apply, map_add, map_smul, map_smul, ← Complex.coe_smul,
    ← Complex.coe_smul, norm_sq_eq_euclideanNormSq_ofLp]
  rfl

/-- `ω ↦ e^{i⟨x, ω⟩}` is continuous on the sphere. -/
theorem continuous_cexp_I_mul_inner (x : E) :
    Continuous fun ω : unitSphere m => Complex.exp (Complex.I * ⟪x, (ω : E)⟫) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtype_val)))

/-- **The vector plane-wave integral**: `∫_{S^{m−1}} e^{i⟨x, ω⟩} ω dσ(ω) = i(2π)^{m/2} B(|x|²) x`,
`B(r²) = r^{−m/2} J_{m/2}(r)`. -/
theorem integral_sphere_cexp_smul_cliffordVecCL (hm : 0 < m) (x : E) :
    ∫ ω : unitSphere m, Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • cliffordVecCL m (ω : E) ∂sphereMeasure m =
      (Complex.I * ((2 * π) ^ ((m : ℝ) / 2) * besselProfileB m (‖x‖ ^ 2) : ℝ)) • cliffordVecCL m x := by
  have h := integral_sphere_cexp_smul_one_sub hm x
  have hc := continuous_cexp_I_mul_inner x
  have hv : Continuous fun ω : unitSphere m => cliffordVecCL m (ω : E) :=
    (cliffordVecCL m).continuous.comp continuous_subtype_val
  have h1 : Integrable (fun ω : unitSphere m => Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • cliffordC m 1)
      (sphereMeasure m) := integrable_sphereMeasure_of_continuous (hc.smul continuous_const)
  have h2 : Integrable (fun ω : unitSphere m =>
      Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • (Complex.I • cliffordVecCL m (ω : E))) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (hc.smul (hv.const_smul Complex.I))
  have hpt : ∀ ω : unitSphere m, Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • oneSubIVec (ω : E) =
      Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • cliffordC m 1 -
        Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • (Complex.I • cliffordVecCL m (ω : E)) := fun ω => by
    rw [oneSubIVec, smul_sub]; rfl
  simp_rw [hpt] at h
  rw [integral_sub h1 h2, integral_smul_const, integral_sphere_cexp hm] at h
  simp_rw [smul_comm _ Complex.I] at h
  rw [integral_smul, besselPrimitiveC_eq] at h
  have h3 : Complex.I • ∫ ω : unitSphere m, Complex.exp (Complex.I * ⟪x, (ω : E)⟫) • cliffordVecCL m (ω : E)
      ∂sphereMeasure m = -(((2 * π) ^ ((m : ℝ) / 2) * besselProfileB m (‖x‖ ^ 2) : ℝ) : ℂ) • cliffordVecCL m x := by
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h
    rw [← neg_eq_zero, ← h]
    simp only [smul_add]
    push_cast
    module
  have h4 := congrArg (fun v : V => (-Complex.I) • v) h3
  simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h4
  rw [h4]
  congr 1
  push_cast
  ring

/-- **The scalar sphere integral** [BDeSS04, §4, p. 9], citing [Stein]: for `r, ρ > 0` and `ξ ∈ S^{m−1}`,
`∫_{S^{m−1}} exp(−irρ⟨ω, ξ⟩) dS(ω) = (2π)^{m/2} J_{m/2−1}(rρ)/(r^{m/2−1} ρ^{m/2−1})`. -/
theorem integral_sphere_cexp_neg_inner (hm : 0 < m) (ξ : unitSphere m) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) /
        (r ^ ((m : ℝ) / 2 - 1) * ρ ^ ((m : ℝ) / 2 - 1)) : ℝ) : ℂ) := by
  have h := integral_sphere_cexp_neg_besselJ hm ξ hρ hr
  simp_rw [real_inner_comm (ξ : E)]
  rw [h, mul_comm ρ r, mul_comm (ρ ^ _)]

/-- **The vector sphere integral** [BDeSS04, §4, p. 10], in its correct form: for `r, ρ > 0` and
`ξ ∈ S^{m−1}`,
`∫_{S^{m−1}} exp(−irρ⟨ω, ξ⟩) ω dS(ω) = −i(2π)^{m/2} ξ ρ^{1−m/2} r^{1−m/2} J_{m/2}(ρr)`. -/
theorem integral_sphere_cexp_neg_inner_smul (hm : 0 < m) (ξ : unitSphere m) {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) • cliffordVecCL m (ω : E)
      ∂sphereMeasure m =
      (-Complex.I * ((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) * r ^ (1 - (m : ℝ) / 2) *
        besselJ ((m : ℝ) / 2) (ρ * r) : ℝ)) • cliffordVecCL m (ξ : E) := by
  have hξ : ‖(ξ : E)‖ = 1 := by simp
  have hrρ : 0 < r * ρ := mul_pos hr hρ
  have h := integral_sphere_cexp_smul_cliffordVecCL hm (-(r * ρ) • (ξ : E))
  have he : ∀ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) =
      Complex.exp (Complex.I * ⟪-(r * ρ) • (ξ : E), (ω : E)⟫) := fun ω => by
    rw [real_inner_smul_left, real_inner_comm]
    push_cast; ring_nf
  simp_rw [he, h]
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hrρ, hξ, mul_one, besselProfileB_sq hm hrρ,
    map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  have e1 : (r * ρ) ^ (-((m : ℝ) / 2)) * (r * ρ) = ρ ^ (1 - (m : ℝ) / 2) * r ^ (1 - (m : ℝ) / 2) := by
    rw [← mul_rpow hρ.le hr.le, mul_comm ρ r, show 1 - (m : ℝ) / 2 = -((m : ℝ) / 2) + 1 by ring,
      rpow_add_one hrρ.ne']
  rw [mul_comm ρ r]
  have e2 : (((2 * π) ^ ((m : ℝ) / 2) * ((r * ρ) ^ (-((m : ℝ) / 2)) * besselJ ((m : ℝ) / 2) (r * ρ)) : ℝ) : ℂ) *
      ((-(r * ρ) : ℝ) : ℂ) = -(((2 * π) ^ ((m : ℝ) / 2) * ((r * ρ) ^ (-((m : ℝ) / 2)) * (r * ρ)) *
        besselJ ((m : ℝ) / 2) (r * ρ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [mul_assoc, e2, e1]
  push_cast; ring

/-- **The printed vector sphere integral fails** [BDeSS04, §4, p. 10]: the constant
`A_{m−1} 2^{m/2−1} √π Γ((m − 1)/2)` (Funk–Hecke with `A_{m−1}`) for `(2π)^{m/2}` is false at `m = 3`. -/
theorem not_forall_integral_sphere_cexp_neg_inner_smul_printed :
    ¬ ∀ (ξ : unitSphere 3) (r ρ : ℝ), 0 < r → 0 < ρ →
      ∫ ω : unitSphere 3, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin 3)), (ξ : _)⟫))) •
          cliffordVecCL 3 (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereMeasure 3 =
        (-Complex.I * (sphereArea 3 * 2 ^ ((3 : ℝ) / 2 - 1) * √π * Real.Gamma ((3 - 1) / 2) *
          ρ ^ (1 - (3 : ℝ) / 2) * r ^ (1 - (3 : ℝ) / 2) * besselJ ((3 : ℝ) / 2) (ρ * r) : ℝ)) •
          cliffordVecCL 3 (ξ : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  obtain ⟨r, hr, hJ⟩ := exists_besselJ_ne_zero (ν := (3 : ℝ) / 2) (by norm_num)
  set ξ : unitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := h ξ r 1 hr one_pos
  have h2 := integral_sphere_cexp_neg_inner_smul (m := 3) (by norm_num) ξ hr one_pos
  simp only [Nat.cast_ofNat] at h2
  rw [h2] at h1
  have hv : cliffordVecCL 3 (ξ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cliffordVecCL]; simp [ξ]
  have h3 := smul_left_injective ℂ hv h1
  simp only [neg_mul, neg_inj, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false] at h3
  have h6 := Complex.ofReal_injective h3
  simp only [one_rpow, mul_one, one_mul] at h6
  have h5 : r ^ (1 - (3 : ℝ) / 2) * besselJ ((3 : ℝ) / 2) r ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos hr _).ne' hJ
  have h7 : (2 * π) ^ ((3 : ℝ) / 2) = sphereArea 3 * 2 ^ ((3 : ℝ) / 2 - 1) * √π * Real.Gamma ((3 - 1) / 2) :=
    mul_right_cancel₀ h5 (by linear_combination h6)
  rw [sphereArea_three, show (3 - 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
    show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one,
    show (1 + 1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, mul_rpow (by norm_num) pi_pos.le, ← sqrt_eq_rpow,
    ← sqrt_eq_rpow] at h7
  have : 0 < √2 * √π := by positivity
  nlinarith [pi_pos]

/-! ## Polar coordinates: display (6) -/

/-- `e^{−|x|}|x|^β` is integrable on `ℝᵐ` for `β > −m`. -/
theorem integrable_exp_neg_norm_mul_rpow (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) :
    Integrable (fun x : E => Real.exp (-‖x‖) * ‖x‖ ^ β) := by
  refine (integrable_norm_expRpowPoly_comp_norm hm hβ 1).congr (Eventually.of_forall fun x => ?_)
  simp only [expRpowPoly, Polynomial.eval_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

/-- The Fourier transform of `e^{−r} r^β P⁺` split into its scalar and vector parts,
`½ ∫ e^{−i⟨x, u⟩} e^{−r} r^β dx + (i/2) ∫ e^{−i⟨x, u⟩} e^{−r} r^β ω dx`. -/
theorem cliffordHat_expRpow_heavisidePos_eq (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) (u : E) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) u =
      ((1 / 2 : ℂ) * ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) * ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ)) •
          cliffordC m 1 +
        (Complex.I / 2) • ∫ x : E, (Complex.exp (-(Complex.I * ⟪x, u⟫)) *
          ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) • cliffordVecCL m x := by
  have hI := integrable_exp_neg_norm_mul_rpow hm hβ
  have hce : Continuous fun x : E => Complex.exp (-(Complex.I * ⟪x, u⟫)) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg)
  have hcm : AEStronglyMeasurable (fun x : E => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hI.aestronglyMeasurable
  have h1 : Integrable fun x : E =>
      (Complex.exp (-(Complex.I * ⟪x, u⟫)) * ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ)) • cliffordC m 1 := by
    refine Integrable.smul_const ?_ _
    refine hI.mono' (hce.aestronglyMeasurable.mul hcm) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h2 : Integrable fun x : E => (Complex.exp (-(Complex.I * ⟪x, u⟫)) *
      ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) • cliffordVecCL m x := by
    have hm2 : AEStronglyMeasurable (fun x : E => ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hI.aestronglyMeasurable.mul (measurable_norm.inv.aestronglyMeasurable))
    refine hI.mono' ((hce.aestronglyMeasurable.mul hm2).smul (cliffordVecCL m).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_cliffordVecCL]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [norm_zero, inv_zero, mul_zero]; positivity
    · rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one]
  have hpt : ∀ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) •
      (((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) =
      (1 / 2 : ℂ) • ((Complex.exp (-(Complex.I * ⟪x, u⟫)) * ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ)) •
        cliffordC m 1) + (Complex.I / 2) • ((Complex.exp (-(Complex.I * ⟪x, u⟫)) *
          ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) • cliffordVecCL m x) := fun x => by
    rw [heavisidePos_eq]
    push_cast
    rw [show Complex.I / (2 * (‖x‖ : ℂ)) = Complex.I / 2 * (‖x‖ : ℂ)⁻¹ by ring]
    module
  rw [cliffordHat]
  simp_rw [hpt]
  have hadd := integral_add (h1.smul (1 / 2 : ℂ)) (h2.smul (Complex.I / 2))
  simp only [Pi.smul_apply] at hadd
  rw [hadd, integral_smul, integral_smul, integral_smul_const, smul_smul]

/-- **Display (6)** [BDeSS04, §4, p. 9]: with `u = ρξ`, `ξ ∈ S^{m−1}`, polar coordinates `x = rω` give
`𝓕(e^{−|x|}|x|^β P⁺)(u) = ½ ∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS(ω) dr
  + (i/2) ∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} ω dS(ω) dr`, `β > −m` (the paper's
`β = α + 2l`). -/
theorem cliffordHat_expRpow_heavisidePos_polar (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) (ρ : ℝ)
    (ξ : unitSphere m) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) (ρ • (ξ : E)) =
      ((1 / 2 : ℂ) * ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) *
          ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) ∂sphereMeasure m) •
          cliffordC m 1 +
        (Complex.I / 2) • ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) •
          ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) • cliffordVecCL m (ω : E)
            ∂sphereMeasure m := by
  have hI := integrable_exp_neg_norm_mul_rpow hm hβ
  have hce : Continuous fun x : E => Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg)
  have h1 : Integrable fun x : E =>
      Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) * ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) := by
    refine hI.mono' (hce.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hI.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h2 : Integrable fun x : E => (Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) *
      ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) • cliffordVecCL m x := by
    have hm2 : AEStronglyMeasurable (fun x : E => ((Real.exp (-‖x‖) * ‖x‖ ^ β * ‖x‖⁻¹ : ℝ) : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hI.aestronglyMeasurable.mul (measurable_norm.inv.aestronglyMeasurable))
    refine hI.mono' ((hce.aestronglyMeasurable.mul hm2).smul (cliffordVecCL m).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_cliffordVecCL]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [norm_zero, inv_zero, mul_zero]; positivity
    · rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one]
  have hpow : ∀ r : ℝ, 0 < r → Real.exp (-r) * r ^ β * r ^ (m - 1) = Real.exp (-r) * r ^ (β + m - 1) := by
    intro r hr
    rw [mul_assoc, ← rpow_natCast, ← rpow_add hr, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring_nf
  have hn : ∀ r : ℝ, 0 < r → ∀ ω : unitSphere m, ‖r • (ω : E)‖ = r := fun r hr ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; simp
  have hin : ∀ r : ℝ, ∀ ω : unitSphere m, ⟪r • (ω : E), ρ • (ξ : E)⟫ = r * ρ * ⟪(ω : E), (ξ : E)⟫ :=
    fun r ω => by rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [cliffordHat_expRpow_heavisidePos_eq hm hβ, ClassicalAnalysis.integral_eq_integral_Ioi_sphere hm h1,
    ClassicalAnalysis.integral_eq_integral_Ioi_sphere hm h2]
  have e2 : ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • ∫ ω : unitSphere m,
      (Complex.exp (-(Complex.I * ⟪r • (ω : E), ρ • (ξ : E)⟫)) *
        ((Real.exp (-‖r • (ω : E)‖) * ‖r • (ω : E)‖ ^ β * ‖r • (ω : E)‖⁻¹ : ℝ) : ℂ)) •
          cliffordVecCL m (r • (ω : E)) ∂sphereMeasure m =
      ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) •
        ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) • cliffordVecCL m (ω : E)
          ∂sphereMeasure m := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    have hpt : ∀ ω : unitSphere m, (Complex.exp (-(Complex.I * ⟪r • (ω : E), ρ • (ξ : E)⟫)) *
        ((Real.exp (-‖r • (ω : E)‖) * ‖r • (ω : E)‖ ^ β * ‖r • (ω : E)‖⁻¹ : ℝ) : ℂ)) •
          cliffordVecCL m (r • (ω : E)) = ((Real.exp (-r) * r ^ β : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) • cliffordVecCL m (ω : E)) := fun ω => by
      rw [hn r hr, hin, cliffordVecCL_real_smul, smul_smul, smul_smul]
      congr 1
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast
      field_simp
    simp_rw [hpt]
    rw [integral_smul, ← hpow r hr, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast; ring
  have e1 : ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • ∫ ω : unitSphere m,
      Complex.exp (-(Complex.I * ⟪r • (ω : E), ρ • (ξ : E)⟫)) *
        ((Real.exp (-‖r • (ω : E)‖) * ‖r • (ω : E)‖ ^ β : ℝ) : ℂ) ∂sphereMeasure m =
      ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) *
        ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) ∂sphereMeasure m := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    simp only [hn r hr, hin]
    rw [integral_mul_const, ← hpow r hr, Complex.real_smul]
    push_cast; ring
  rw [e1, e2]

/-! ## The radial form -/

variable (m) in
/-- The scalar coefficient `A(ρ) = ((2π)^{m/2}/2) ρ^{1−m/2} ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2−1}(rρ) dr` of
`𝓕(e^{−|x|}|x|^β P⁺)(ρξ)`. -/
def laguerreHatScalar (β ρ : ℝ) : ℝ :=
  (2 * π) ^ ((m : ℝ) / 2) / 2 * ρ ^ (1 - (m : ℝ) / 2) *
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (β + m / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ)

variable (m) in
/-- The vector coefficient `B(ρ) = ((2π)^{m/2}/2) ρ^{1−m/2} ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2}(ρr) dr` of
`𝓕(e^{−|x|}|x|^β P⁺)(ρξ)`. -/
def laguerreHatVector (β ρ : ℝ) : ℝ :=
  (2 * π) ^ ((m : ℝ) / 2) / 2 * ρ ^ (1 - (m : ℝ) / 2) *
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (β + m / 2) * besselJ ((m : ℝ) / 2) (ρ * r)

/-- **The Bessel form** [BDeSS04, §4, pp. 9–10]: for `ρ > 0`, `ξ ∈ S^{m−1}`, `β > −m`,
`𝓕(e^{−|x|}|x|^β P⁺)(ρξ) = ((2π)^{m/2}/2) ρ^{1−m/2} [∫₀^∞ e^{−r} r^{β+m/2} J_{m/2−1}(rρ) dr
  + ξ ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2}(ρr) dr] = A(ρ) + B(ρ) ξ`, with `(i/2)(−i) = 1/2` in the vector part. -/
theorem cliffordHat_expRpow_heavisidePos_bessel (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) {ρ : ℝ}
    (hρ : 0 < ρ) (ξ : unitSphere m) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) (ρ • (ξ : E)) =
      (laguerreHatScalar m β ρ : ℂ) • cliffordC m 1 + (laguerreHatVector m β ρ : ℂ) • cliffordVecCL m (ξ : E) := by
  rw [cliffordHat_expRpow_heavisidePos_polar hm hβ ρ ξ]
  have e1 : ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) *
      ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) ∂sphereMeasure m =
      ∫ r in Ioi (0 : ℝ), (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) *
        (Real.exp (-r) * r ^ (β + m / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [integral_sphere_cexp_neg_inner hm ξ hr hρ, ← Complex.ofReal_mul]
    congr 1
    have hr1 : r ^ (β + m - 1) = r ^ (β + m / 2) * r ^ ((m : ℝ) / 2 - 1) := by
      rw [← rpow_add hr]; ring_nf
    have hρ2 : ρ ^ (1 - (m : ℝ) / 2) = (ρ ^ ((m : ℝ) / 2 - 1))⁻¹ := by
      rw [← rpow_neg hρ.le]; ring_nf
    rw [hr1, hρ2]
    have ha : r ^ ((m : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hr _).ne'
    have hb : ρ ^ ((m : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hρ _).ne'
    generalize r ^ ((m : ℝ) / 2 - 1) = a at ha ⊢
    generalize ρ ^ ((m : ℝ) / 2 - 1) = b at hb ⊢
    field_simp
  have e2 : ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) •
      ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (ξ : E)⟫))) • cliffordVecCL m (ω : E)
        ∂sphereMeasure m =
      ∫ r in Ioi (0 : ℝ), (-Complex.I * (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) *
        (Real.exp (-r) * r ^ (β + m / 2) * besselJ ((m : ℝ) / 2) (ρ * r)) : ℝ) : ℂ)) • cliffordVecCL m (ξ : E) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [integral_sphere_cexp_neg_inner_smul hm ξ hr hρ, smul_smul]
    congr 1
    have hr1 : r ^ (β + m - 1) * r ^ (1 - (m : ℝ) / 2) = r ^ (β + m / 2) := by
      rw [← rpow_add hr]; ring_nf
    rw [← hr1]
    push_cast; ring
  rw [e1, e2, integral_smul_const, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_const_mul,
    smul_smul, laguerreHatScalar, laguerreHatVector, integral_const_mul]
  congr 2
  · push_cast; ring
  · rw [show ∀ z : ℂ, Complex.I / 2 * (-Complex.I * z) = z / 2 from fun z => by
      ring_nf; rw [Complex.I_sq]; ring]
    push_cast; ring

/-! ## The Ferrers forms and display (7) -/

/-- `(2π)^{m/2}/2 = 2^{m/2−1} π^{m/2}`. -/
theorem two_pi_rpow_div_two (m : ℕ) :
    (2 * π) ^ ((m : ℝ) / 2) / 2 = 2 ^ ((m : ℝ) / 2 - 1) * π ^ ((m : ℝ) / 2) := by
  rw [mul_rpow (by norm_num) pi_pos.le, rpow_sub (by norm_num), rpow_one]
  ring

/-- **The scalar coefficient in Ferrers form** [BDeSS04, §4, p. 10], citing [Ditkin–Prudnikov]: for
`ρ > 0`, `α > −m`, `A(ρ) = 2^{m/2−1} π^{m/2} Γ(α + 2l + m) ρ^{1−m/2} (1 + ρ²)^{−(α+2l+m/2+1)/2}
P^{1−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})` at `β = α + 2l`. -/
theorem laguerreHatScalar_eq_ferrersP (hm : 1 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    laguerreHatScalar m (α + 2 * l) ρ = 2 ^ ((m : ℝ) / 2 - 1) * π ^ ((m : ℝ) / 2) * Real.Gamma (α + 2 * l + m) *
      ρ ^ (1 - (m : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  rw [laguerreHatScalar, integral_exp_neg_mul_rpow_mul_besselJ_dim hm l hα hρ, two_pi_rpow_div_two]
  ring

/-- **The vector coefficient in Ferrers form** [BDeSS04, §4, p. 11]: for `ρ > 0`, `α > −m`,
`B(ρ) = 2^{m/2−1} π^{m/2} (α + 2l + m) Γ(α + 2l + m) ρ^{1−m/2} (1 + ρ²)^{−(α+2l+m/2+1)/2}
P^{−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})` at `β = α + 2l`. -/
theorem laguerreHatVector_eq_ferrersP (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    laguerreHatVector m (α + 2 * l) ρ = 2 ^ ((m : ℝ) / 2 - 1) * π ^ ((m : ℝ) / 2) * (α + 2 * l + m) *
      Real.Gamma (α + 2 * l + m) * ρ ^ (1 - (m : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hpos : 0 < α + 2 * l + m := by have := l.cast_nonneg (α := ℝ); linarith
  rw [laguerreHatVector, integral_exp_neg_mul_rpow_mul_besselJ_dim_succ m l hα hρ, two_pi_rpow_div_two,
    Real.Gamma_add_one hpos.ne']
  ring

/-- `|u| (u/|u|) = u`. -/
theorem norm_smul_unitSphereNormalize {u : E} (hu : u ≠ 0) :
    ‖u‖ • ((unitSphereNormalize hu : unitSphere m) : E) = u := by
  simp [unitSphereNormalize, smul_inv_smul₀ (norm_ne_zero_iff.2 hu)]

/-- **The radial form off the origin**: `𝓕(e^{−|x|}|x|^β P⁺)(u) = A(|u|) + B(|u|) u/|u|`, `u ≠ 0`. -/
theorem cliffordHat_expRpow_heavisidePos_eq_radial (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) {u : E}
    (hu : u ≠ 0) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) u =
      (laguerreHatScalar m β ‖u‖ : ℂ) • cliffordC m 1 +
        (laguerreHatVector m β ‖u‖ : ℂ) • cliffordVecCL m (‖u‖⁻¹ • u) := by
  have h := cliffordHat_expRpow_heavisidePos_bessel hm hβ (norm_pos_iff.2 hu) (unitSphereNormalize hu)
  rwa [norm_smul_unitSphereNormalize hu] at h

/-- **Display (7), corrected** [BDeSS04, §4, p. 11]: for `m ≥ 2`, `α > −m` and `u ≠ 0`,
`𝓕(ψ_{l,m,α})(u) = (−i)ˡ 2^{m/2−1} Γ(α + 2l + m) |u|^{1−m/2}/(1 + |u|²)^{(α+2l+m/2+1)/2} uˡ
  {π^{m/2} P^{1−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2})
    + π^{m/2} (α + 2l + m) (u/|u|) P^{−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2})}`. -/
theorem cliffordHat_laguerreWaveletC_eq_ferrersP (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {u : E}
    (hu : u ≠ 0) :
    cliffordHat (laguerreWaveletC m l α) u =
      (-Complex.I) ^ l • ((2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (α + 2 * l + m) * ‖u‖ ^ (1 - (m : ℝ) / 2) /
          (1 + ‖u‖ ^ 2) ^ ((α + 2 * l + m / 2 + 1) / 2) : ℝ) : ℂ) •
        cliffordCoordMul (vecPowC m u l)
          (((π ^ ((m : ℝ) / 2) * ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
              cliffordC m 1 +
            ((π ^ ((m : ℝ) / 2) * (α + 2 * l + m) *
              ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
              cliffordVecCL m (‖u‖⁻¹ • u)) := by
  have hm0 : 0 < m := by omega
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hl := l.cast_nonneg (α := ℝ)
  rw [cliffordHat_laguerreWaveletC hm l hα, cliffordHat_expRpow_heavisidePos_eq_radial hm0 (by linarith) hu,
    laguerreHatScalar_eq_ferrersP (by omega) l hα hρ, laguerreHatVector_eq_ferrersP l hα hρ]
  conv_rhs => rw [← cliffordCoordMul_smul_right]
  congr 2
  have h1 : (1 + ‖u‖ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) = ((1 + ‖u‖ ^ 2) ^ ((α + 2 * l + m / 2 + 1) / 2))⁻¹ := by
    rw [← rpow_neg (by positivity)]; ring_nf
  rw [h1, smul_add, smul_smul, smul_smul]
  congr 2
  · push_cast; ring
  · push_cast; ring

/-! ## Cancellation in the basis `1, ω` -/

/-- `uˡuˡ = (−|u|²)ˡ`, `u ≠ 0`. -/
theorem vecPowC_mul_vecPowC_self {u : E} (hu : u ≠ 0) (l : ℕ) :
    cliffordCoordMul (vecPowC m u l) (vecPowC m u l) = ((-(‖u‖ ^ 2 : ℝ) : ℂ) ^ l) • cliffordC m 1 := by
  rw [vecPowC_eq_axialC hu, axialC_mul hu, ← mul_pow, ← mul_pow,
    show (-Complex.I * ‖u‖) * (-Complex.I * ‖u‖) = (-(‖u‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring_nf; rw [Complex.I_sq]; ring,
    show (Complex.I * ‖u‖) * (Complex.I * ‖u‖) = (-(‖u‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring_nf; rw [Complex.I_sq]; ring,
    ← axialC_one u, axialC_smul, mul_one]

/-- Left multiplication by `uˡ` is injective, `u ≠ 0`. -/
theorem cliffordCoordMul_vecPowC_injective {u : E} (hu : u ≠ 0) (l : ℕ) {X Y : V}
    (h : cliffordCoordMul (vecPowC m u l) X = cliffordCoordMul (vecPowC m u l) Y) : X = Y := by
  have h1 := congrArg (cliffordCoordMul (vecPowC m u l)) h
  rw [← cliffordCoordMul_assoc, ← cliffordCoordMul_assoc, vecPowC_mul_vecPowC_self hu,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_one_left,
    cliffordCoordMul_cliffordC_one_left] at h1
  have hc : ((-(‖u‖ ^ 2 : ℝ) : ℂ) ^ l) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hu))))
  exact smul_right_injective V hc h1

/-- `1` and `x` are linearly independent in `ℂ_m`, `x ≠ 0`. -/
theorem smul_one_add_smul_cliffordVecCL_inj {x : E} (hx : x ≠ 0) {a b a' b' : ℂ}
    (h : a • cliffordC m 1 + b • cliffordVecCL m x = a' • cliffordC m 1 + b' • cliffordVecCL m x) :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun v : V => v ∅) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty, cliffordVecCL_apply,
    cliffordC_euclideanVec_empty, mul_zero, add_zero, mul_one] at h0
  subst h0
  have hv : cliffordVecCL m x ≠ 0 := by rw [← norm_ne_zero_iff, norm_cliffordVecCL]; exact norm_ne_zero_iff.2 hx
  exact ⟨rfl, smul_left_injective ℂ hv (add_left_cancel h)⟩

/-- **The printed display (7) fails** [BDeSS04, §4, p. 11]: with the second constant
`(√π/2) Γ((m − 1)/2)(α + 2l + m) A_{m−1}` (from the printed Funk–Hecke constant) for
`π^{m/2}(α + 2l + m)`, (7) is false at `m = 3` for every `l` and `α > −3`. -/
theorem not_forall_cliffordHat_laguerreWaveletC_printed (l : ℕ) {α : ℝ} (hα : -3 < α) :
    ¬ ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
      cliffordHat (laguerreWaveletC 3 l α) u =
        (-Complex.I) ^ l • ((2 ^ ((3 : ℝ) / 2 - 1) * Real.Gamma (α + 2 * l + 3) * ‖u‖ ^ (1 - (3 : ℝ) / 2) /
            (1 + ‖u‖ ^ 2) ^ ((α + 2 * l + 3 / 2 + 1) / 2) : ℝ) : ℂ) •
          cliffordCoordMul (vecPowC 3 u l)
            (((π ^ ((3 : ℝ) / 2) * ferrersP (α + 2 * l + 3 / 2) (1 - 3 / 2) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
                cliffordC 3 1 +
              ((√π / 2 * Real.Gamma ((3 - 1) / 2) * (α + 2 * l + 3) * sphereArea 3 *
                ferrersP (α + 2 * l + 3 / 2) (-(3 / 2)) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
                cliffordVecCL 3 (‖u‖⁻¹ • u)) := by
  intro h
  have hl := l.cast_nonneg (α := ℝ)
  obtain ⟨ρ, hρ, hP⟩ := exists_ferrersP_ne_zero (α + 2 * l + 3 / 2) (μ := -(3 / 2)) (by norm_num)
  set u : EuclideanSpace ℝ (Fin 3) := ρ • EuclideanSpace.single 0 1 with hu_def
  have hnu : ‖u‖ = ρ := by simp [hu_def, norm_smul, abs_of_pos hρ]
  have hu : u ≠ 0 := by rw [← norm_ne_zero_iff, hnu]; exact hρ.ne'
  have h1 := h u hu
  have h2 := cliffordHat_laguerreWaveletC_eq_ferrersP (m := 3) (by norm_num) l (α := α) (by norm_num; linarith) hu
  simp only [Nat.cast_ofNat] at h2
  rw [h2] at h1
  have h3 := smul_right_injective _ (pow_ne_zero l (neg_ne_zero.2 Complex.I_ne_zero)) h1
  have hK : ((2 ^ ((3 : ℝ) / 2 - 1) * Real.Gamma (α + 2 * l + 3) * ‖u‖ ^ (1 - (3 : ℝ) / 2) /
      (1 + ‖u‖ ^ 2) ^ ((α + 2 * l + 3 / 2 + 1) / 2) : ℝ) : ℂ) ≠ 0 := by
    have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 2 * l + 3 by linarith)
    have hn : 0 < ‖u‖ := by rw [hnu]; exact hρ
    exact Complex.ofReal_ne_zero.2 (ne_of_gt (div_pos (mul_pos (mul_pos (by positivity) hΓ)
      (rpow_pos_of_pos hn _)) (by positivity)))
  have h4 := cliffordCoordMul_vecPowC_injective hu l (smul_right_injective _ hK h3)
  have h5 := (smul_one_add_smul_cliffordVecCL_inj (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu)) hu) h4).2
  have h6 := Complex.ofReal_injective h5
  rw [hnu, sphereArea_three, show (3 - 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one] at h6
  have hβ : α + 2 * l + 3 ≠ 0 := by linarith
  have h7 : π ^ ((3 : ℝ) / 2) = √π / 2 * 1 * 4 * π :=
    mul_right_cancel₀ (mul_ne_zero hβ hP) (by linear_combination h6)
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, ← sqrt_eq_rpow] at h7
  have : 0 < π * √π := by positivity
  nlinarith

/-! ## `𝓕ψ (𝓕ψ)‾` is real -/

/-- `a + b u/|u| = (a − ib) P⁺ + (a + ib) P⁻`, `u ≠ 0`. -/
theorem smul_one_add_smul_unit_eq_axialC {u : E} (hu : u ≠ 0) (a b : ℂ) :
    a • cliffordC m 1 + b • cliffordVecCL m (‖u‖⁻¹ • u) =
      axialC m (a - Complex.I * b) (a + Complex.I * b) u := by
  have hr : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  rw [axialC_eq, cliffordVecCL_real_smul, smul_smul]
  congr 2
  · ring
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- `(−i)ˡ uˡ (A + B u/|u|) = (−|u|)ˡ(A − iB) P⁺ + |u|ˡ(A + iB) P⁻`, `u ≠ 0`. -/
theorem neg_I_pow_smul_vecPowC_mul_eq_axialC {u : E} (hu : u ≠ 0) (l : ℕ) (A B : ℝ) :
    (-Complex.I) ^ l • cliffordCoordMul (vecPowC m u l)
        ((A : ℂ) • cliffordC m 1 + (B : ℂ) • cliffordVecCL m (‖u‖⁻¹ • u)) =
      axialC m ((((-‖u‖) ^ l : ℝ) : ℂ) * (A - Complex.I * B)) (((‖u‖ ^ l : ℝ) : ℂ) * (A + Complex.I * B)) u := by
  rw [smul_one_add_smul_unit_eq_axialC hu, vecPowC_eq_axialC hu, axialC_mul hu, axialC_smul, ← mul_assoc,
    ← mul_assoc, ← mul_pow, ← mul_pow]
  rw [show -Complex.I * (-Complex.I * (‖u‖ : ℂ)) = (-‖u‖ : ℝ) by
      push_cast; ring_nf; rw [Complex.I_sq]; ring,
    show -Complex.I * (Complex.I * (‖u‖ : ℂ)) = (‖u‖ : ℝ) by
      ring_nf; rw [Complex.I_sq]; ring]
  push_cast; rfl

/-- `cP⁺ + cP⁻ = c`. -/
theorem axialC_self (c : ℂ) (x : E) : axialC m c c x = c • cliffordC m 1 := by
  rw [← axialC_one x, axialC_smul, mul_one]

/-- **The product with the conjugate is real**: for `G = (−i)ˡ uˡ (A + B u/|u|)`, `A, B` real and
`u ≠ 0`, `G G‾ = G‾ G = |u|^{2l}(A² + B²)` and `|G|² = |u|^{2l}(A² + B²)`. -/
theorem neg_I_pow_smul_vecPowC_mul_dagger {u : E} (hu : u ≠ 0) (l : ℕ) (A B : ℝ) :
    let G := (-Complex.I) ^ l • cliffordCoordMul (vecPowC m u l)
      ((A : ℂ) • cliffordC m 1 + (B : ℂ) • cliffordVecCL m (‖u‖⁻¹ • u))
    cliffordCoordMul G (cliffordDagger m G) = ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) • cliffordC m 1 ∧
      cliffordCoordMul (cliffordDagger m G) G = ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) • cliffordC m 1 ∧
      ‖G‖ ^ 2 = ‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) := by
  intro G
  have hG : G = axialC m ((((-‖u‖) ^ l : ℝ) : ℂ) * (A - Complex.I * B))
      (((‖u‖ ^ l : ℝ) : ℂ) * (A + Complex.I * B)) u := neg_I_pow_smul_vecPowC_mul_eq_axialC hu l A B
  have hs : ((-‖u‖) ^ l) ^ 2 = ‖u‖ ^ (2 * l) := by
    rw [← pow_mul, mul_comm l 2, pow_mul, neg_sq, ← pow_mul]
  have ht : (‖u‖ ^ l) ^ 2 = ‖u‖ ^ (2 * l) := by rw [← pow_mul, mul_comm]
  have key : ∀ s : ℝ, s ^ 2 = ‖u‖ ^ (2 * l) → ∀ σ : ℂ, σ ^ 2 = -1 →
      ((s : ℂ) * (A - σ * B)) * ((s : ℂ) * (A + σ * B)) = ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) := by
    intro s hs σ hσ
    have hs' : (s : ℂ) ^ 2 = ((‖u‖ ^ (2 * l) : ℝ) : ℂ) := by exact_mod_cast hs
    rw [Complex.ofReal_mul, ← hs']
    push_cast
    linear_combination (-(s : ℂ) ^ 2 * (B : ℂ) ^ 2) * hσ
  have hconj : cliffordDagger m G = axialC m ((((-‖u‖) ^ l : ℝ) : ℂ) * (A + Complex.I * B))
      (((‖u‖ ^ l : ℝ) : ℂ) * (A - Complex.I * B)) u := by
    rw [hG, cliffordDagger_axialC]
    congr 1 <;> simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I] <;> ring
  have key' : ∀ s : ℝ, s ^ 2 = ‖u‖ ^ (2 * l) →
      ((s : ℂ) * (A + Complex.I * B)) * ((s : ℂ) * (A - Complex.I * B)) =
        ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) := fun s hs => by
    rw [mul_comm]; exact key s hs _ Complex.I_sq
  have h1 : cliffordCoordMul G (cliffordDagger m G) =
      ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) • cliffordC m 1 := by
    rw [hconj, hG, axialC_mul hu, key _ hs _ Complex.I_sq, key' _ ht, axialC_self]
  have h2 : cliffordCoordMul (cliffordDagger m G) G =
      ((‖u‖ ^ (2 * l) * (A ^ 2 + B ^ 2) : ℝ) : ℂ) • cliffordC m 1 := by
    rw [hconj, hG, axialC_mul hu, key' _ hs, key _ ht _ Complex.I_sq, axialC_self]
  refine ⟨h1, h2, ?_⟩
  have h3 := norm_sq_eq_cliffordDagger_mul_self G
  rw [h2] at h3
  simp only [PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty, mul_one] at h3
  exact_mod_cast h3

/-- `(z · 1)(z · 1)‾ = |z · 1|²`. -/
theorem smul_one_mul_dagger (z : ℂ) :
    cliffordCoordMul (z • cliffordC m 1) (cliffordDagger m (z • cliffordC m 1)) =
      ((‖z • cliffordC m 1‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  rw [cliffordDagger_smul, cliffordDagger_cliffordC_one, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC_one_left, smul_smul, Complex.mul_conj', norm_smul, norm_cliffordC_one, mul_one]
  push_cast; rfl

/-- `𝓕(e^{−|x|}|x|^β P⁺)(0)` is a scalar. -/
theorem cliffordHat_expRpow_heavisidePos_zero (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) :
    ∃ z : ℂ, cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) 0 =
      z • cliffordC m 1 := by
  set ξ : unitSphere m := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩
  have h := cliffordHat_expRpow_heavisidePos_polar hm hβ 0 ξ
  rw [zero_smul] at h
  have h0 : ∫ ω : unitSphere m, cliffordVecCL m (ω : E) ∂sphereMeasure m = 0 :=
    integral_sphere_cliffordC_euclideanVec
  rw [h]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul, h0, smul_zero,
    integral_zero, add_zero]
  exact ⟨_, rfl⟩

/-- **`𝓕ψ (𝓕ψ)‾ = |𝓕ψ|²`** for the Clifford–Laguerre wavelets, at every `u`, `m ≥ 2`, `α > −m`. -/
theorem cliffordHat_laguerreWaveletC_mul_dagger (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) (u : E) :
    cliffordCoordMul (cliffordHat (laguerreWaveletC m l α) u)
        (cliffordDagger m (cliffordHat (laguerreWaveletC m l α) u)) =
      ((‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  have hm0 : 0 < m := by omega
  have hl := l.cast_nonneg (α := ℝ)
  rcases eq_or_ne u 0 with rfl | hu
  · obtain ⟨z, hz⟩ := cliffordHat_expRpow_heavisidePos_zero hm0 (β := α + 2 * l) (by linarith)
    have h0 : ∃ w : ℂ, cliffordHat (laguerreWaveletC m l α) 0 = w • cliffordC m 1 := by
      rw [cliffordHat_laguerreWaveletC hm l hα, hz]
      rcases l with _ | l
      · exact ⟨z, by simp [vecPowC, cliffordCoordMul_cliffordC_one_left]⟩
      · refine ⟨0, ?_⟩
        simp [vecPowC, cliffordCoordMul]
    obtain ⟨w, hw⟩ := h0
    rw [hw, smul_one_mul_dagger]
  · rw [cliffordHat_laguerreWaveletC hm l hα, cliffordHat_expRpow_heavisidePos_eq_radial hm0 (by linarith) hu]
    obtain ⟨h1, -, h3⟩ := neg_I_pow_smul_vecPowC_mul_dagger hu l (laguerreHatScalar m (α + 2 * l) ‖u‖)
      (laguerreHatVector m (α + 2 * l) ‖u‖)
    rw [h1, h3]

/-- **`𝓕ψ (𝓕ψ)‾` is real valued** [BDeSS04, §5, p. 12], `m ≥ 2`, `α > −m`. -/
theorem exists_cliffordHat_laguerreWaveletC_mul_dagger_eq (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α)
    (u : E) : ∃ c : ℝ, cliffordCoordMul (cliffordHat (laguerreWaveletC m l α) u)
        (cliffordDagger m (cliffordHat (laguerreWaveletC m l α) u)) = (c : ℂ) • cliffordC m 1 :=
  ⟨_, cliffordHat_laguerreWaveletC_mul_dagger hm l hα u⟩

/-- `|𝓕ψ(u)|² = |u|^{2l}(A(|u|)² + B(|u|)²)`, `u ≠ 0`. -/
theorem norm_sq_cliffordHat_laguerreWaveletC (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {u : E}
    (hu : u ≠ 0) :
    ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 =
      ‖u‖ ^ (2 * l) * (laguerreHatScalar m (α + 2 * l) ‖u‖ ^ 2 + laguerreHatVector m (α + 2 * l) ‖u‖ ^ 2) := by
  have hl := l.cast_nonneg (α := ℝ)
  rw [cliffordHat_laguerreWaveletC hm l hα, cliffordHat_expRpow_heavisidePos_eq_radial (by omega) (by linarith) hu]
  exact (neg_I_pow_smul_vecPowC_mul_dagger hu l _ _).2.2

/-- `|𝓕(e^{−|x|}|x|^β P⁺)(u)|² = A(|u|)² + B(|u|)²`, `u ≠ 0`. -/
theorem norm_sq_cliffordHat_expRpow_heavisidePos (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) {u : E}
    (hu : u ≠ 0) :
    ‖cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x) u‖ ^ 2 =
      laguerreHatScalar m β ‖u‖ ^ 2 + laguerreHatVector m β ‖u‖ ^ 2 := by
  have h := (neg_I_pow_smul_vecPowC_mul_dagger hu 0 (laguerreHatScalar m β ‖u‖) (laguerreHatVector m β ‖u‖)).2.2
  simp only [pow_zero, one_smul, vecPowC, cliffordCoordMul_cliffordC_one_left, mul_zero, one_mul] at h
  rw [cliffordHat_expRpow_heavisidePos_eq_radial hm hβ hu, h]

/-! ## The admissibility constant -/

/-- `𝓕ψ ∈ L²` for `α > −m/2` (Plancherel for `L¹ ∩ L²`). -/
theorem memLp_two_cliffordHat_laguerreWaveletC (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    MemLp (cliffordHat (laguerreWaveletC m l α)) 2 := by
  have hα' : -(m : ℝ) < α := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                linarith
  have hint := integrable_laguerreWaveletC hm l hα'
  have hL2 := memLp_two_laguerreWaveletC hm l hα
  set ψ := laguerreWaveletC m l α
  have hae := hint.aestronglyMeasurable
  have hψ : ψ =ᵐ[volume] hae.mk ψ := hae.ae_eq_mk
  have hG := (memLp_integral_cexp_smul hae.stronglyMeasurable_mk.measurable (hint.congr hψ)
    (hL2.ae_eq hψ)).1
  have hcomp := hG.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
  refine hcomp.ae_eq (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply]
  rw [cliffordHat_congr_ae hψ, cliffordHat]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_neg_left, real_inner_comm u x, Complex.ofReal_neg, mul_neg]

/-- **The admissibility constant is finite** [BDeSS04, §5, p. 13]: for `m ≥ 2`, `l ≥ 1` and
`α > −m/2`, `u ↦ |𝓕ψ_{l,m,α}(u)|²/|u|ᵐ` is integrable. -/
theorem integrable_norm_sq_cliffordHat_laguerreWaveletC_div (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ}
    (hα : -(m : ℝ) / 2 < α) :
    Integrable (fun u : E => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα' : -(m : ℝ) < α := by linarith
  have hlR : (0 : ℝ) ≤ l := l.cast_nonneg
  have hF := memLp_two_cliffordHat_laguerreWaveletC hm0 l hα
  have hF2 : Integrable fun u : E => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hmeas : AEStronglyMeasurable (fun u : E => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m)
      volume :=
    (hF2.aestronglyMeasurable.aemeasurable.div (measurable_norm.pow_const m).aemeasurable).aestronglyMeasurable
  set g : E → V := fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ (α + 2 * l) : ℝ) : ℂ) • heavisidePos m x
  set M := ∫ x, ‖g x‖
  have hball : IntegrableOn (fun u : E => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m)
      (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (α := (m : ℝ) - 2) (C := M ^ 2)
      (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; linarith) ?_ hmeas
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun u hu => ?_)
    have hu1 : ‖u‖ < 1 := by simpa using hu
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp only [norm_zero, ne_eq, hm0.ne', not_false_eq_true, zero_pow, div_zero]
      exact mul_nonneg (sq_nonneg _) (rpow_nonneg le_rfl _)
    have hr : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hg := norm_cliffordHat_le_integral_norm g u
    have hn := norm_sq_cliffordHat_expRpow_heavisidePos hm0 (β := α + 2 * l) (by linarith) hu0
    rw [norm_sq_cliffordHat_laguerreWaveletC hm l hα' hu0, ← hn]
    have hp : ‖u‖ ^ (2 * l) ≤ ‖u‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hu1.le (by omega)
    have hgM : ‖cliffordHat g u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hq : ‖u‖ ^ 2 / ‖u‖ ^ m = ‖u‖ ^ (-((m : ℝ) - 2)) := by
      rw [show -((m : ℝ) - 2) = (2 : ℕ) - (m : ℝ) by push_cast; ring, rpow_sub hr, rpow_natCast,
        rpow_natCast]
    calc ‖u‖ ^ (2 * l) * ‖cliffordHat g u‖ ^ 2 / ‖u‖ ^ m ≤ ‖u‖ ^ 2 * M ^ 2 / ‖u‖ ^ m := by
          gcongr
      _ = M ^ 2 * ‖u‖ ^ (-((m : ℝ) - 2)) := by rw [← hq]; ring
  have hout : IntegrableOn (fun u : E => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m)
      (ball 0 1)ᶜ := by
    refine hF2.integrableOn.mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun u hu => ?_)
    have hu1 : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hu1)
  simpa using hball.union hout

variable (m) in
/-- **The admissibility constant** `C_{l,m,α} = ∫ |𝓕ψ_{l,m,α}(u)|²/|u|ᵐ du` [BDeSS04, §5]. -/
def laguerreAdmissibility (l : ℕ) (α : ℝ) : ℝ :=
  ∫ u : E, ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m

/-- **The admissibility condition** [BDeSS04, §5, p. 12]:
`∫ 𝓕ψ(u) (𝓕ψ(u))‾ dV(u)/|u|ᵐ = C_{l,m,α}`, a real multiple of `1`, `m ≥ 2`, `α > −m`. -/
theorem integral_cliffordHat_laguerreWaveletC_mul_dagger (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (laguerreWaveletC m l α) u)
        (cliffordDagger m (cliffordHat (laguerreWaveletC m l α) u)) =
      (laguerreAdmissibility m l α : ℂ) • cliffordC m 1 := by
  simp_rw [cliffordHat_laguerreWaveletC_mul_dagger hm l hα, ← Complex.coe_smul, smul_smul]
  rw [integral_smul_const, laguerreAdmissibility, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  push_cast; ring

/-- Radial integrals: `∫_{ℝᵐ} h(|u|) dV(u) = A_{m−1} ∫₀^∞ ρ^{m−1} h(ρ) dρ`, no integrability needed. -/
theorem integral_norm_eq_sphereArea_mul (hm : 0 < m) (h : ℝ → ℝ) :
    ∫ u : E, h ‖u‖ = sphereArea m * ∫ ρ in Ioi (0 : ℝ), ρ ^ (m - 1) * h ρ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hS : (sphereMeasure m).real univ = m * volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, sphereMeasure_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]
  rw [integral_fun_norm_addHaar (μ := (volume : Measure E)) h, finrank_euclideanSpace_fin, sphereArea, hS,
    nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

variable (m) in
/-- The integrand `|u|^{2l+2−m}(1 + |u|²)^{−(2α+4l+m+2)/2} (P^μ_{α+2l+m/2}((1 + |u|²)^{−1/2}))² |u|^{−m}`
of the two integrals of [BDeSS04, §5, p. 13], `μ = 1 − m/2` and `μ = −m/2`, at `ρ = |u|`. -/
def laguerreFerrersIntegrand (l : ℕ) (α μ ρ : ℝ) : ℝ :=
  ρ ^ (2 * (l : ℝ) + 2 - m) / (1 + ρ ^ 2) ^ ((2 * α + 4 * l + m + 2) / 2) *
    ferrersP (α + 2 * l + m / 2) μ ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 / ρ ^ m

variable (m) in
/-- The radial integrand `ρ^{2l−m+1}(1 + ρ²)^{−(2α+4l+m+2)/2} (P^μ_{α+2l+m/2}((1 + ρ²)^{−1/2}))²`
[BDeSS04, §5, p. 13]. -/
def laguerreFerrersRadial (l : ℕ) (α μ ρ : ℝ) : ℝ :=
  ρ ^ (2 * (l : ℝ) - m + 1) / (1 + ρ ^ 2) ^ ((2 * α + 4 * l + m + 2) / 2) *
    ferrersP (α + 2 * l + m / 2) μ ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2

/-- `ρ^{m−1}` times the integrand on `ℝᵐ` is the radial integrand, `ρ > 0`. -/
theorem pow_mul_laguerreFerrersIntegrand (l : ℕ) (α μ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hm : 0 < m) :
    ρ ^ (m - 1) * laguerreFerrersIntegrand m l α μ ρ = laguerreFerrersRadial m l α μ ρ := by
  rw [laguerreFerrersIntegrand, laguerreFerrersRadial,
    show 2 * (l : ℝ) + 2 - m = (2 * (l : ℝ) - m + 1) + 1 by ring, rpow_add_one hρ.ne']
  have h1 : ρ ^ (m - 1) * ρ = ρ ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have h2 : ρ ^ m ≠ 0 := pow_ne_zero _ hρ.ne'
  rw [show ∀ a b c : ℝ, ρ ^ (m - 1) * (a * ρ / b * c / ρ ^ m) = a / b * c * (ρ ^ (m - 1) * ρ / ρ ^ m) from
    fun a b c => by ring, h1, div_self h2, mul_one]

/-- **The spherical reduction of the two integrals** [BDeSS04, §5, p. 13]:
`∫_{ℝᵐ} |u|^{2l+2−m}(1 + |u|²)^{−(2α+4l+m+2)/2} (P^μ(…))² dV(u)/|u|ᵐ
  = A_{m−1} ∫₀^∞ ρ^{2l−m+1}(1 + ρ²)^{−(2α+4l+m+2)/2} (P^μ(…))² dρ`. -/
theorem integral_laguerreFerrersIntegrand (hm : 0 < m) (l : ℕ) (α μ : ℝ) :
    ∫ u : E, laguerreFerrersIntegrand m l α μ ‖u‖ =
      sphereArea m * ∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial m l α μ ρ := by
  rw [integral_norm_eq_sphereArea_mul hm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => pow_mul_laguerreFerrersIntegrand l α μ hρ hm

/-- The radial integrand is continuous on `(0, ∞)`, `μ < 1`. -/
theorem continuousOn_laguerreFerrersRadial (l : ℕ) (α : ℝ) {μ : ℝ} (hμ : μ < 1) :
    ContinuousOn (laguerreFerrersRadial m l α μ) (Ioi 0) := by
  refine (((continuousOn_id.rpow_const fun ρ hρ => Or.inl (ne_of_gt hρ)).div ?_ ?_).mul
    ((continuousOn_ferrersP_one_add_sq _ hμ).pow 2))
  · exact ((continuous_const.add (continuous_pow 2)).rpow_const fun ρ =>
      Or.inl (ne_of_gt (show (0 : ℝ) < 1 + ρ ^ 2 by positivity))).continuousOn
  · intro ρ _; positivity

/-- The radial integrand is nonnegative on `(0, ∞)`. -/
theorem laguerreFerrersRadial_nonneg (l : ℕ) (α μ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ laguerreFerrersRadial m l α μ ρ := by
  rw [laguerreFerrersRadial]; positivity

/-- The pointwise identity: `|u|^{2l}(A² + B²)/|u|ᵐ` in the two Ferrers integrands. -/
theorem pow_mul_laguerreHat_sq_div (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (2 * l) * (laguerreHatScalar m (α + 2 * l) ρ ^ 2 + laguerreHatVector m (α + 2 * l) ρ ^ 2) / ρ ^ m =
      2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
        (π ^ m * laguerreFerrersIntegrand m l α (1 - m / 2) ρ +
          π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersIntegrand m l α (-(m / 2)) ρ) := by
  have h1p : 0 < 1 + ρ ^ 2 := by positivity
  rw [laguerreHatScalar_eq_ferrersP (by omega) l hα hρ, laguerreHatVector_eq_ferrersP l hα hρ,
    laguerreFerrersIntegrand, laguerreFerrersIntegrand]
  have F1 : ((2 : ℝ) ^ ((m : ℝ) / 2 - 1)) ^ 2 = 2 ^ (m - 2) := by
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num), ← rpow_natCast 2 (m - 2), Nat.cast_sub hm]
    congr 1; push_cast; ring
  have F2 : (π ^ ((m : ℝ) / 2)) ^ 2 = π ^ m := by
    rw [← rpow_natCast _ 2, ← rpow_mul pi_pos.le, ← rpow_natCast]
    congr 1; push_cast; ring
  have F3 : (ρ ^ (1 - (m : ℝ) / 2)) ^ 2 = ρ ^ (2 - (m : ℝ)) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hρ.le]
    congr 1; push_cast; ring
  have F4 : ((1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2)) ^ 2 =
      ((1 + ρ ^ 2) ^ ((2 * α + 4 * l + m + 2) / 2))⁻¹ := by
    rw [← rpow_natCast _ 2, ← rpow_mul h1p.le, ← rpow_neg h1p.le]
    congr 1; push_cast; ring
  have F5 : ρ ^ (2 * (l : ℝ) + 2 - m) = ρ ^ (2 * l) * ρ ^ (2 - (m : ℝ)) := by
    rw [show 2 * (l : ℝ) + 2 - m = ((2 * l : ℕ) : ℝ) + (2 - m) by push_cast; ring, rpow_add hρ, rpow_natCast]
  simp only [mul_pow, F1, F2, F3, F4, F5]
  ring

/-- `|𝓕ψ(u)|²/|u|ᵐ` in the two Ferrers integrands, `u ≠ 0`. -/
theorem norm_sq_cliffordHat_laguerreWaveletC_div_eq (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {u : E}
    (hu : u ≠ 0) :
    ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m =
      2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
        (π ^ m * laguerreFerrersIntegrand m l α (1 - m / 2) ‖u‖ +
          π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersIntegrand m l α (-(m / 2)) ‖u‖) := by
  rw [norm_sq_cliffordHat_laguerreWaveletC hm l hα hu, pow_mul_laguerreHat_sq_div hm l hα (norm_pos_iff.2 hu)]

/-- The radial weight of `C_{l,m,α}`: `ρ^{m−1}|𝓕ψ|²/ρᵐ` in the two radial integrands, `ρ > 0`. -/
theorem pow_mul_laguerreAdmissibility_integrand (hm : 2 ≤ m) (l : ℕ) (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (m - 1) • (2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
        (π ^ m * laguerreFerrersIntegrand m l α (1 - m / 2) ρ +
          π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersIntegrand m l α (-(m / 2)) ρ)) =
      2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
        (π ^ m * laguerreFerrersRadial m l α (1 - m / 2) ρ +
          π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersRadial m l α (-(m / 2)) ρ) := by
  rw [← pow_mul_laguerreFerrersIntegrand l α _ hρ (by omega), ← pow_mul_laguerreFerrersIntegrand l α _ hρ (by omega),
    smul_eq_mul]
  ring

/-- **The two radial integrals are finite** [BDeSS04, §5, p. 13]: for `m ≥ 2`, `l ≥ 1` and `α > −m/2`,
`∫₀^∞ ρ^{2l−m+1}(1 + ρ²)^{−(2α+4l+m+2)/2} (P^{1−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2}))² dρ < ∞` and the same
with `P^{−m/2}`.  (The paper's restrictions `α ≠ −2l − 2, −2l − 4, …` and `α ≠ −2l − 1, −2l − 3, …` are read
as sufficient conditions; `α > −m/2` excludes those values.) -/
theorem integrableOn_laguerreFerrersRadial (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    IntegrableOn (laguerreFerrersRadial m l α (1 - m / 2)) (Ioi 0) ∧
      IntegrableOn (laguerreFerrersRadial m l α (-(m / 2))) (Ioi 0) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα' : -(m : ℝ) < α := by linarith
  have hlR : (0 : ℝ) ≤ l := l.cast_nonneg
  set T : ℝ → ℝ := fun ρ => 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
    (π ^ m * laguerreFerrersIntegrand m l α (1 - m / 2) ρ +
      π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersIntegrand m l α (-(m / 2)) ρ) with hT
  have hTi : Integrable (fun u : E => T ‖u‖) := by
    refine (integrable_norm_sq_cliffordHat_laguerreWaveletC_div hm hl hα).congr ?_
    filter_upwards [CliffordAnalysis.ae_ne_zero hm0] with u hu
    exact norm_sq_cliffordHat_laguerreWaveletC_div_eq hm l hα' hu
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hTr := (integrable_fun_norm_addHaar (μ := (volume : Measure E)) (f := T)).1 hTi
  rw [finrank_euclideanSpace_fin] at hTr
  have hK : 0 < 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 * π ^ m := by
    have := Real.Gamma_pos_of_pos (show 0 < α + 2 * l + m by linarith)
    positivity
  have hbound : ∀ μ : ℝ, μ < 1 → ∀ c : ℝ,
      (∀ ρ, 0 < ρ → c * laguerreFerrersRadial m l α μ ρ ≤ ρ ^ (m - 1) • T ρ) →
      0 < c → IntegrableOn (laguerreFerrersRadial m l α μ) (Ioi 0) := by
    intro μ hμ c hc hc0
    refine (hTr.const_mul c⁻¹).mono' ((continuousOn_laguerreFerrersRadial l α hμ).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ρ hρ => ?_))
    rw [Real.norm_of_nonneg (laguerreFerrersRadial_nonneg l α μ hρ), le_inv_mul_iff₀ hc0]
    exact hc ρ hρ
  have hG : ∀ ρ, 0 < ρ → ρ ^ (m - 1) • T ρ = 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
      (π ^ m * laguerreFerrersRadial m l α (1 - m / 2) ρ +
        π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersRadial m l α (-(m / 2)) ρ) := fun ρ hρ =>
    pow_mul_laguerreAdmissibility_integrand hm l α hρ
  have hβ : 0 < (α + 2 * l + m) ^ 2 := by
    have : 0 < α + 2 * l + m := by linarith
    positivity
  refine ⟨hbound _ (by linarith) _ (fun ρ hρ => ?_) hK,
    hbound _ (by linarith) (2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 * π ^ m * (α + 2 * l + m) ^ 2)
      (fun ρ hρ => ?_) (by positivity)⟩
  · rw [hG ρ hρ]
    have := laguerreFerrersRadial_nonneg (m := m) l α (-(m / 2)) hρ
    have : 0 ≤ 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 * π ^ m * (α + 2 * l + m) ^ 2 *
      laguerreFerrersRadial m l α (-(m / 2)) ρ := by positivity
    nlinarith
  · rw [hG ρ hρ]
    have := laguerreFerrersRadial_nonneg (m := m) l α (1 - m / 2) hρ
    have : 0 ≤ 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 * π ^ m *
      laguerreFerrersRadial m l α (1 - m / 2) ρ := by positivity
    nlinarith

/-- **The admissibility constant in Ferrers form, radially** [BDeSS04, §5, p. 13]:
`C_{l,m,α} = 2^{m−2} Γ(α + 2l + m)² A_{m−1} {π^m ∫₀^∞ (…P^{1−m/2}…)² dρ + π^m (α + 2l + m)² ∫₀^∞ (…P^{−m/2}…)² dρ}`. -/
theorem laguerreAdmissibility_eq_radial (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    laguerreAdmissibility m l α = 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 * sphereArea m *
      (π ^ m * (∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial m l α (1 - m / 2) ρ) +
        π ^ m * (α + 2 * l + m) ^ 2 * ∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial m l α (-(m / 2)) ρ) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα' : -(m : ℝ) < α := by linarith
  obtain ⟨h1, h2⟩ := integrableOn_laguerreFerrersRadial hm hl hα
  set T : ℝ → ℝ := fun ρ => 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
    (π ^ m * laguerreFerrersIntegrand m l α (1 - m / 2) ρ +
      π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersIntegrand m l α (-(m / 2)) ρ) with hT
  have hC : laguerreAdmissibility m l α = ∫ u : E, T ‖u‖ := by
    refine integral_congr_ae ?_
    filter_upwards [CliffordAnalysis.ae_ne_zero hm0] with u hu
    exact norm_sq_cliffordHat_laguerreWaveletC_div_eq hm l hα' hu
  rw [hC, integral_norm_eq_sphereArea_mul hm0]
  have e : ∫ ρ in Ioi (0 : ℝ), ρ ^ (m - 1) * T ρ =
      ∫ ρ in Ioi (0 : ℝ), 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
        (π ^ m * laguerreFerrersRadial m l α (1 - m / 2) ρ +
          π ^ m * (α + 2 * l + m) ^ 2 * laguerreFerrersRadial m l α (-(m / 2)) ρ) :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => pow_mul_laguerreAdmissibility_integrand hm l α hρ
  rw [e, integral_const_mul, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

/-- **The admissibility constant in Ferrers form** [BDeSS04, §5, p. 13], corrected: for `m ≥ 2`, `l ≥ 1`,
`α > −m/2`,
`C_{l,m,α} = 2^{m−2} Γ(α + 2l + m)² {π^m ∫_{ℝᵐ} |u|^{2l+2−m}(1 + |u|²)^{−(2α+4l+m+2)/2}
  (P^{1−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2}))² dV(u)/|u|ᵐ + π^m (α + 2l + m)² ∫_{ℝᵐ} (… P^{−m/2} …)² dV(u)/|u|ᵐ}`. -/
theorem laguerreAdmissibility_eq_ferrersP (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    laguerreAdmissibility m l α = 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
      (π ^ m * (∫ u : E, laguerreFerrersIntegrand m l α (1 - m / 2) ‖u‖) +
        π ^ m * (α + 2 * l + m) ^ 2 * ∫ u : E, laguerreFerrersIntegrand m l α (-(m / 2)) ‖u‖) := by
  rw [laguerreAdmissibility_eq_radial hm hl hα, integral_laguerreFerrersIntegrand (m := m) (by omega),
    integral_laguerreFerrersIntegrand (m := m) (by omega)]
  ring

/-- The radial integrals are positive. -/
theorem integral_laguerreFerrersRadial_pos (l : ℕ) (α : ℝ) {μ : ℝ} (hμ : μ < 1)
    (hi : IntegrableOn (laguerreFerrersRadial m l α μ) (Ioi 0)) :
    0 < ∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial m l α μ ρ := by
  obtain ⟨ρ₀, hρ₀, hP⟩ := exists_ferrersP_ne_zero (α + 2 * l + m / 2) hμ
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun ρ hρ => laguerreFerrersRadial_nonneg l α μ hρ)) hi]
  have hU : IsOpen (Ioi (0 : ℝ) ∩ laguerreFerrersRadial m l α μ ⁻¹' {0}ᶜ) :=
    (continuousOn_laguerreFerrersRadial l α hμ).isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hne : (Ioi (0 : ℝ) ∩ laguerreFerrersRadial m l α μ ⁻¹' {0}ᶜ).Nonempty := by
    refine ⟨ρ₀, hρ₀, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, laguerreFerrersRadial]
    have : 0 < (1 + ρ₀ ^ 2) ^ ((2 * α + 4 * l + m + 2) / 2) := rpow_pos_of_pos (by positivity) _
    have : 0 < ρ₀ ^ (2 * (l : ℝ) - m + 1) := rpow_pos_of_pos hρ₀ _
    exact mul_ne_zero (div_ne_zero (by positivity) (by positivity)) (pow_ne_zero _ hP)
  exact lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono fun ρ hρ => ⟨hρ.2, hρ.1⟩)

/-- **The admissibility constant is positive**, `m ≥ 2`, `l ≥ 1`, `α > −m/2`. -/
theorem laguerreAdmissibility_pos (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    0 < laguerreAdmissibility m l α := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlR : (0 : ℝ) ≤ l := l.cast_nonneg
  obtain ⟨h1, h2⟩ := integrableOn_laguerreFerrersRadial hm hl hα
  have i1 := integral_laguerreFerrersRadial_pos l α (by linarith) h1
  have i2 := integral_laguerreFerrersRadial_pos l α (by linarith) h2
  have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 2 * l + m by linarith)
  have hA := sphereArea_pos (n := m) (by omega)
  rw [laguerreAdmissibility_eq_radial hm hl hα]
  have hβ : 0 < α + 2 * l + m := by linarith
  exact mul_pos (mul_pos (by positivity) hA)
    (add_pos (mul_pos (by positivity) i1) (mul_pos (by positivity) i2))

/-- **The printed admissibility constant fails** [BDeSS04, §5, p. 13]: with the second constant
`(π/4)(Γ((m − 1)/2)(α + 2l + m) A_{m−1})²` for `π^m (α + 2l + m)²`, the formula for `C_{l,m,α}` is false at
`m = 3` for every `l ≥ 1` and `α > −3/2`. -/
theorem laguerreAdmissibility_ne_printed {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(3 : ℝ) / 2 < α) :
    laguerreAdmissibility 3 l α ≠ 2 ^ (3 - 2) * Real.Gamma (α + 2 * l + 3) ^ 2 *
      (π ^ 3 * (∫ u : EuclideanSpace ℝ (Fin 3), laguerreFerrersIntegrand 3 l α (1 - 3 / 2) ‖u‖) +
        π / 4 * (Real.Gamma ((3 - 1) / 2) * (α + 2 * l + 3) * sphereArea 3) ^ 2 *
          ∫ u : EuclideanSpace ℝ (Fin 3), laguerreFerrersIntegrand 3 l α (-(3 / 2)) ‖u‖) := by
  intro h
  have hlR : (0 : ℝ) ≤ l := l.cast_nonneg
  have hc := laguerreAdmissibility_eq_ferrersP (m := 3) (by norm_num) hl (α := α) (by norm_num; linarith)
  have hi := (integrableOn_laguerreFerrersRadial (m := 3) (by norm_num) hl (α := α) (by norm_num; linarith)).2
  have hpos := integral_laguerreFerrersRadial_pos l α (by norm_num) hi
  simp only [Nat.cast_ofNat] at hc hpos
  rw [integral_laguerreFerrersIntegrand (m := 3) (by norm_num) l α (1 - 3 / 2),
    integral_laguerreFerrersIntegrand (m := 3) (by norm_num) l α (-(3 / 2))] at hc h
  rw [hc, sphereArea_three, show (3 - 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one] at h
  have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 2 * l + 3 by linarith)
  have hβ : 0 < α + 2 * l + 3 := by linarith
  have hz : 2 ^ (3 - 2) * Real.Gamma (α + 2 * l + 3) ^ 2 * (α + 2 * l + 3) ^ 2 * (4 * π) * π ^ 3 * 3 *
      (∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial 3 l α (-(3 / 2)) ρ) = 0 := by
    linear_combination -h
  have : 0 < 2 ^ (3 - 2) * Real.Gamma (α + 2 * l + 3) ^ 2 * (α + 2 * l + 3) ^ 2 * (4 * π) * π ^ 3 * 3 *
      (∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial 3 l α (-(3 / 2)) ρ) :=
    mul_pos (by positivity) hpos
  linarith

end CliffordAnalysis
