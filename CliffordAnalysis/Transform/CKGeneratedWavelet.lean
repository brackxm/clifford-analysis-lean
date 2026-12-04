/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CKGeneratedPolynomial

/-!
# The CWT of the generated wavelets: the general mother wavelet conditions

[BDeSS04c, §4.2]: the continuous wavelet transform of a candidate mother wavelet `ψ` (a generated function
`(−∂)ᵗ F` of `Transform/CKGeneratedPolynomial.lean`).

* `cliffordSpinWaveletBracket_eq_integral_inner` — **the general case**, the display of §4.2.1 for every constant
  `C`: under (i) `ψ̂ ψ̂‾` real valued and (ii) `|ψ̂|²/|u|ᵐ` integrable,
  `[F_ψ, G_ψ] = (C (2π)ᵐ)^{−1} ∫ F(f)‾(ξ) (∫ ψ̂(u) ψ̂‾(u) dV(u)/|u|ᵐ) F(g)(ξ) dV(ξ)`, so that the Parseval formula
  holds exactly for `C = C_ψ`;
* `cliffordWaveletAdmissible_of_radial` — **the `Spin(m)`-invariant case** of §4.2.2: (i) `ψ̂ ψ̂‾` real valued and
  radial and (ii) `C_ψ = A_m^{−1} ∫ ψ̂ ψ̂‾/|ξ|ᵐ dV(ξ) < ∞` make `ψ` admissible with constant `C_ψ`, so the transform
  without rotations is an isometry (`cliffordWaveletBracket_eq_of_radial`); for an invariant `ψ`,
  `s ψ(s̄xs) s̄ = ψ(x)`, the rotations drop out of the family (`cliffordSpinWaveletFamily_eq_of_invariant`);
* the specific families of §5 in the paper's constants: `A_{m−1} Γ((m − 1)/2) = 2π^{(m−1)/2}` for the area
  `A_{m−1}` of `S^{m−2}` (`sphereArea_sub_one_mul_gamma`), the Fourier transform of the generalized
  Clifford–Hermite wavelets and of the generalized Clifford–Gegenbauer wavelets with that constant,
  `ψ̂ ψ̂‾ = 2^{m−2} π [A_{m−1} Γ((m − 1)/2)]² e^{−|ξ|²} ξᵗ P_k(ξ) P̄_k(ξ) (−ξ)ᵗ` for the generalized Clifford–Hermite
  wavelets, real valued iff `P_k P̄_k` is (`cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz_iff`), the
  generalized Clifford–Hermite CWT with rotations (`cliffordSpinWaveletTransform_genCliffordHermiteWaveletSchwartz`),
  admissible (`cliffordSpinAdmissible_genCliffordHermiteWaveletSchwartz`); `ψ̂ ψ̂‾` of the radial
  Clifford–Gegenbauer wavelets depends on `|ξ|` only; the radial Clifford–Hermite polynomials are mutually
  orthogonal without conjugation; the classical Gegenbauer Rodrigues formula and norms in Gamma form.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis SchwartzMap
open scoped RealInnerProductSpace ENNReal FourierTransform

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The general case -/

/-- **The display of [BDeSS04c, §4.2.1]**, for every constant `C`: under (i) `ψ̂ ψ̂‾` real valued and (ii)
`∫ |ψ̂(u)|²/|u|ᵐ du < ∞`, `m ≥ 2`,
`[F_ψ, G_ψ] = (C (2π)ᵐ)^{−1} ∫ F(f)‾(ξ) (∫ ψ̂(u) ψ̂‾(u) dV(u)/|u|ᵐ) F(g)(ξ) dV(ξ)`. -/
theorem cliffordSpinWaveletBracket_eq_integral_inner (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (C : ℝ) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m C (cliffordSpinWaveletTransform ψ f) (cliffordSpinWaveletTransform ψ g) =
      ((C * (2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat f ξ) (cliffordCoordMul
        (∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)))
          (cliffordHat g ξ)) := by
  rw [cliffordSpinWaveletBracket, integral_integral_cliffordSpinWaveletTransform_pairing hm
    (cliffordSpinAdmissible_of_cliffordHat ψ hi hii) f g, integral_cliffordHat_mul_dagger_eq hi]
  have hP := integral_cliffordPairingC_cliffordHat f g
  simp only [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_one_left, map_smul, integral_smul]
  rw [← hP, cliffordSpinAdmissibility_eq_cliffordHat, ← cliffordHatAdmissibility, Complex.coe_smul, smul_smul,
    smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  ring

/-! ## The `Spin(m)`-invariant case -/

/-- For a `Spin(m)`-invariant mother wavelet, `s ψ(s̄ x s) s̄ = ψ(x)`, the family with rotations is the family
`ψ^{a,b}(x) = a^{−m/2} ψ((x − b)/a)` [BDeSS04c, §4.2.2]. -/
theorem cliffordSpinWaveletFamily_eq_of_invariant {ψ : E → V}
    (hψ : ∀ (s : Spin) x, cliffordSpinConj s (ψ ((spinSandwich s).symm x)) = ψ x) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletFamily ψ a b s = cliffordWaveletFamily ψ a b := by
  have h : cliffordSpinRotate s ψ = ψ := funext fun x => hψ s x
  funext x
  rw [cliffordSpinWaveletFamily, h]

/-- … and the transform with rotations is the transform `T_ψ f(a, b) = ⟨ψ^{a,b}, f⟩`. -/
theorem cliffordSpinWaveletTransform_eq_of_invariant {ψ : E → V}
    (hψ : ∀ (s : Spin) x, cliffordSpinConj s (ψ ((spinSandwich s).symm x)) = ψ x) (f : E → V) (a : ℝ) (b : E)
    (s : Spin) : cliffordSpinWaveletTransform ψ f a b s = cliffordWaveletTransform ψ f a b := by
  have h : cliffordSpinRotate s ψ = ψ := funext fun x => hψ s x
  rw [cliffordSpinWaveletTransform, h]

/-- **The mother wavelet conditions in the invariant case** [BDeSS04c, §4.2.2]: (i) `ψ̂ ψ̂‾` real valued and radial
(depending on `|ξ|` only) and (ii) `∫ |ψ̂(ξ)|²/|ξ|ᵐ dξ < ∞` make `ψ` admissible with the constant
`C_ψ = A_m^{−1} ∫ ψ̂(ξ) ψ̂‾(ξ)/|ξ|ᵐ dV(ξ)`, `A_m` the area of `S^{m−1}`, `m ≥ 1`. -/
theorem cliffordWaveletAdmissible_of_radial (hm : 0 < m) (ψ : 𝓢(E, V))
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hrad : ∀ u v : E, ‖u‖ = ‖v‖ → cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      cliffordCoordMul (cliffordHat ψ v) (cliffordDagger m (cliffordHat ψ v)))
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) :
    CliffordWaveletAdmissible ψ ((sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) := by
  -- the norms are radial
  have hn : ∀ u v : E, ‖u‖ = ‖v‖ → ‖cliffordHat ψ u‖ ^ 2 = ‖cliffordHat ψ v‖ ^ 2 := fun u v huv => by
    have h := congrArg (fun w : V => w ∅) (hrad u v huv)
    simp only [cliffordCoordMul_dagger_self_empty] at h
    exact_mod_cast h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  set g : ℝ → ℝ := fun r => ‖cliffordHat ψ (r • e)‖ ^ 2 with hg
  have hgr : ∀ (r : ℝ), 0 < r → ∀ v : E, ‖v‖ = 1 → ‖cliffordHat ψ (r • v)‖ ^ 2 = g r := fun r hr v hv =>
    hn _ _ (by rw [norm_smul, norm_smul, hv, he])
  have hc : Continuous (cliffordHat ψ) := by
    have : cliffordHat ψ = fun u => 𝓕 ψ ((2 * π)⁻¹ • u) := funext fun u => by
      rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
    rw [this]
    exact (𝓕 ψ).continuous.comp (continuous_const_smul _)
  set L : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * g r) with hL
  -- polar coordinates
  have hpolar : ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) = sphereMeasure m univ * L := by
    rw [lintegral_norm_sq_div_eq_sphere_Ioi hm hc]
    have hη : ∀ η : unitSphere m, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : E))‖ ^ 2) = L :=
      fun η => setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [hgr r hr η (mem_unitSphere_iff.1 η.2)]
    simp_rw [hη]
    rw [lintegral_const, mul_comm]
  set I : ℝ := ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m with hI
  have hIL : ENNReal.ofReal I = sphereMeasure m univ * L := by
    rw [hI, ofReal_integral_eq_lintegral_ofReal hii (Eventually.of_forall fun u => by positivity), hpolar]
  have hA : sphereMeasure m univ = ENNReal.ofReal (sphereArea m) := by
    rw [sphereArea, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hApos : 0 < sphereArea m := sphereArea_pos hm
  have hLval : L = ENNReal.ofReal ((sphereArea m)⁻¹ * I) := by
    have hI0 : 0 ≤ I := integral_nonneg fun u => by positivity
    rw [hA] at hIL
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hApos.le), hIL, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hApos.le),
      inv_mul_cancel₀ hApos.ne', ENNReal.ofReal_one, one_mul]
  -- the scale integral at `ξ ≠ 0`
  have hscale : ∀ ξ : E, ξ ≠ 0 → ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) = L := fun ξ hξ => by
    have hcξ : 0 < 2 * π * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
    have h1 : ∀ a ∈ Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) =
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal (g ((2 * π * ‖ξ‖) * a)) := fun a ha => by
      have ha0 : 0 < a := ha
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), fourier_eq_cliffordHat]
      congr 2
      refine hn _ _ ?_
      rw [norm_smul, norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos (by positivity :
          (0 : ℝ) < 2 * π * ‖ξ‖ * a)]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h1,
      lintegral_Ioi_ofReal_inv_mul_comp_mul (fun r => ENNReal.ofReal (g r)) hcξ, hL]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => (ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt hr))).symm
  have hmeas : ∀ ξ : E, AEStronglyMeasurable (fun a : ℝ => a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) (volume.restrict (Ioi 0)) :=
    fun ξ => (measurable_inv.mul (((𝓕 ψ).continuous.comp (continuous_id.smul continuous_const)).norm.pow 2
      |>.measurable)).aestronglyMeasurable
  have hint : ∀ ξ : E, ξ ≠ 0 → IntegrableOn (fun a : ℝ => a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) (Ioi 0) := fun ξ hξ => by
    refine ⟨hmeas ξ, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
      Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.2 (le_of_lt ha)) (by positivity)), hscale ξ hξ, hLval]
    exact ENNReal.ofReal_lt_top
  have hval : ∀ ξ : E, ξ ≠ 0 → ∫ a in Ioi (0 : ℝ), a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2 = (sphereArea m)⁻¹ * I := fun ξ hξ => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha =>
      mul_nonneg (inv_nonneg.2 (le_of_lt ha)) (by positivity)) (hmeas ξ), hscale ξ hξ, hLval,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hApos.le) (integral_nonneg fun u => by positivity))]
  refine ⟨fun ξ hξ => ?_, hint, ⟨(sphereArea m)⁻¹ * I, fun ξ hξ => (hval ξ hξ).le⟩⟩
  have hF : ∀ v : E, cliffordCoordMul (𝓕 ψ v) (cliffordDagger m (𝓕 ψ v)) = ((‖𝓕 ψ v‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 :=
    fun v => cliffordCoordMul_dagger_eq_norm_sq_smul (by rw [fourier_eq_cliffordHat]; exact hi _)
  simp_rw [hF, ← Complex.coe_smul, smul_smul]
  rw [integral_smul_const, ← hval ξ hξ, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  push_cast; ring

/-- **The Parseval formula in the invariant case** [BDeSS04c, §4.2.2]: under (i), (ii) of
`cliffordWaveletAdmissible_of_radial`, `[F_ψ, G_ψ] = ⟨f, g⟩` with
`[F, G] = C_ψ^{−1} ∫_{ℝᵐ} ∫₀^∞ F̄(a, b) G(a, b) da/a^{m+1} dV(b)` and `C_ψ = A_m^{−1} ∫ ψ̂ ψ̂‾/|ξ|ᵐ ≠ 0`. -/
theorem cliffordWaveletBracket_eq_of_radial (hm : 0 < m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hrad : ∀ u v : E, ‖u‖ = ‖v‖ → cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      cliffordCoordMul (cliffordHat ψ v) (cliffordDagger m (cliffordHat ψ v)))
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m)
    (hC : (sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m ≠ 0) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket ((sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m)
      (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_eq hm (cliffordWaveletAdmissible_of_radial hm ψ hi hrad hii) hC f g

/-! ## The constants of the paper -/

/-- `A_{m−1} Γ((m − 1)/2) = 2 π^{(m−1)/2}` for the area `A_{m−1}` of `S^{m−2}`, `m ≥ 2`. -/
theorem sphereArea_sub_one_mul_gamma (hm : 2 ≤ m) :
    sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2) = 2 * π ^ (((m : ℝ) - 1) / 2) := by
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hG : 0 < Real.Gamma (((m : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  rw [sphereArea, sphereMeasure_real_univ_eq_two_mul, hc, div_mul_cancel₀ _ hG.ne', Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le, hc]
  congr 2
  ring

/-- `2^{m/2−1} π^{1/2} A_{m−1} Γ((m − 1)/2) = (2π)^{m/2}`, `m ≥ 2`. -/
theorem two_rpow_mul_sqrt_pi_mul_sphereArea_sub_one (hm : 2 ≤ m) :
    2 ^ ((m : ℝ) / 2 - 1) * √π * sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2) = (2 * π) ^ ((m : ℝ) / 2) := by
  rw [mul_assoc, sphereArea_sub_one_mul_gamma hm, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) pi_pos.le,
    Real.rpow_sub (by norm_num), Real.rpow_one]
  have h : π ^ (((m : ℝ) - 1) / 2) = π ^ ((m : ℝ) / 2) / π ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub pi_pos]; congr 1; ring
  rw [h]
  have : 0 < π ^ (1 / 2 : ℝ) := by positivity
  field_simp

/-- `2^{m−2} π [A_{m−1} Γ((m − 1)/2)]² = (2π)ᵐ`, `m ≥ 2`. -/
theorem two_pow_mul_pi_mul_sphereArea_sub_one_sq (hm : 2 ≤ m) :
    2 ^ (m - 2) * π * (sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 = (2 * π) ^ m := by
  rw [sphereArea_sub_one_mul_gamma hm, mul_pow, ← Real.rpow_natCast (π ^ _), ← Real.rpow_mul pi_pos.le]
  have h1 : (((m : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
  rw [h1, Real.rpow_sub pi_pos, Real.rpow_one, Real.rpow_natCast, mul_pow]
  have h2 : (2 : ℝ) ^ m = 2 ^ (m - 2) * 2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [h2]
  field_simp

/-- `√π 2^{α+t+m/2} Γ((m − 1)/2) A_{m−1} = (2π)^{m/2} 2^{α+t+1}`, `m ≥ 2`. -/
theorem sqrt_pi_mul_two_rpow_mul_gamma_mul_sphereArea (hm : 2 ≤ m) (α : ℝ) (t : ℕ) :
    √π * 2 ^ (α + t + (m : ℝ) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) * sphereArea (m - 1) =
      (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) := by
  have h := two_rpow_mul_sqrt_pi_mul_sphereArea_sub_one hm
  have h2 : (2 : ℝ) ^ (α + t + (m : ℝ) / 2) = 2 ^ ((m : ℝ) / 2 - 1) * 2 ^ (α + t + 1) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [h2, ← h]
  ring

/-! ## The generalized Clifford–Hermite wavelets -/

section GenHermite

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **[BDeSS04c, §5.1.2]**: `F(ψ_{t,m,k})(ξ) = 2^{m/2−1} π^{1/2} (−i)^{t+k} A_{m−1} Γ((m − 1)/2) ξᵗ P_k(ξ) e^{−|ξ|²/2}`,
`A_{m−1}` the area of `S^{m−2}`, `m ≥ 2`. -/
theorem cliffordHat_genCliffordHermiteWaveletSchwartz_eq_sphereArea (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (n : ℕ) (u : E) :
    cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u =
      (((2 ^ ((m : ℝ) / 2 - 1) * √π * sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2) : ℝ) : ℂ) *
          (-Complex.I) ^ (n + k) * (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  rw [two_rpow_mul_sqrt_pi_mul_sphereArea_sub_one hm]
  exact cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm (by omega) n u

/-- `xⁿ (−x)ⁿ = |x|^{2n}`. -/
theorem ι_pow_mul_neg_ι_pow (x : EuclideanPoint m) (n : ℕ) :
    ιₘ x ^ n * (-ιₘ x) ^ n = (euclideanNormSq x ^ n) • (1 : EuclideanCliffordAlgebra m) := by
  rw [((Commute.refl (ιₘ x)).neg_right.pow_pow n n).eq, ← cliffordConj_ι_pow_eq_neg_pow, cliffordConj_ι_pow_mul_ι_pow]

/-- **[BDeSS04c, §5.1.2]**: `F(ψ_{t,m,k})(ξ) F(ψ_{t,m,k})‾(ξ)
= 2^{m−2} π [A_{m−1} Γ((m − 1)/2)]² e^{−|ξ|²} ξᵗ P_k(ξ) P̄_k(ξ) (−ξ)ᵗ`, `m ≥ 2`. -/
theorem cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (n : ℕ) (u : E) :
    cliffordCoordMul (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u)
        (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u)) =
      ((2 ^ (m - 2) * π * (sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 *
          Real.exp (-euclideanNormSq (WithLp.ofLp u)) : ℝ) : ℂ) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n * (cliffordPolynomialRealize m P (WithLp.ofLp u) *
          cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u))) * (-ιₘ (WithLp.ofLp u)) ^ n) := by
  rw [two_pow_mul_pi_mul_sphereArea_sub_one_sq hm, cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm (by omega),
    cliffordDagger_smul_cliffordC, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC,
    smul_smul, Complex.mul_conj', cliffordConj_mul, cliffordConj_ι_pow_eq_neg_pow]
  have hz : ‖((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
      (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)‖ ^ 2 =
      (2 * π) ^ m * Real.exp (-euclideanNormSq (WithLp.ofLp u)) := by
    have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have he : Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) ^ 2 = Real.exp (-euclideanNormSq (WithLp.ofLp u)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow, h2, he]
  rw [← Complex.ofReal_pow, hz]
  simp only [mul_assoc]

/-- **[BDeSS04c, §5.1.2]**: `F(ψ_{t,m,k}) F(ψ_{t,m,k})‾` is real valued iff `P_k P̄_k` is, `m ≥ 2`. -/
theorem cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz_iff (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (n : ℕ) :
    (∀ u : E, ∃ r : ℝ, cliffordCoordMul (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u)
        (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u)) = (r : ℂ) • cliffordC m 1) ↔
      ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1 := by
  set c : ℝ → ℝ := fun q => 2 ^ (m - 2) * π * (sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 * Real.exp (-q)
  have hc : ∀ q, 0 < c q := fun q => by
    simp only [c]; rw [two_pow_mul_pi_mul_sphereArea_sub_one_sq hm]; positivity
  have hprod := fun u => cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz hP hPm hm n u
  constructor
  · intro h
    -- the case `x ≠ 0`
    have hne : ∀ x : EuclideanPoint m, x ≠ 0 → ∃ r : ℝ,
        cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1 := fun x hx => by
      obtain ⟨r, hr⟩ := h (WithLp.toLp 2 x)
      rw [hprod] at hr
      refine (exists_ι_pow_mul_mul_neg_pow_iff hx n _).1 ⟨r / c (euclideanNormSq x), cliffordC_injective ?_⟩
      have := congrArg (fun z => (((c (euclideanNormSq x))⁻¹ : ℝ) : ℂ) • z) hr
      simp only [smul_smul] at this
      rw [show (((c (euclideanNormSq x))⁻¹ : ℝ) : ℂ) * ((c (euclideanNormSq x) : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hc _).ne', Complex.ofReal_one], one_smul] at this
      rw [this, map_smul, ← Complex.coe_smul]
      congr 1; push_cast; field_simp
    intro x
    by_cases hx : x = 0
    · have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      obtain ⟨y, hy⟩ := exists_ne (0 : EuclideanPoint m)
      obtain ⟨r, hr⟩ := hne y hy
      have h0 := cliffordPolynomialRealize_smul_of_mem_homogeneous hP (0 : ℝ) y
      rw [zero_smul] at h0
      refine ⟨(0 : ℝ) ^ k * (0 : ℝ) ^ k * r, ?_⟩
      rw [hx, h0, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hr, smul_smul]
    · exact hne x hx
  · intro h u
    obtain ⟨r, hr⟩ := h (WithLp.ofLp u)
    refine ⟨c (euclideanNormSq (WithLp.ofLp u)) * (r * euclideanNormSq (WithLp.ofLp u) ^ n), ?_⟩
    rw [hprod, hr, mul_smul_comm, mul_one, smul_mul_assoc, ι_pow_mul_neg_ι_pow, smul_smul, map_smul,
      ← Complex.coe_smul, smul_smul]
    simp only [c]
    push_cast; ring_nf

/-- **[BDeSS04c, §5.1.2]**: if `P_k P̄_k` is real valued and `(t, k) ≠ (0, 0)`, the generalized Clifford–Hermite
wavelets satisfy the admissibility conditions of the CWT with rotations, `m ≥ 2`. -/
theorem cliffordSpinAdmissible_genCliffordHermiteWaveletSchwartz (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m)
    (hreal : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) : CliffordSpinAdmissible (genCliffordHermiteWaveletSchwartz m P k n) :=
  cliffordSpinAdmissible_of_cliffordHat _ ((cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz_iff hP hPm hm n).2
    hreal) (integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div (by omega) hP hPm h)

/-- **The GCHCWT** [BDeSS04c, §5.1.2]: `T_{t,m,k} f(a, b, s) =
a^{−m/2} ∫ s e^{−|x−b|²/(2a²)} P̄_k(y) H̄_{t,m,k}(y) s̄ f(x) dV(x)`, `y = s̄ (x − b) s/a`. -/
theorem cliffordSpinWaveletTransform_genCliffordHermiteWaveletSchwartz (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (f : E → V) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s = (a ^ (-(m : ℝ) / 2)) •
      ∫ x, cliffordCoordMul (cliffordSpinConj s (cliffordC m (Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))) *
          cliffordConj (cliffordHermiteRadial m k n (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))))))) (f x) := by
  rw [cliffordSpinWaveletTransform_eq, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordSpinWaveletFamily_apply, cliffordPairingC_apply, ← Complex.coe_smul, cliffordDagger_smul,
    Complex.conj_ofReal, cliffordDagger_cliffordSpinConj, genCliffordHermiteWaveletSchwartz_apply hP hPm,
    cliffordDagger_cliffordC, genCliffordHermiteWavelet, map_smul, cliffordConj_mul, cliffordCoordMul_smul_left,
    Complex.coe_smul, ← norm_sq_eq_euclideanNormSq_ofLp, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow]
  congr 5
  field_simp

end GenHermite

/-! ## The Clifford–Gegenbauer wavelets -/

/-- **[BDeSS04c, §5.2.2]**: `F(ψ_{t,m,k,α})(ξ) = (−i)^{t+k} √π 2^{α+t+m/2} Γ((m − 1)/2) A_{m−1}/Γ(−α − t)
ξᵗ P_k(ξ) |ξ|^{−m/2−α−t−k} K_{m/2+α+t+k}(|ξ|)`, `A_{m−1}` the area of `S^{m−2}`, for `0 < t < (−2α − m + 1 − k)/2`,
`m ≥ 2`, `ξ ≠ 0`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_eq_sphereArea (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u =
      ((-Complex.I) ^ (t + k) * ((√π * 2 ^ (α + t + (m : ℝ) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) * sphereArea (m - 1) /
        Real.Gamma (-α - t) * ‖u‖ ^ (-(m : ℝ) / 2 - α - t - k) * macdonaldK (m / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ t * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  rw [sqrt_pi_mul_two_rpow_mul_gamma_mul_sphereArea hm]
  exact cliffordHat_cliffordGegenbauerWavelet_eq hm hP hPm ht htα hu

/-- **[BDeSS04c, §5.2.1]**: `F(ψ_{t,m,α}) F(ψ_{t,m,α})‾` is radial symmetric, `0 < t < (−2α − m + 1)/2`, `m ≥ 2`. -/
theorem cliffordHat_mul_dagger_cliffordGegenbauerWavelet_radial (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) {u v : E} (huv : ‖u‖ = ‖v‖) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun
          (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)) =
      cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) v)
        (cliffordDagger m (cliffordHat (cliffordCFun
          (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) v)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, eq_comm, norm_eq_zero] at huv
    rw [huv]
  have hv : v ≠ 0 := by rw [← norm_ne_zero_iff, ← huv, norm_ne_zero_iff]; exact hu
  have htα' : (t : ℝ) < (-2 * α - m + 1 - ((0 : ℕ) : ℝ)) / 2 := by simpa using htα
  have key : ∀ w : E, w ≠ 0 →
      cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) w)
        (cliffordDagger m (cliffordHat (cliffordCFun
          (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) w)) =
      ((gegenbauerHatCoeff m 0 t α ‖w‖ ^ 2 * ‖w‖ ^ (2 * t) : ℝ) : ℂ) • cliffordC m 1 := fun w hw => by
    rw [cliffordHat_mul_dagger_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
      polynomialMonogenic_ofClifford_one ht htα' hw, cliffordPolynomialRealize_ofClifford_one, cliffordConj_one,
      mul_one, mul_one, ι_pow_mul_neg_ι_pow, map_smul, ← Complex.coe_smul, smul_smul, ← norm_sq_eq_euclideanNormSq_ofLp,
      ← pow_mul]
    push_cast; ring_nf
  rw [key u hu, key v hv, huv]

/-- **[BDeSS04c, §5.2.2]**: the GCGCWT, `T_{t,m,k,α} f(a, b, s) = a^{−m/2} ∫ s P̄_k(y) Ḡ_{t,m,k,α+t}(y)
(1 + |x − b|²/a²)^α s̄ f(x) dV(x)`, `y = s̄ (x − b) s/a`. -/
theorem gegenbauerCWT_eq_explicit (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E)
    (s : Spin) :
    gegenbauerCWT m P k t α f a b s = (a ^ (-(m : ℝ) / 2)) • ∫ x, cliffordCoordMul (cliffordSpinConj s (cliffordC m
      ((1 + ‖x - b‖ ^ 2 / a ^ 2) ^ α •
        (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))) *
          cliffordConj (cliffordGegenbauerVec m k (α + t) t (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))))))) (f x) := by
  rw [gegenbauerCWT_eq, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gegenbauerWaveletFamily_apply, cliffordPairingC_apply, ← Complex.coe_smul, cliffordDagger_smul,
    Complex.conj_ofReal, cliffordDagger_cliffordSpinConj, cliffordDagger_cliffordGegenbauerWavelet,
    cliffordCoordMul_smul_left, Complex.coe_smul, gegenbauerWeight, ← norm_sq_eq_euclideanNormSq_ofLp, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, inv_mul_eq_div]

/-- **[BDeSS04c, §5.1.1]**: `C_{t,m} = A_m^{−1} ∫ |F(ψ_{t,m})(ξ)|²/|ξ|ᵐ dV(ξ) = (2π)ᵐ (t − 1)!/2`, `t ≥ 1`. -/
theorem inv_sphereArea_mul_integral_cliffordHat_cliffordHermiteWaveletC (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    (sphereArea m)⁻¹ * ∫ ξ : E, ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m =
      (2 * π) ^ m * (n - 1).factorial / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  rw [(cliffordHermiteWaveletC_admissibility_chain hm hn hu).2.2, cliffordHermiteAdmissibility_eq hm hn]

/-! ## The radial Clifford–Hermite polynomials -/

/-- **[BDeSS04c, §5.1.1]**: the radial Clifford–Hermite polynomials are mutually orthogonal,
`∫ e^{−|x|²/2} H_{ℓ,m}(x) H_{t,m}(x) dV(x) = 0` for `ℓ ≠ t`, `m ≥ 1`. -/
theorem cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul_of_ne (hm : 0 < m) {ℓ t : ℕ} (h : ℓ ≠ t) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m 0 ℓ x * cliffordHermiteRadial m 0 t x)) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul hm h
  · have hc : ∀ x : EuclideanPoint m, cliffordHermiteRadial m 0 ℓ x * cliffordHermiteRadial m 0 t x =
        cliffordHermiteRadial m 0 t x * cliffordHermiteRadial m 0 ℓ x := fun x => by
      simp only [cliffordHermiteRadial, ← map_mul, mul_comm]
    simp_rw [hc]
    exact cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul hm h

/-! ## The classical Gegenbauer polynomials -/

/-- **[BDeSS04c, §5.2]**: the Rodrigues formula of the Gegenbauer polynomials in Gamma form, on `(−1, 1)`,
`C_n^λ(x) = (−1)ⁿ Γ(λ + 1/2) Γ(n + 2λ)/(2ⁿ n! Γ(2λ) Γ(n + λ + 1/2)) (1 − x²)^{1/2−λ} dⁿ/dxⁿ (1 − x²)^{n+λ−1/2}`,
`λ > −1/2`, `λ ≠ 0`. -/
theorem gegenbauerPolynomial_eq_rodrigues_gamma {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    (gegenbauerPolynomial μ n).eval t =
      (-1) ^ n * Real.Gamma (μ + 1 / 2) * Real.Gamma (n + 2 * μ) /
          (2 ^ n * n.factorial * Real.Gamma (2 * μ) * Real.Gamma (n + μ + 1 / 2)) *
        (1 - t ^ 2) ^ (1 / 2 - μ) * iteratedDeriv n (fun s : ℝ => (1 - s ^ 2) ^ ((n : ℝ) + μ - 1 / 2)) t := by
  have h1 : Real.Gamma (μ + 1 / 2 + n) = (ascPochhammer ℝ n).eval (μ + 1 / 2) * Real.Gamma (μ + 1 / 2) :=
    Gamma_add_nat_eq_ascPochhammer_mul (by linarith) n
  have h2 : Real.Gamma (2 * μ + n) = (ascPochhammer ℝ n).eval (2 * μ) * Real.Gamma (2 * μ) :=
    Gamma_add_nat_eq_mul_ascPochhammer fun i _ => by
      rcases i with _ | i
      · simpa using hμ0
      · have : (0 : ℝ) ≤ i := i.cast_nonneg
        push_cast; intro h; linarith
  have hG1 : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * μ) ≠ 0 := Real.Gamma_ne_zero fun k hk => by
    rcases k with _ | k
    · exact hμ0 (by simpa using hk)
    · have : (0 : ℝ) ≤ k := k.cast_nonneg
      push_cast at hk; linarith
  rw [gegenbauerPolynomial_eq_rodrigues_of_lt hμ n ht, show (n : ℝ) + 2 * μ = 2 * μ + n by ring,
    show (n : ℝ) + μ + 1 / 2 = μ + 1 / 2 + n by ring, h1, h2]
  have hP : (ascPochhammer ℝ n).eval (μ + 1 / 2) ≠ 0 := (ascPochhammer_pos n _ (by linarith)).ne'
  generalize Real.Gamma (μ + 1 / 2) = G1 at hG1 ⊢
  generalize Real.Gamma (2 * μ) = G2 at hG2 ⊢
  generalize (ascPochhammer ℝ n).eval (μ + 1 / 2) = B at hP ⊢
  field_simp

/-- **[BDeSS04c, §5.2]**: the orthogonality relation of the Gegenbauer polynomials,
`∫_{−1}^1 C_n^λ C_k^λ (1 − x²)^{λ−1/2} dx = π 2^{1−2λ} Γ(n + 2λ)/(n! (λ + n) Γ(λ)²) δ_{n,k}`, `λ > −1/2`, `λ ≠ 0`. -/
theorem integral_gegenbauerPolynomial_mul_eq_ite {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (n k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (gegenbauerPolynomial μ n).eval t * (gegenbauerPolynomial μ k).eval t * (1 - t ^ 2) ^ (μ - 1 / 2) =
      if n = k then π * 2 ^ (1 - 2 * μ) * Real.Gamma (n + 2 * μ) / (n.factorial * (μ + n) * Real.Gamma μ ^ 2) else 0 := by
  split_ifs with h
  · subst h
    have h2 := integral_gegenbauerPolynomial_sq hμ hμ0 n
    calc _ = ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ n).eval t ^ 2 :=
          intervalIntegral.integral_congr fun t _ => by ring
      _ = _ := by rw [h2]; ring
  · calc _ = ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) *
          ((gegenbauerPolynomial μ n).eval t * (gegenbauerPolynomial μ k).eval t) :=
          intervalIntegral.integral_congr fun t _ => by ring
      _ = 0 := integral_gegenbauerPolynomial_mul_gegenbauerPolynomial hμ h

end CliffordAnalysis
