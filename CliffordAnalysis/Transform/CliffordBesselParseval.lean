/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselCWT
public import ClassicalAnalysis.LieBall.Basic

/-!
# The complete Clifford–Bessel transforms and the Parseval formula of the twin transforms

[BS02, §§6–7, pp. 11–13]: the twin transforms
`F^±(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} (P^±f)^(y) dy`
(`besselTwinTransform` of `Transform/CliffordBesselCWT.lean`) and the wavelets `Ψ_α`, `Ψ̃_α` of
`Transform/CliffordBesselWavelet.lean`.

* **The complete transform** (§7, pp. 12–13): `Ψ_α` and `Ψ̃_α` in `ℂ_m` (`besselWaveletScalarC`,
  `besselWaveletVectorC`) are the inverse Fourier transforms of `Ψ̂_α = (2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m}`
  and `Ψ̃̂_α = (2π)^{m/2} χ_{1≤ρ≤α} iξ/ρ^{m−1}` (`besselWaveletScalarC_eq_integral`,
  `besselWaveletVectorC_eq_integral`, from `Ψ_α = ½(ψ̄_α + ψ_α)`, `Ψ̃_α = ½(ψ̄_α − ψ_α)` and
  `ψ̄_α(x) = ψ_α(−x)`); both are `Spin(m)`-invariant, and their transforms are
  `F⁺ + F⁻ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} f̂(y) dy` and
  `F⁺ − F⁻ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} iξ f̂(y) dy`
  (`cliffordSpinWaveletTransform_besselWaveletScalarC_eq_add`,
  `cliffordSpinWaveletTransform_besselWaveletVectorC_eq_sub`), through the general
  `cliffordSpinWaveletTransform_of_besselHatGen` for the shell symbols `besselHatGen`.
* **Plancherel in the paper's normalization**: for `u, v ∈ L¹ ∩ L²`,
  `∫ |∫ e^{i⟨b, y⟩} u(y) dy|² db = (2π)ᵐ ∫ |u|²` and the `ℂ_m`-valued
  `∫ (∫ e^{i⟨b, ·⟩} u)† (∫ e^{i⟨b, ·⟩} v) db = (2π)ᵐ ∫ u† v`
  (`memLp_integral_cexp_smul`, `integral_cliffordPairingC_integral_cexp_smul`), from mathlib's `L²`
  Fourier transform and the right multiplications by the basis units.
* **The Parseval formula** (§6, p. 12): with
  `C = (2π)ᵐ vol(Spin(m)) (1 − α^{2−2m})/(2m − 2)` (`besselAdmissibility`, the paper's integral form
  `besselAdmissibility_eq`), `m ≥ 2`, `α > 1`,
  `[F^σ, G^σ] = (2π)^{−m} ∫ (P^σ f)^† (P^σ g)^` (`cliffordSpinWaveletBracket_besselTwinTransform`), so
  `[F^σ, G^σ] = ⟨f, g⟩` on `P^σ L²` (`cliffordSpinWaveletBracket_besselTwinTransform_of_proj`); the
  route is Fubini over `ℝᵐ × (0, ∞)` (`integral_integral_besselShellTransform_pairing`), the scale
  integral `∫₀^∞ a^{1−2m} χ_{1/ρ≤a≤α/ρ} ρ^{2−2m} da = (1 − α^{2−2m})/(2m − 2)`
  (`integral_Ioi_rpow_mul_indicator_sq`), and Fubini over `(0, ∞) × ℝᵐ`.
* **The admissibility remark** (§6, p. 12): `Ψ̂_α Ψ̂_α†` is real
  (`besselWaveletScalarHat_mul_dagger`) and `C = ∫ |Ψ̂_α(u)|²/|u|ᵐ du`
  (`integral_norm_sq_besselWaveletScalarHat_div`, `besselAdmissibility_eq_integral_norm_sq`).
* **Two printed forms refuted** (§7, pp. 12–13): `F⁺ ± F⁻ = (2π)^{−m} a^{1−m/2} ∫ e^{i⟨b, y⟩}
  χ_{1/a≤ρ≤α/a} (1 or iξ) f̂(y) dy`, which miss `ρ^{1−m}` and print `(2π)^{−m}` for `(2π)^{−m/2}`
  (`not_forall_besselTwinTransform_add_printed`, `not_forall_besselTwinTransform_sub_printed`), by the
  Clifford–Hermite wavelets `ψ₀`, `ψ₁` at `a = α`, `b = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Shell symbols -/

variable (m) in
/-- The symbols `(2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m} e(ξ)`, `y = ρξ`, of the Clifford–Bessel wavelets. -/
def besselHatGen (α : ℝ) (e : E → V) (y : E) : V :=
  indicator {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α} (fun y => ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ))) • e (‖y‖⁻¹ • y)) y

theorem besselWaveletScalarHat_eq_gen (α : ℝ) :
    besselWaveletScalarHat m α = besselHatGen m α (fun _ => cliffordC m 1) := rfl

theorem besselWaveletVectorHat_eq_gen (α : ℝ) :
    besselWaveletVectorHat m α = besselHatGen m α (fun u => Complex.I • cliffordC m (euclideanVec u)) := rfl

theorem continuous_euclideanVecC : Continuous fun u : E => cliffordC m (euclideanVec u) :=
  (LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))).continuous

theorem continuous_oneAddIVecE : Continuous fun u : E => oneAddIVec u :=
  continuous_const.add (continuous_euclideanVecC.const_smul Complex.I)

theorem measurable_besselHatGen (α : ℝ) {e : E → V} (he : Continuous e) : Measurable (besselHatGen m α e) := by
  refine Measurable.indicator ?_ (measurableSet_besselShell 1 α)
  exact (measurable_const.mul (measurable_norm.pow_const _)).smul
    (he.measurable.comp (measurable_norm.inv.smul measurable_id))

theorem exists_norm_le_of_continuous {e : E → V} (he : Continuous e) : ∃ K : ℝ, ∀ u : E, ‖u‖ ≤ 1 → ‖e u‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn he.continuousOn
  exact ⟨K, fun u hu => hK u (by simpa using hu)⟩

theorem exists_norm_besselHatGen_le (hm : 1 ≤ m) (α : ℝ) {e : E → V} (he : Continuous e) :
    ∃ K : ℝ, ∀ y : E, ‖besselHatGen m α e y‖ ≤ indicator (Metric.closedBall (0 : E) α) (fun _ => K) y := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_continuous he
  refine ⟨(2 * π) ^ ((m : ℝ) / 2) * K, fun y => ?_⟩
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 (by simp))
  by_cases hy : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · have hyb : y ∈ Metric.closedBall (0 : E) α := by simpa using hy.2
    rw [besselHatGen, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) hy, indicator_of_mem hyb,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖y‖ ^ (1 - (m : ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hy.1 (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
    have h2 : ‖e (‖y‖⁻¹ • y)‖ ≤ K := hK _ (norm_inv_norm_smul_le y)
    calc (2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ)) * ‖e (‖y‖⁻¹ • y)‖
        ≤ (2 * π) ^ ((m : ℝ) / 2) * 1 * K := by gcongr
      _ = _ := by ring
  · rw [besselHatGen, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) hy, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) y

theorem integrable_besselHatGen (hm : 1 ≤ m) (α : ℝ) {e : E → V} (he : Continuous e) :
    Integrable (besselHatGen m α e) := by
  obtain ⟨K, hK⟩ := exists_norm_besselHatGen_le hm α he
  refine Integrable.mono' ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const measure_closedBall_lt_top.ne)) (measurable_besselHatGen α he).aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

theorem integrable_cexp_smul_besselHatGen (hm : 1 ≤ m) (α : ℝ) {e : E → V} (he : Continuous e) (x : E) :
    Integrable fun y : E => Complex.exp (Complex.I * ⟪x, y⟫) • besselHatGen m α e y :=
  Integrable.mono' (integrable_besselHatGen hm α he).norm
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul
      (measurable_besselHatGen α he).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul])

/-- `k(ay) = (2π)^{m/2} a^{1−m} χ_{1/a≤ρ≤α/a} ρ^{1−m} e(ξ)`. -/
theorem besselHatGen_smul_eq {α a : ℝ} (ha : 0 < a) (e : E → V) (y : E) :
    besselHatGen m α e (a • y) =
      ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) * besselShell m α a y) • e (‖y‖⁻¹ • y) := by
  have hn : ‖a • y‖ = a * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  by_cases h : a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a
  · have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (inv_pos.2 ha) h.1
    have h' : 1 ≤ ‖a • y‖ ∧ ‖a • y‖ ≤ α := by
      rw [hn]; constructor
      · rw [← inv_mul_le_iff₀ ha, mul_one]; exact h.1
      · rw [← le_div_iff₀' ha]; exact h.2
    rw [besselHatGen, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h', besselShell,
      indicator_of_mem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h, hn, mul_rpow ha.le hy0.le, smul_smul,
      show (a * ‖y‖)⁻¹ * a = ‖y‖⁻¹ by field_simp]
    congr 1
    ring
  · have h' : ¬(1 ≤ ‖a • y‖ ∧ ‖a • y‖ ≤ α) := by
      rw [hn]; intro h''; apply h; constructor
      · rw [← inv_mul_le_iff₀ ha, mul_one] at h''; exact h''.1
      · rw [← le_div_iff₀' ha] at h''; exact h''.2
    rw [besselHatGen, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h', besselShell,
      indicator_of_notMem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h, mul_zero, zero_smul]

/-- **The transform of a spin-invariant wavelet with a shell symbol** [BS02, §§6–7]: for
`w = (2π)^{−m} ∫ e^{i⟨·, y⟩} k(y) dy`, `k(y) = (2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m} e(ξ)` with `e(ξ)† = e(ξ)`,
`T_w f(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} e(ξ) f̂(y) dy`. -/
theorem cliffordSpinWaveletTransform_of_besselHatGen (hm : 1 ≤ m) {α : ℝ} {e : E → V} (he : Continuous e)
    (hed : ∀ u, cliffordDagger m (e u) = e u) {w : E → V}
    (hw : ∀ x, w x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • besselHatGen m α e y)
    (hrot : ∀ s, cliffordSpinRotate s w = w) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform w f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y)) := by
  have hpt : ∀ y : E, cliffordPairingC m (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) •
      besselHatGen m α e (a • y)) (cliffordHat f y) =
      (a ^ ((m : ℝ) / 2) * ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)))) • (Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y))) := by
    intro y
    have hc : (starRingEnd ℂ) (-(Complex.I * ⟪b, y⟫)) = Complex.I * ⟪b, y⟫ := by simp [Complex.conj_ofReal]
    rw [besselHatGen_smul_eq ha, cliffordPairingC_apply, cliffordDagger_smul, map_smul, map_smul,
      hed, ← Complex.exp_conj, hc,
      ← Complex.coe_smul (a ^ ((m : ℝ) / 2)),
      ← Complex.coe_smul ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) * besselShell m α a y), smul_smul, smul_smul,
      ← Complex.coe_smul (besselShell m α a y),
      ← Complex.coe_smul (a ^ ((m : ℝ) / 2) * ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ))))]
    change cliffordCoordMulL m _ _ = _ • _ • _ • cliffordCoordMulL m _ _
    rw [map_smul, smul_apply, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  rw [cliffordSpinWaveletTransform, hrot,
    cliffordWaveletTransform_of_fourierInv (integrable_besselHatGen hm α he) (measurable_besselHatGen α he)
      hw f ha b]
  simp_rw [hpt]
  rw [integral_smul, smul_smul, ← two_pi_rpow_identity ha]
  congr 1
  ring

/-! ## The complete transform -/

variable (m) in
/-- **The real-valued wavelet** `Ψ_α` [BS02, §7] as a `ℂ_m`-valued function on `ℝᵐ`. -/
def besselWaveletScalarC (α : ℝ) (x : E) : V := cliffordC m (besselWaveletScalar m α (WithLp.ofLp x))

variable (m) in
/-- **The vector-valued wavelet** `Ψ̃_α` [BS02, §7] as a `ℂ_m`-valued function on `ℝᵐ`. -/
def besselWaveletVectorC (α : ℝ) (x : E) : V := cliffordC m (besselWaveletVector m α (WithLp.ofLp x))

theorem besselWaveletC_neg_eq_integral (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletC m α (-x) = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
      besselHatGen m α oneAddIVec y := by
  rw [besselWaveletC_eq_integral hm hα, ← integral_neg_eq_self]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [inner_neg_neg]
  rw [besselWaveletHat_neg]
  rfl

theorem besselWaveletC_eq_integral_gen (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletC m α x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
      besselHatGen m α oneSubIVec y :=
  besselWaveletC_eq_integral hm hα x

theorem besselHatGen_add (α : ℝ) (e e' : E → V) (y : E) :
    besselHatGen m α e y + besselHatGen m α e' y = besselHatGen m α (fun u => e u + e' u) y := by
  by_cases h : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · simp only [besselHatGen, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, smul_add]
  · simp only [besselHatGen, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, add_zero]

theorem besselHatGen_sub (α : ℝ) (e e' : E → V) (y : E) :
    besselHatGen m α e y - besselHatGen m α e' y = besselHatGen m α (fun u => e u - e' u) y := by
  by_cases h : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · simp only [besselHatGen, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, smul_sub]
  · simp only [besselHatGen, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, sub_zero]

theorem besselHatGen_smul (α : ℝ) (c : ℝ) (e : E → V) (y : E) :
    c • besselHatGen m α e y = besselHatGen m α (fun u => c • e u) y := by
  by_cases h : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · simp only [besselHatGen, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, smul_comm c]
  · simp only [besselHatGen, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, smul_zero]

theorem besselHatGen_congr (α : ℝ) {e e' : E → V} (h : ∀ u, e u = e' u) : besselHatGen m α e = besselHatGen m α e' := by
  rw [show e = e' from funext h]

/-- A combination `½(ψ_α(−x) ± ψ_α(x))` of the two inverse Fourier integrals. -/
theorem half_besselWaveletC_comb (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) (σ : ℝ) :
    (1 / 2 : ℝ) • (besselWaveletC m α (-x) + σ • besselWaveletC m α x) =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
        besselHatGen m α (fun u => (1 / 2 : ℝ) • (oneAddIVec u + σ • oneSubIVec u)) y := by
  have hB : Integrable fun y : E => σ • (Complex.exp (Complex.I * ⟪x, y⟫) • besselHatGen m α oneSubIVec y) :=
    (integrable_cexp_smul_besselHatGen hm α continuous_oneSubIVecE x).smul σ
  rw [besselWaveletC_neg_eq_integral hm hα, besselWaveletC_eq_integral_gen hm hα, smul_comm σ, ← smul_add,
    smul_comm (1 / 2 : ℝ), ← integral_smul, ← integral_add (integrable_cexp_smul_besselHatGen hm α
      continuous_oneAddIVecE x) hB, ← integral_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [smul_comm σ, ← smul_add, smul_comm (1 / 2 : ℝ), besselHatGen_smul, besselHatGen_add, besselHatGen_smul]

/-- **`Ψ_α` is the inverse Fourier transform of `Ψ̂_α`** [BS02, §7, p. 12]:
`Ψ_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} Ψ̂_α(y) dy`, `Ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m}`. -/
theorem besselWaveletScalarC_eq_integral (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletScalarC m α x =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletScalarHat m α y := by
  have h := half_besselWaveletC_comb hm hα x 1
  rw [one_smul] at h
  have he : besselHatGen m α (fun u => (1 / 2 : ℝ) • (oneAddIVec u + (1 : ℝ) • oneSubIVec u)) =
      besselWaveletScalarHat m α := by
    rw [besselWaveletScalarHat_eq_gen]
    refine besselHatGen_congr α fun u => ?_
    simp only [oneAddIVec, oneSubIVec]
    module
  rw [he] at h
  rw [← h, besselWaveletScalarC, besselWaveletScalar_eq_half hm, map_smul, map_add,
    cliffordConj_besselWavelet_eq_neg hm]
  rfl

/-- **`Ψ̃_α` is the inverse Fourier transform of `Ψ̃̂_α`** [BS02, §7, p. 12]:
`Ψ̃_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} Ψ̃̂_α(y) dy`, `Ψ̃̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} iξ/ρ^{m−1}`. -/
theorem besselWaveletVectorC_eq_integral (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletVectorC m α x =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletVectorHat m α y := by
  have h := half_besselWaveletC_comb hm hα x (-1)
  have he : besselHatGen m α (fun u => (1 / 2 : ℝ) • (oneAddIVec u + (-1 : ℝ) • oneSubIVec u)) =
      besselWaveletVectorHat m α := by
    rw [besselWaveletVectorHat_eq_gen]
    refine besselHatGen_congr α fun u => ?_
    simp only [oneAddIVec, oneSubIVec]
    module
  rw [he, neg_one_smul, ← sub_eq_add_neg] at h
  rw [← h, besselWaveletVectorC, besselWaveletVector_eq_half hm, map_smul, map_sub,
    cliffordConj_besselWavelet_eq_neg hm]
  rfl

/-- **`Ψ_α` is `Spin(m)`-invariant**: `s Ψ_α(s̄ x s) s̄ = Ψ_α(x)`. -/
theorem cliffordSpinRotate_besselWaveletScalarC (α : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate s (besselWaveletScalarC m α) = besselWaveletScalarC m α := by
  funext y
  rw [cliffordSpinRotate, besselWaveletScalarC, cliffordSpinConj_cliffordC, besselWaveletScalarC]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, besselWaveletScalar_eq, besselWaveletScalar_eq]
  simp_rw [ClassicalAnalysis.euclideanNormSq_smul]
  have h := radialType_spinSandwich (fun σ => ∫ t in (1 : ℝ)..α, besselProfileA m (t ^ 2 * σ)) (fun _ => 0) s x
  simp only [zero_smul, add_zero] at h
  exact h.symm

/-- **`Ψ̃_α` is `Spin(m)`-invariant**: `s Ψ̃_α(s̄ x s) s̄ = Ψ̃_α(x)`. -/
theorem cliffordSpinRotate_besselWaveletVectorC (α : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate s (besselWaveletVectorC m α) = besselWaveletVectorC m α := by
  funext y
  rw [cliffordSpinRotate, besselWaveletVectorC, cliffordSpinConj_cliffordC, besselWaveletVectorC]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, besselWaveletVector_eq, besselWaveletVector_eq]
  simp_rw [ClassicalAnalysis.euclideanNormSq_smul]
  have h := radialType_spinSandwich (fun _ => 0)
    (fun σ => -∫ t in (1 : ℝ)..α, t * besselProfileB m (t ^ 2 * σ)) s x
  simp only [zero_smul, zero_add] at h
  exact h.symm

theorem cliffordDagger_cliffordC_one : cliffordDagger m (cliffordC m 1) = cliffordC m 1 := by
  rw [cliffordDagger_cliffordC, cliffordConj_one]

theorem cliffordDagger_I_smul_euclideanVec (u : E) :
    cliffordDagger m (Complex.I • cliffordC m (euclideanVec u)) = Complex.I • cliffordC m (euclideanVec u) := by
  rw [cliffordDagger_smul, cliffordDagger_cliffordC, euclideanVec, cliffordConj_ι, map_neg, smul_neg, Complex.conj_I,
    neg_smul, neg_neg]

/-- **The transform with `Ψ_α`** [BS02, §7, p. 12]: for Schwartz `f`, `a > 0`,
`⟨Ψ_α^{a,b,s}, f⟩ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} f̂(y) dy`. -/
theorem cliffordSpinWaveletTransform_besselWaveletScalarC (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletScalarC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordHat f y) := by
  rw [cliffordSpinWaveletTransform_of_besselHatGen hm continuous_const (fun _ => cliffordDagger_cliffordC_one)
    (besselWaveletScalarC_eq_integral hm hα) (cliffordSpinRotate_besselWaveletScalarC α) f ha b s]
  simp only [cliffordCoordMul_cliffordC_one_left]

/-- **The transform with `Ψ̃_α`** [BS02, §7, p. 12]: for Schwartz `f`, `a > 0`,
`⟨Ψ̃_α^{a,b,s}, f⟩ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} iξ f̂(y) dy`. -/
theorem cliffordSpinWaveletTransform_besselWaveletVectorC (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletVectorC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y)))
          (cliffordHat f y)) :=
  cliffordSpinWaveletTransform_of_besselHatGen hm (continuous_euclideanVecC.const_smul Complex.I)
    cliffordDagger_I_smul_euclideanVec (besselWaveletVectorC_eq_integral hm hα)
    (cliffordSpinRotate_besselWaveletVectorC α) f ha b s

/-! ## The shell weight and the symbols of the twin transforms -/

theorem besselShell_nonneg (α a : ℝ) (y : E) : 0 ≤ besselShell m α a y :=
  indicator_nonneg (fun _ _ => by positivity) y

theorem besselShell_le (hm : 1 ≤ m) (α : ℝ) {a : ℝ} (ha : 0 < a) (y : E) :
    besselShell m α a y ≤ a ^ ((m : ℝ) - 1) := by
  by_cases h : a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a
  · rw [besselShell, indicator_of_mem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h]
    have h1 : (1 : ℝ) - m ≤ 0 := by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
    calc ‖y‖ ^ (1 - (m : ℝ)) ≤ a⁻¹ ^ (1 - (m : ℝ)) := rpow_le_rpow_of_nonpos (inv_pos.2 ha) h.1 h1
      _ = a ^ ((m : ℝ) - 1) := by rw [inv_rpow ha.le, ← rpow_neg ha.le]; ring_nf
  · rw [besselShell, indicator_of_notMem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h]
    positivity

theorem besselShell_eq_indicator (α : ℝ) (p : ℝ × E) :
    besselShell m α p.1 p.2 =
      indicator {p : ℝ × E | p.1⁻¹ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ α / p.1} (fun p => ‖p.2‖ ^ (1 - (m : ℝ))) p := by
  by_cases h : p.1⁻¹ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ α / p.1
  · rw [besselShell, indicator_of_mem (s := {y : E | p.1⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / p.1}) h,
      indicator_of_mem (s := {p : ℝ × E | p.1⁻¹ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ α / p.1}) h]
  · rw [besselShell, indicator_of_notMem (s := {y : E | p.1⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / p.1}) h,
      indicator_of_notMem (s := {p : ℝ × E | p.1⁻¹ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ α / p.1}) h]

theorem measurable_besselShell_prod (α : ℝ) : Measurable fun p : ℝ × E => besselShell m α p.1 p.2 := by
  simp_rw [besselShell_eq_indicator]
  refine Measurable.indicator ((measurable_norm.comp measurable_snd).pow_const _) ?_
  exact (measurableSet_le measurable_fst.inv (measurable_norm.comp measurable_snd)).inter
    (measurableSet_le (measurable_norm.comp measurable_snd) (measurable_const.div measurable_fst))

theorem measurable_besselShell (α a : ℝ) : Measurable (besselShell m α a) :=
  (measurable_besselShell_prod (m := m) α).comp (measurable_const.prodMk measurable_id)

theorem integrable_besselShell_smul (hm : 1 ≤ m) (α : ℝ) {a : ℝ} (ha : 0 < a) {Q : E → V} (hQ : Integrable Q) :
    Integrable fun y => besselShell m α a y • Q y :=
  Integrable.mono' (hQ.norm.const_mul (a ^ ((m : ℝ) - 1)))
    ((measurable_besselShell α a).aestronglyMeasurable.smul hQ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselShell_nonneg α a y)]
      exact mul_le_mul_of_nonneg_right (besselShell_le hm α ha y) (norm_nonneg _))

theorem memLp_two_besselShell_smul (hm : 1 ≤ m) (α : ℝ) {a : ℝ} (ha : 0 < a) {Q : E → V} (hQ : MemLp Q 2) :
    MemLp (fun y => besselShell m α a y • Q y) 2 :=
  hQ.of_le_mul ((measurable_besselShell α a).aestronglyMeasurable.smul hQ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselShell_nonneg α a y)]
      exact mul_le_mul_of_nonneg_right (besselShell_le hm α ha y) (norm_nonneg _))

theorem integrable_cexp_smul_of_integrable {u : E → V} (hu : Integrable u) (b : E) :
    Integrable fun y : E => Complex.exp (Complex.I * ⟪b, y⟫) • u y :=
  Integrable.mono' hu.norm
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul])

theorem measurable_symbol_cliffordHat {e : E → V} (he : Continuous e) (f : 𝓢(E, V)) :
    Measurable (fun y => cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y)) := by
  have h1 : Measurable fun y : E => e (‖y‖⁻¹ • y) := he.measurable.comp (measurable_norm.inv.smul measurable_id)
  have h2 : Measurable (cliffordHat f) := (continuous_cliffordHat f).measurable
  have hc : Continuous fun p : V × V => cliffordCoordMul p.1 p.2 := (cliffordCoordMulL m).continuous₂
  exact hc.measurable2 h1 h2

theorem norm_symbol_cliffordHat_le {e : E → V} {K : ℝ} (hK : ∀ u : E, ‖u‖ ≤ 1 → ‖e u‖ ≤ K) (f : 𝓢(E, V)) (y : E) :
    ‖cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y)‖ ≤ (‖cliffordCoordMulL m‖ * K) * ‖cliffordHat f y‖ := by
  have h := (cliffordCoordMulL m).le_opNorm₂ (e (‖y‖⁻¹ • y)) (cliffordHat f y)
  have h' : ‖cliffordCoordMulL m‖ * ‖e (‖y‖⁻¹ • y)‖ ≤ ‖cliffordCoordMulL m‖ * K :=
    mul_le_mul_of_nonneg_left (hK _ (norm_inv_norm_smul_le y)) (norm_nonneg (cliffordCoordMulL m))
  exact h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))

theorem integrable_symbol_cliffordHat {e : E → V} (he : Continuous e) (f : 𝓢(E, V)) :
    Integrable (fun y => cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y)) := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_continuous he
  exact Integrable.mono' ((integrable_cliffordHat f).norm.const_mul _)
    (measurable_symbol_cliffordHat he f).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_symbol_cliffordHat_le hK f))

theorem memLp_two_symbol_cliffordHat {e : E → V} (he : Continuous e) (f : 𝓢(E, V)) :
    MemLp (fun y => cliffordCoordMul (e (‖y‖⁻¹ • y)) (cliffordHat f y)) 2 := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_continuous he
  exact (memLp_two_cliffordHat f).of_le_mul (measurable_symbol_cliffordHat he f).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_symbol_cliffordHat_le hK f))

theorem continuous_heavisideC (σ : ℝ) : Continuous fun u : E => heavisideC m σ u := by
  have h := continuous_euclideanVecC (m := m)
  simp only [heavisideC]
  fun_prop

/-- **The complete transform with `Ψ_α` is `F⁺ + F⁻`** [BS02, §7, p. 12]. -/
theorem cliffordSpinWaveletTransform_besselWaveletScalarC_eq_add (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletScalarC m α) f a b s =
      besselTwinTransform m 1 α f a b s + besselTwinTransform m (-1) α f a b s := by
  rw [cliffordSpinWaveletTransform_besselWaveletScalarC hm hα f ha b s, besselTwinTransform, besselTwinTransform,
    ← smul_add, ← integral_add]
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← smul_add, ← smul_add, ← cliffordCoordMul_add_left, heavisideC_add, cliffordCoordMul_cliffordC_one_left]
  · exact integrable_cexp_smul_of_integrable (integrable_besselShell_smul hm α ha
      (integrable_symbol_cliffordHat (continuous_heavisideC 1) f)) b
  · exact integrable_cexp_smul_of_integrable (integrable_besselShell_smul hm α ha
      (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f)) b

/-- **The complete transform with `Ψ̃_α` is `F⁺ − F⁻`** [BS02, §7, p. 12]. -/
theorem cliffordSpinWaveletTransform_besselWaveletVectorC_eq_sub (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletVectorC m α) f a b s =
      besselTwinTransform m 1 α f a b s - besselTwinTransform m (-1) α f a b s := by
  rw [cliffordSpinWaveletTransform_besselWaveletVectorC hm hα f ha b s, besselTwinTransform, besselTwinTransform,
    ← smul_sub, ← integral_sub]
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← smul_sub, ← smul_sub, ← cliffordCoordMul_sub_left, heavisideC_sub]
  · exact integrable_cexp_smul_of_integrable (integrable_besselShell_smul hm α ha
      (integrable_symbol_cliffordHat (continuous_heavisideC 1) f)) b
  · exact integrable_cexp_smul_of_integrable (integrable_besselShell_smul hm α ha
      (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f)) b

/-! ## Plancherel for the inverse Fourier integral -/

/-- `∫ e^{i⟨b, y⟩} u(y) dy = (2π)ᵐ 𝓕⁻[u(2π ·)](b)`. -/
theorem integral_cexp_smul_eq_fourierInv (u : E → V) (b : E) :
    ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y = ((2 * π) ^ m : ℝ) • 𝓕⁻ (fun ξ : E => u ((2 * π) • ξ)) b := by
  rw [Real.fourierInv_eq']
  have hc := Measure.integral_comp_smul (volume : Measure E)
    (fun y => Complex.exp (Complex.I * ⟪b, y⟫) • u y) (2 * π)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at hc
  have he : ∫ ξ : E, Complex.exp (↑(2 * π * ⟪ξ, b⟫) * Complex.I) • u ((2 * π) • ξ) =
      ∫ ξ : E, Complex.exp (Complex.I * ⟪b, (2 * π) • ξ⟫) • u ((2 * π) • ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [real_inner_smul_right, real_inner_comm]
    push_cast; ring_nf
  rw [he, hc, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem integrable_comp_two_pi_smul {u : E → V} (hu : Integrable u) :
    Integrable fun ξ : E => u ((2 * π) • ξ) :=
  hu.comp_smul (by positivity)

theorem memLp_two_comp_two_pi_smul {u : E → V} (hum : Measurable u) (hu : MemLp u 2) :
    MemLp (fun ξ : E => u ((2 * π) • ξ)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (hum.comp (measurable_const_smul _)).aestronglyMeasurable).2 ?_
  exact ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).comp_smul (by positivity)

/-- A continuous linear map of the values commutes with the inverse Fourier integral. -/
theorem fourierInv_comp_clm (L : V →L[ℂ] V) {g : E → V} (hg : Integrable g) (w : E) :
    𝓕⁻ (fun x => L (g x)) w = L (𝓕⁻ g w) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hi : Integrable fun v : E => Complex.exp (↑(2 * π * ⟪v, w⟫) * Complex.I) • g v :=
    Integrable.mono' hg.norm
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable).smul
        hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => by
        rw [norm_smul, Complex.norm_exp]
        simp)
  rw [← L.integral_comp_comm hi]
  simp only [map_smul]

theorem inner_fourierInv_eq (X Y : Lp V 2 (volume : Measure E)) :
    inner ℂ (𝓕⁻ X : Lp V 2 (volume : Measure E)) (𝓕⁻ Y) = inner ℂ X Y := by
  rw [← Lp.inner_fourier_eq, fourier_fourierInv_eq, fourier_fourierInv_eq]

theorem norm_fourierInv_eq (X : Lp V 2 (volume : Measure E)) :
    ‖(𝓕⁻ X : Lp V 2 (volume : Measure E))‖ = ‖X‖ := by
  rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq]

/-- `(𝓕⁻ g) e_B = 𝓕⁻ (g e_B)` in `L²`, `g ∈ L¹ ∩ L²`. -/
theorem mulUnitLp_fourierInv_toLp {g : E → V} (hg1 : Integrable g) (hg2 : MemLp g 2) (B : Finset (Fin m)) :
    mulUnitLp B (𝓕⁻ (hg2.toLp g) : Lp V 2 (volume : Measure E)) =
      𝓕⁻ (mulUnitLp B (hg2.toLp g) : Lp V 2 (volume : Measure E)) := by
  set R := cliffordMulRightCC (cliffordUnit B)
  have hR1 : Integrable fun x => R (g x) := R.integrable_comp hg1
  have hR2 : MemLp (fun x => R (g x)) 2 := hg2.continuousLinearMap_comp R
  have h1 : mulUnitLp B (hg2.toLp g) = hR2.toLp (fun x => R (g x)) := by
    refine Lp.ext ?_
    refine (ContinuousLinearMap.coeFn_compLp' R (hg2.toLp g)).trans ?_
    filter_upwards [hg2.coeFn_toLp, hR2.coeFn_toLp] with x hx hx'
    rw [hx, hx']
  rw [h1]
  refine Lp.ext ?_
  refine (ContinuousLinearMap.coeFn_compLp' R _).trans ?_
  filter_upwards [coeFn_fourierInv_toLp_ae_eq hg1 hg2, coeFn_fourierInv_toLp_ae_eq hR1 hR2] with x hx hx'
  rw [hx, hx', fourierInv_comp_clm R hg1]

/-- **Plancherel for the inverse Fourier integral** in the paper's normalization: for
`u ∈ L¹ ∩ L²`, `b ↦ ∫ e^{i⟨b, y⟩} u(y) dy` is in `L²`, with `∫ |·|² = (2π)ᵐ ∫ |u|²`. -/
theorem memLp_integral_cexp_smul {u : E → V} (hum : Measurable u) (hu1 : Integrable u) (hu2 : MemLp u 2) :
    MemLp (fun b : E => ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y) 2 ∧
      ∫ b : E, ‖∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y‖ ^ 2 = (2 * π) ^ m * ∫ y, ‖u y‖ ^ 2 := by
  have h1 := integrable_comp_two_pi_smul hu1
  have h2 := memLp_two_comp_two_pi_smul hum hu2
  set U : Lp V 2 (volume : Measure E) := h2.toLp _
  have hae : (fun b : E => ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y) =ᵐ[volume]
      fun b => ((2 * π) ^ m : ℝ) • ((𝓕⁻ U : Lp V 2 (volume : Measure E)) : E → V) b := by
    filter_upwards [coeFn_fourierInv_toLp_ae_eq h1 h2] with b hb
    rw [integral_cexp_smul_eq_fourierInv, hb]
  refine ⟨((Lp.memLp (𝓕⁻ U : Lp V 2 (volume : Measure E))).const_smul ((2 * π) ^ m : ℝ)).ae_eq hae.symm, ?_⟩
  have hc : (0 : ℝ) < (2 * π) ^ m := by positivity
  calc ∫ b : E, ‖∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y‖ ^ 2
      = ∫ b : E, ((2 * π) ^ m) ^ 2 * ‖((𝓕⁻ U : Lp V 2 (volume : Measure E)) : E → V) b‖ ^ 2 :=
        integral_congr_ae (hae.mono fun b hb => by
          dsimp only at hb ⊢
          rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow])
    _ = ((2 * π) ^ m) ^ 2 * ‖U‖ ^ 2 := by
        rw [integral_const_mul, ← L2_norm_sq_eq_integral (𝕜 := ℂ), norm_fourierInv_eq]
    _ = ((2 * π) ^ m) ^ 2 * ∫ ξ : E, ‖u ((2 * π) • ξ)‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
        congr 1
        exact integral_congr_ae (h2.coeFn_toLp.mono fun ξ hξ => congrArg (fun z => ‖z‖ ^ 2) hξ)
    _ = (2 * π) ^ m * ∫ y, ‖u y‖ ^ 2 := by
        rw [Measure.integral_comp_smul (volume : Measure E) (fun y => ‖u y‖ ^ 2) (2 * π),
          finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hc), smul_eq_mul, ← mul_assoc, pow_two,
          mul_assoc ((2 * π) ^ m), mul_inv_cancel₀ hc.ne', mul_one]

/-- **The Clifford-valued Parseval identity for the inverse Fourier integral**: for `u, v ∈ L¹ ∩ L²`,
`∫ (∫ e^{i⟨b, y⟩} u)† (∫ e^{i⟨b, y⟩} v) db = (2π)ᵐ ∫ u† v`. -/
theorem integral_cliffordPairingC_integral_cexp_smul {u v : E → V} (hum : Measurable u) (hu1 : Integrable u)
    (hu2 : MemLp u 2) (hvm : Measurable v) (hv1 : Integrable v) (hv2 : MemLp v 2) :
    ∫ b : E, cliffordPairingC m (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y)
        (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • v y) =
      ((2 * π) ^ m : ℝ) • ∫ y, cliffordPairingC m (u y) (v y) := by
  have hu1' := integrable_comp_two_pi_smul hu1
  have hu2' := memLp_two_comp_two_pi_smul hum hu2
  have hv1' := integrable_comp_two_pi_smul hv1
  have hv2' := memLp_two_comp_two_pi_smul hvm hv2
  set U : Lp V 2 (volume : Measure E) := hu2'.toLp _
  set W : Lp V 2 (volume : Measure E) := hv2'.toLp _
  have hae : (fun b : E => cliffordPairingC m (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • u y)
      (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • v y)) =ᵐ[volume]
      fun b => (((2 * π) ^ m : ℝ) * ((2 * π) ^ m : ℝ)) • cliffordPairingC m
        (((𝓕⁻ U : Lp V 2 (volume : Measure E)) : E → V) b) (((𝓕⁻ W : Lp V 2 (volume : Measure E)) : E → V) b) := by
    filter_upwards [coeFn_fourierInv_toLp_ae_eq hu1' hu2', coeFn_fourierInv_toLp_ae_eq hv1' hv2'] with b hb hb'
    rw [integral_cexp_smul_eq_fourierInv, integral_cexp_smul_eq_fourierInv, hb, hb', cliffordPairingC_real_smul]
  rw [integral_congr_ae hae, integral_smul, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  have hUW : ∫ ξ, cliffordPairingC m ((U : E → V) ξ) ((W : E → V) ξ) =
      ∫ ξ : E, cliffordPairingC m (u ((2 * π) • ξ)) (v ((2 * π) • ξ)) :=
    integral_congr_ae ((hu2'.coeFn_toLp.and hv2'.coeFn_toLp).mono fun ξ hξ =>
      congrArg₂ (fun x y => cliffordPairingC m x y) hξ.1 hξ.2)
  have hs : ∑ B, inner ℂ (mulUnitLp B (𝓕⁻ U : Lp V 2 (volume : Measure E))) (𝓕⁻ W) • cliffordUnit B =
      ∫ ξ : E, cliffordPairingC m (u ((2 * π) • ξ)) (v ((2 * π) • ξ)) := by
    rw [← hUW, (integral_cliffordPairingC_eq_sum_inner U W).2]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [mulUnitLp_fourierInv_toLp hu1' hu2', inner_fourierInv_eq]
  rw [hs, Measure.integral_comp_smul (volume : Measure E) (fun y => cliffordPairingC m (u y) (v y)) (2 * π),
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_smul]
  congr 1
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-! ## The integral over the scales -/

variable (m) in
/-- The constant `(1 − α^{2−2m})/(2m − 2) = ∫₀^∞ a^{1−2m} χ_{1/ρ≤a≤α/ρ} ρ^{2−2m} da` of the
Parseval formula. -/
def besselShellConst (α : ℝ) : ℝ := (1 - α ^ (2 - 2 * (m : ℝ))) / (2 * m - 2)

theorem besselShellConst_pos (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) : 0 < besselShellConst m α := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : α ^ (2 - 2 * (m : ℝ)) < 1 := rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  exact div_pos (by linarith) (by linarith)

/-- `∫_c^d a^{1−2m} da = (d^{2−2m} − c^{2−2m})/(2 − 2m)`, `0 < c ≤ d`, `m ≥ 2`. -/
theorem integral_Ioi_indicator_Icc_rpow (hm : 2 ≤ m) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    ∫ a in Ioi (0 : ℝ), indicator (Icc c d) (fun a => a ^ (1 - 2 * (m : ℝ))) a =
      (d ^ (2 - 2 * (m : ℝ)) - c ^ (2 - 2 * (m : ℝ))) / (2 - 2 * (m : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (fun a (ha : a ∈ Icc c d) => (lt_of_lt_of_le hc ha.1 : (0 : ℝ) < a)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [uIcc_of_le hcd]; intro h; exact absurd h.1 (not_le.2 hc)⟩)]
  rw [show 1 - 2 * (m : ℝ) + 1 = 2 - 2 * (m : ℝ) by ring]

/-- **The scale integral** [BS02, §6, p. 12]: for `ρ > 0`,
`∫₀^∞ a^{1−2m} ρ^{2−2m} χ_{1/ρ≤a≤α/ρ}² da = (1 − α^{2−2m})/(2m − 2)`. -/
theorem integral_Ioi_rpow_mul_indicator_sq (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ a in Ioi (0 : ℝ), a ^ (1 - 2 * (m : ℝ)) * ρ ^ (2 - 2 * (m : ℝ)) *
      (indicator {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ} (fun _ => (1 : ℝ)) a) ^ 2 = besselShellConst m α := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpt : ∀ a : ℝ, a ^ (1 - 2 * (m : ℝ)) * ρ ^ (2 - 2 * (m : ℝ)) *
      (indicator {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ} (fun _ => (1 : ℝ)) a) ^ 2 =
      ρ ^ (2 - 2 * (m : ℝ)) * indicator (Icc ρ⁻¹ (α / ρ)) (fun a => a ^ (1 - 2 * (m : ℝ))) a := fun a => by
    by_cases h : ρ⁻¹ ≤ a ∧ a ≤ α / ρ
    · rw [indicator_of_mem (s := {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ}) h, indicator_of_mem (s := Icc ρ⁻¹ (α / ρ)) h]
      ring
    · rw [indicator_of_notMem (s := {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ}) h,
        indicator_of_notMem (s := Icc ρ⁻¹ (α / ρ)) h]
      ring
  simp_rw [hpt]
  have hle : ρ⁻¹ ≤ α / ρ := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hα hρ.le
  rw [integral_const_mul, integral_Ioi_indicator_Icc_rpow hm (inv_pos.2 hρ) hle, div_rpow (by linarith) hρ.le,
    inv_rpow hρ.le, besselShellConst]
  have hr : ρ ^ (2 - 2 * (m : ℝ)) ≠ 0 := (rpow_pos_of_pos hρ _).ne'
  have h1 : (2 - 2 * (m : ℝ)) ≠ 0 := by linarith
  have h2 : (2 * (m : ℝ) - 2) ≠ 0 := by linarith
  have h3 : ρ ^ (2 - 2 * (m : ℝ)) * (α ^ (2 - 2 * (m : ℝ)) / ρ ^ (2 - 2 * (m : ℝ)) - (ρ ^ (2 - 2 * (m : ℝ)))⁻¹) =
      α ^ (2 - 2 * (m : ℝ)) - 1 := by
    field_simp
  rw [mul_div_assoc', h3, div_eq_div_iff h1 h2]
  ring

theorem besselShell_sq_eq {α a : ℝ} (ha : 0 < a) {y : E} (hy : 0 < ‖y‖) :
    besselShell m α a y ^ 2 =
      ‖y‖ ^ (2 - 2 * (m : ℝ)) * (indicator {a : ℝ | ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖} (fun _ => (1 : ℝ)) a) ^ 2 := by
  have hiff : (a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a) ↔ (‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖) := by
    rw [inv_le_comm₀ ha hy, le_div_iff₀ ha, le_div_iff₀ hy, mul_comm]
  by_cases h : a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a
  · rw [besselShell, indicator_of_mem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h,
      indicator_of_mem (s := {a : ℝ | ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖}) (hiff.1 h), ← rpow_natCast, ← rpow_mul hy.le]
    norm_num
    ring_nf
  · rw [besselShell, indicator_of_notMem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h,
      indicator_of_notMem (s := {a : ℝ | ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖}) (fun h' => h (hiff.2 h'))]
    norm_num

theorem integral_Ioi_besselWeight (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {y : E} (hy : y ≠ 0) :
    ∫ a in Ioi (0 : ℝ), a ^ (1 - 2 * (m : ℝ)) * besselShell m α a y ^ 2 = besselShellConst m α := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [← integral_Ioi_rpow_mul_indicator_sq hm hα hy']
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  rw [besselShell_sq_eq ha hy']
  ring

theorem besselShell_zero {α a : ℝ} (ha : 0 < a) : besselShell m α a (0 : E) = 0 := by
  rw [besselShell, indicator_of_notMem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a})]
  intro h
  have := h.1
  rw [norm_zero] at this
  exact absurd this (not_le.2 (inv_pos.2 ha))

theorem integrableOn_besselWeight (α : ℝ) (y : E) :
    IntegrableOn (fun a : ℝ => a ^ (1 - 2 * (m : ℝ)) * besselShell m α a y ^ 2) (Ioi 0) := by
  rcases eq_or_ne y 0 with rfl | hy
  · refine (integrableOn_zero).congr_fun (fun a (ha : 0 < a) => ?_) measurableSet_Ioi
    rw [besselShell_zero ha]; ring
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hc : ContinuousOn (fun a : ℝ => a ^ (1 - 2 * (m : ℝ))) (Icc ‖y‖⁻¹ (α / ‖y‖)) :=
      continuousOn_id.rpow_const fun a ha => Or.inl (ne_of_gt (lt_of_lt_of_le (inv_pos.2 hy') ha.1))
    have hi : Integrable (fun a : ℝ => ‖y‖ ^ (2 - 2 * (m : ℝ)) *
        indicator (Icc ‖y‖⁻¹ (α / ‖y‖)) (fun a => a ^ (1 - 2 * (m : ℝ))) a) :=
      (hc.integrableOn_Icc.integrable_indicator measurableSet_Icc).const_mul _
    refine hi.integrableOn.congr_fun (fun a (ha : 0 < a) => ?_) measurableSet_Ioi
    dsimp only
    rw [besselShell_sq_eq ha hy']
    by_cases h : ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖
    · rw [indicator_of_mem (s := {a : ℝ | ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖}) h, indicator_of_mem (s := Icc ‖y‖⁻¹ (α / ‖y‖)) h]
      ring
    · rw [indicator_of_notMem (s := {a : ℝ | ‖y‖⁻¹ ≤ a ∧ a ≤ α / ‖y‖}) h,
        indicator_of_notMem (s := Icc ‖y‖⁻¹ (α / ‖y‖)) h]
      ring

theorem measurable_besselWeight (α : ℝ) :
    Measurable fun p : ℝ × E => p.1 ^ (1 - 2 * (m : ℝ)) * besselShell m α p.1 p.2 ^ 2 :=
  (measurable_fst.pow_const _).mul ((measurable_besselShell_prod α).pow_const 2)

/-- **Fubini over scales and frequencies**: for `H` integrable, `(a, y) ↦ a^{1−2m} χ² ρ^{2−2m} H(y)`
is integrable on `(0, ∞) × ℝᵐ`. -/
theorem integrable_besselWeight_smul (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H : E → F} (hH : Integrable H) :
    Integrable (fun p : ℝ × E => (p.1 ^ (1 - 2 * (m : ℝ)) * besselShell m α p.1 p.2 ^ 2) • H p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E => (p.1 ^ (1 - 2 * (m : ℝ)) * besselShell m α p.1 p.2 ^ 2) • H p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (measurable_besselWeight α).aestronglyMeasurable.smul hH.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y =>
    (integrableOn_besselWeight α y).smul_const (H y), ?_⟩
  refine (hH.norm.const_mul (besselShellConst m α)).congr ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with y hy
  rw [← integral_Ioi_besselWeight hm hα hy, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg ha.le _) (sq_nonneg _))]

theorem integral_besselWeight_smul (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {H : E → F} (hH : Integrable H) :
    ∫ a in Ioi (0 : ℝ), ∫ y, (a ^ (1 - 2 * (m : ℝ)) * besselShell m α a y ^ 2) • H y =
      besselShellConst m α • ∫ y, H y := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [integral_integral_swap (integrable_besselWeight_smul hm hα hH), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with y hy
  rw [integral_smul_const, integral_Ioi_besselWeight hm hα hy]

/-! ## The Parseval formula -/

variable (m) in
/-- The transform `(2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} Q(y) dy` of a symbol `Q`. -/
def besselShellTransform (α : ℝ) (Q : E → V) (a : ℝ) (b : E) : V :=
  ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) •
    ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • (besselShell m α a y • Q y)

theorem besselTwinTransform_eq_besselShellTransform (σ α : ℝ) (f : E → V) (a : ℝ) (b : E)
    (s : spinGroup (euclideanQuadraticForm m)) :
    besselTwinTransform m σ α f a b s =
      besselShellTransform m α (fun y => cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y)) a b := rfl

theorem besselWeight_identity {a : ℝ} (ha : 0 < a) :
    ((a ^ (m + 1))⁻¹ : ℝ) * (((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) *
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2))) * (2 * π) ^ m = a ^ (1 - 2 * (m : ℝ)) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have h1 : (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ m = 1 := by
    rw [← rpow_add h2, ← rpow_natCast, ← rpow_add h2]
    ring_nf
    exact rpow_zero _
  have h3 : ((a ^ (m + 1))⁻¹ : ℝ) * a ^ (1 - (m : ℝ) / 2) * a ^ (1 - (m : ℝ) / 2) = a ^ (1 - 2 * (m : ℝ)) := by
    rw [← rpow_natCast, ← rpow_neg ha.le, ← rpow_add ha, ← rpow_add ha]
    push_cast
    ring_nf
  calc ((a ^ (m + 1))⁻¹ : ℝ) * (((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) *
        ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2))) * (2 * π) ^ m
      = (((a ^ (m + 1))⁻¹ : ℝ) * a ^ (1 - (m : ℝ) / 2) * a ^ (1 - (m : ℝ) / 2)) *
          ((2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ m) := by ring
    _ = _ := by rw [h1, h3, mul_one]

theorem measurable_besselShellTransform_integrand (α : ℝ) {Q : E → V} (hQm : Measurable Q) :
    Measurable (Function.uncurry fun (p : E × ℝ) (y : E) =>
      Complex.exp (Complex.I * ⟪p.1, y⟫) • (besselShell m α p.2 y • Q y)) := by
  have h1 : Measurable fun q : (E × ℝ) × E => Complex.exp (Complex.I * ⟪q.1.1, q.2⟫) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_fst.comp continuous_fst).inner continuous_snd)))).measurable
  have h2 : Measurable fun q : (E × ℝ) × E => besselShell m α q.1.2 q.2 :=
    (measurable_besselShell_prod α).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact h1.smul (h2.smul (hQm.comp measurable_snd))

theorem stronglyMeasurable_besselShellTransform (α : ℝ) {Q : E → V} (hQm : Measurable Q) :
    StronglyMeasurable fun p : E × ℝ => besselShellTransform m α Q p.2 p.1 := by
  have hI := (measurable_besselShellTransform_integrand α hQm).stronglyMeasurable.integral_prod_right
    (ν := (volume : Measure E))
  have hc : Measurable fun p : E × ℝ => (2 * π) ^ (-((m : ℝ) / 2)) * p.2 ^ (1 - (m : ℝ) / 2) :=
    measurable_const.mul (measurable_snd.pow_const _)
  exact hc.stronglyMeasurable.smul hI

theorem memLp_besselShellTransform (hm : 1 ≤ m) (α : ℝ) {a : ℝ} (ha : 0 < a) {Q : E → V} (hQm : Measurable Q)
    (hQ1 : Integrable Q) (hQ2 : MemLp Q 2) :
    MemLp (besselShellTransform m α Q a) 2 ∧
      ∫ b, ‖besselShellTransform m α Q a b‖ ^ 2 =
        ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) ^ 2 * (2 * π) ^ m *
          ∫ y, besselShell m α a y ^ 2 * ‖Q y‖ ^ 2 := by
  have hum : Measurable fun y => besselShell m α a y • Q y := (measurable_besselShell α a).smul hQm
  have h := memLp_integral_cexp_smul hum (integrable_besselShell_smul hm α ha hQ1)
    (memLp_two_besselShell_smul hm α ha hQ2)
  refine ⟨h.1.const_smul ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)), ?_⟩
  have hn : ∫ y, ‖besselShell m α a y • Q y‖ ^ 2 = ∫ y, besselShell m α a y ^ 2 * ‖Q y‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
  calc ∫ b, ‖besselShellTransform m α Q a b‖ ^ 2
      = ∫ b, ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) ^ 2 *
          ‖∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • (besselShell m α a y • Q y)‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun b => by
          dsimp only
          rw [besselShellTransform, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
    _ = _ := by rw [integral_const_mul, h.2, hn, mul_assoc]

theorem integrable_cliffordPairingC_of_memLp {Q R : E → V} (hQ : MemLp Q 2) (hR : MemLp R 2) :
    Integrable fun y => cliffordPairingC m (Q y) (R y) :=
  (integral_cliffordPairingC_eq_sum_inner (hQ.toLp Q) (hR.toLp R)).1.congr
    ((hQ.coeFn_toLp.and hR.coeFn_toLp).mono fun _ hy => congrArg₂ (fun x z => cliffordPairingC m x z) hy.1 hy.2)

/-- The squared norm `a^{−(m+1)} |F(a, b)|²` is integrable on `ℝᵐ × (0, ∞)`. -/
theorem integrable_norm_sq_besselShellTransform (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {Q : E → V} (hQm : Measurable Q)
    (hQ1 : Integrable Q) (hQ2 : MemLp Q 2) :
    Integrable (fun p : E × ℝ => ‖((p.2 ^ (m + 1))⁻¹ : ℝ)‖ * ‖besselShellTransform m α Q p.2 p.1‖ ^ 2)
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm1 : 1 ≤ m := by omega
  have hF := stronglyMeasurable_besselShellTransform (m := m) α hQm
  have hmeas : AEStronglyMeasurable (fun p : E × ℝ => ‖((p.2 ^ (m + 1))⁻¹ : ℝ)‖ *
      ‖besselShellTransform m α Q p.2 p.1‖ ^ 2) ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (((measurable_snd.pow_const (m + 1)).inv.norm).mul (hF.measurable.norm.pow_const 2)).aestronglyMeasurable
  have hsq : Integrable fun y => ‖Q y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hQ2.aestronglyMeasurable).1 hQ2
  have hW := (integrable_besselWeight_smul hm hα hsq).integral_prod_left
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have h := (memLp_besselShellTransform hm1 α ha hQm hQ1 hQ2).1
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).const_mul _
  · refine hW.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    simp only [norm_mul, norm_norm, norm_pow]
    rw [integral_const_mul, (memLp_besselShellTransform hm1 α ha hQm hQ1 hQ2).2, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (pow_pos ha _)), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [← besselWeight_identity ha]
    ring

theorem norm_smul_cliffordPairingC_le (k : ℝ) (x z : V) :
    ‖k • cliffordPairingC m x z‖ ≤ ‖cliffordPairingC m‖ * (‖k‖ * ‖x‖ ^ 2 + ‖k‖ * ‖z‖ ^ 2) := by
  have h1 := (cliffordPairingC m).le_opNorm₂ x z
  have h2 : ‖x‖ * ‖z‖ ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg z]
  have hk := norm_nonneg k
  have hP := norm_nonneg (cliffordPairingC m)
  rw [norm_smul]
  calc ‖k‖ * ‖cliffordPairingC m x z‖
      ≤ ‖k‖ * (‖cliffordPairingC m‖ * ‖x‖ * ‖z‖) := mul_le_mul_of_nonneg_left h1 hk
    _ = ‖cliffordPairingC m‖ * (‖k‖ * (‖x‖ * ‖z‖)) := by ring
    _ ≤ ‖cliffordPairingC m‖ * (‖k‖ * (‖x‖ ^ 2 + ‖z‖ ^ 2)) := by gcongr
    _ = _ := by ring

theorem measurable_cliffordPairingC_comp {X : Type*} [MeasurableSpace X] {F G : X → V} (hF : Measurable F)
    (hG : Measurable G) : Measurable fun p => cliffordPairingC m (F p) (G p) := by
  have hc : Continuous fun p : V × V => cliffordCoordMul p.1 p.2 := (cliffordCoordMulL m).continuous₂
  have hd : Measurable fun p => cliffordDagger m (F p) := (cliffordDaggerSL m).continuous.measurable.comp hF
  simp only [cliffordPairingC_apply]
  exact hc.measurable2 hd hG

theorem measurable_besselShellTransform_pairing (α : ℝ) {Q R : E → V} (hQm : Measurable Q) (hRm : Measurable R) :
    Measurable fun p : E × ℝ => ((p.2 ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (besselShellTransform m α Q p.2 p.1) (besselShellTransform m α R p.2 p.1) := by
  have hFQ := (stronglyMeasurable_besselShellTransform (m := m) α hQm).measurable
  have hFR := (stronglyMeasurable_besselShellTransform (m := m) α hRm).measurable
  have hk : Measurable fun p : E × ℝ => ((p.2 ^ (m + 1))⁻¹ : ℝ) := (measurable_snd.pow_const (m + 1)).inv
  have hP : Measurable fun p : E × ℝ =>
      cliffordPairingC m (besselShellTransform m α Q p.2 p.1) (besselShellTransform m α R p.2 p.1) :=
    measurable_cliffordPairingC_comp hFQ hFR
  exact hk.smul hP

theorem integrable_besselShellTransform_pairing (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {Q R : E → V}
    (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2)
    (hRm : Measurable R) (hR1 : Integrable R) (hR2 : MemLp R 2) :
    Integrable (fun p : E × ℝ => ((p.2 ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (besselShellTransform m α Q p.2 p.1) (besselShellTransform m α R p.2 p.1))
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hNQ := integrable_norm_sq_besselShellTransform hm hα hQm hQ1 hQ2
  have hNR := integrable_norm_sq_besselShellTransform hm hα hRm hR1 hR2
  refine Integrable.mono' ((hNQ.add hNR).const_mul ‖cliffordPairingC m‖)
    (measurable_besselShellTransform_pairing α hQm hRm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  exact norm_smul_cliffordPairingC_le _ _ _

/-- **The Parseval identity over translations and scales** [BS02, §6, p. 12]: for symbols
`Q, R ∈ L¹ ∩ L²`, `m ≥ 2`, `α ≥ 1`,
`∫_{ℝᵐ} ∫₀^∞ F_Q(a, b)† F_R(a, b) da/a^{m+1} db = (1 − α^{2−2m})/(2m − 2) ∫ Q† R`. -/
theorem integral_integral_besselShellTransform_pairing (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) {Q R : E → V}
    (hQm : Measurable Q) (hQ1 : Integrable Q) (hQ2 : MemLp Q 2)
    (hRm : Measurable R) (hR1 : Integrable R) (hR2 : MemLp R 2) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (besselShellTransform m α Q a b) (besselShellTransform m α R a b) =
      besselShellConst m α • ∫ y, cliffordPairingC m (Q y) (R y) := by
  have hm1 : 1 ≤ m := by omega
  rw [integral_integral_swap (integrable_besselShellTransform_pairing hm hα hQm hQ1 hQ2 hRm hR1 hR2)]
  have step : ∀ a ∈ Ioi (0 : ℝ), ∫ b, ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (besselShellTransform m α Q a b) (besselShellTransform m α R a b) =
      ∫ y, (a ^ (1 - 2 * (m : ℝ)) * besselShell m α a y ^ 2) • cliffordPairingC m (Q y) (R y) := by
    intro a (ha : 0 < a)
    have hu : Measurable fun y => besselShell m α a y • Q y := (measurable_besselShell α a).smul hQm
    have hv : Measurable fun y => besselShell m α a y • R y := (measurable_besselShell α a).smul hRm
    simp only [besselShellTransform, cliffordPairingC_real_smul]
    rw [integral_smul, integral_smul, integral_cliffordPairingC_integral_cexp_smul hu
      (integrable_besselShell_smul hm1 α ha hQ1) (memLp_two_besselShell_smul hm1 α ha hQ2) hv
      (integrable_besselShell_smul hm1 α ha hR1) (memLp_two_besselShell_smul hm1 α ha hR2)]
    simp only [cliffordPairingC_real_smul]
    rw [smul_smul, smul_smul, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [smul_smul, ← besselWeight_identity ha]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi step]
  exact integral_besselWeight_smul hm hα (integrable_cliffordPairingC_of_memLp hQ2 hR2)

variable (m) in
/-- **The admissibility constant of the twin transforms** [BS02, §6, p. 12]:
`C = (2π)ᵐ vol(Spin(m)) (1 − α^{2−2m})/(2m − 2)`. -/
def besselAdmissibility (α : ℝ) : ℝ :=
  (2 * π) ^ m * (spinHaar m).real univ * ((1 - α ^ (2 - 2 * (m : ℝ))) / (2 * m - 2))

theorem besselAdmissibility_eq_mul (α : ℝ) :
    besselAdmissibility m α = (2 * π) ^ m * (spinHaar m).real univ * besselShellConst m α := rfl

theorem spinHaar_real_univ_pos (hm : 0 < m) : 0 < (spinHaar m).real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (spinHaar_ne_zero hm)) (measure_ne_top _ _)

theorem besselAdmissibility_pos (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) : 0 < besselAdmissibility m α := by
  rw [besselAdmissibility_eq_mul]
  have := spinHaar_real_univ_pos (m := m) (by omega)
  have := besselShellConst_pos hm hα
  positivity

/-- **The admissibility constant as an integral** [BS02, §6, p. 12]: for every `ρ > 0`,
`C = (2π)ᵐ ∫_{Spin(m)} ∫₀^∞ a^{1−2m} ρ^{2−2m} χ_{1/ρ≤a≤α/ρ}² da ds`. -/
theorem besselAdmissibility_eq (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 < ρ) :
    besselAdmissibility m α = (2 * π) ^ m * ∫ _s, (∫ a in Ioi (0 : ℝ), a ^ (1 - 2 * (m : ℝ)) *
      ρ ^ (2 - 2 * (m : ℝ)) * (indicator {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ} (fun _ => (1 : ℝ)) a) ^ 2) ∂spinHaar m := by
  simp_rw [integral_Ioi_rpow_mul_indicator_sq hm hα.le hρ]
  rw [integral_const, smul_eq_mul, besselAdmissibility_eq_mul, mul_assoc]

/-- **The Parseval formula of the twin transforms** [BS02, §6, p. 12]: for Schwartz `f`, `g`,
`m ≥ 2`, `α > 1`, `σ ∈ ℝ` (the paper's `σ = ±1`),
`[F^σ, G^σ] = (2π)^{−m} ∫ (P^σ f)^(y)† (P^σ g)^(y) dy`, the bracket normalized by
`C = (2π)ᵐ vol(Spin(m)) (1 − α^{2−2m})/(2m − 2)`. -/
theorem cliffordSpinWaveletBracket_besselTwinTransform (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) (σ : ℝ)
    (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (besselAdmissibility m α) (besselTwinTransform m σ α f)
        (besselTwinTransform m σ α g) =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y))
        (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat g y)) := by
  have he := continuous_heavisideC (m := m) σ
  have hs : ∀ s : spinGroup (euclideanQuadraticForm m),
      ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (besselTwinTransform m σ α f a b s) (besselTwinTransform m σ α g a b s) =
      besselShellConst m α • ∫ y, cliffordPairingC m
        (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y))
        (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat g y)) := fun s =>
    integral_integral_besselShellTransform_pairing hm hα.le (measurable_symbol_cliffordHat he f)
      (integrable_symbol_cliffordHat he f) (memLp_two_symbol_cliffordHat he f)
      (measurable_symbol_cliffordHat he g) (integrable_symbol_cliffordHat he g) (memLp_two_symbol_cliffordHat he g)
  rw [cliffordSpinWaveletBracket]
  simp_rw [hs]
  rw [integral_const, smul_smul, smul_smul, besselAdmissibility_eq_mul]
  have h1 := spinHaar_real_univ_pos (m := m) (by omega)
  have h2 := besselShellConst_pos hm hα
  congr 1
  field_simp

/-- **The Parseval formula on `P^σ L²`** [BS02, §6, p. 12]: for `f`, `g` with `P^σ f = f`,
`P^σ g = g`, i.e. `½(1 + σ iξ) f̂ = f̂`, `[F^σ, G^σ] = ∫ f† g`. -/
theorem cliffordSpinWaveletBracket_besselTwinTransform_of_proj (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) (σ : ℝ)
    {f g : 𝓢(E, V)} (hf : ∀ y : E, cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y) = cliffordHat f y)
    (hg : ∀ y : E, cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat g y) = cliffordHat g y) :
    cliffordSpinWaveletBracket m (besselAdmissibility m α) (besselTwinTransform m σ α f)
        (besselTwinTransform m σ α g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordSpinWaveletBracket_besselTwinTransform hm hα σ f g]
  simp_rw [hf, hg]
  exact integral_cliffordPairingC_cliffordHat f g

/-! ## The admissibility of `Ψ_α` -/

/-- **`Ψ̂_α Ψ̂_α†` is real** [BS02, §6, p. 12]: the first admissibility condition. -/
theorem besselWaveletScalarHat_mul_dagger (α : ℝ) (u : E) :
    ∃ r : ℝ, cliffordCoordMul (besselWaveletScalarHat m α u) (cliffordDagger m (besselWaveletScalarHat m α u)) =
      (r : ℂ) • cliffordC m 1 := by
  by_cases h : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ α
  · refine ⟨((2 * π) ^ ((m : ℝ) / 2) * ‖u‖ ^ (1 - (m : ℝ))) ^ 2, ?_⟩
    rw [besselWaveletScalarHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, ← Complex.coe_smul,
      cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_cliffordC_one, cliffordCoordMul_smul_left,
      cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_left, smul_smul]
    push_cast
    ring_nf
  · refine ⟨0, ?_⟩
    rw [besselWaveletScalarHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h]
    simp [cliffordCoordMul]

theorem norm_sq_besselWaveletScalarHat_div (α : ℝ) (u : E) :
    ‖besselWaveletScalarHat m α u‖ ^ 2 / ‖u‖ ^ m =
      indicator (Icc 1 α) (fun r => (2 * π) ^ m * (r ^ (2 - 2 * (m : ℝ)) / r ^ m)) ‖u‖ := by
  by_cases h : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ α
  · rw [besselWaveletScalarHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h,
      indicator_of_mem (s := Icc 1 α) h, norm_smul, norm_cliffordC_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow]
    have hu : 0 < ‖u‖ := lt_of_lt_of_le one_pos h.1
    have e1 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity), ← rpow_natCast]; norm_num
    have e2 : (‖u‖ ^ (1 - (m : ℝ))) ^ 2 = ‖u‖ ^ (2 - 2 * (m : ℝ)) := by
      rw [← rpow_natCast _ 2, ← rpow_mul hu.le]; norm_num; ring_nf
    rw [e1, e2, mul_div_assoc]
  · rw [besselWaveletScalarHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h,
      indicator_of_notMem (s := Icc 1 α) h]
    simp

/-- **The admissibility integral of `Ψ_α`** [BS02, §6, p. 12]:
`∫ |Ψ̂_α(u)|²/|u|ᵐ du = (2π)ᵐ σ(S^{m−1}) (1 − α^{2−2m})/(2m − 2)`. -/
theorem integral_norm_sq_besselWaveletScalarHat_div (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) :
    ∫ u, ‖besselWaveletScalarHat m α u‖ ^ 2 / ‖u‖ ^ m =
      (2 * π) ^ m * (sphereMeasure m).real univ * ((1 - α ^ (2 - 2 * (m : ℝ))) / (2 * m - 2)) := by
  set G : ℝ → ℝ := indicator (Icc 1 α) (fun r => (2 * π) ^ m * (r ^ (2 - 2 * (m : ℝ)) / r ^ m))
  simp_rw [norm_sq_besselWaveletScalarHat_div]
  have h1 : ∫ u : E, G ‖u‖ = ∫ x : EuclideanPoint m, G (euclideanNorm x) := by
    rw [← integral_euclideanSpaceEquiv (fun x => G (euclideanNorm x))]
    simp only [euclideanNorm_euclideanSpaceEquiv]
  have hG : ∀ r ∈ Ioi (0 : ℝ), r ^ (m - 1) • G r =
      (2 * π) ^ m * indicator (Icc 1 α) (fun r => r ^ (1 - 2 * (m : ℝ))) r := by
    intro r (hr : 0 < r)
    by_cases h : r ∈ Icc 1 α
    · simp only [G, indicator_of_mem h, smul_eq_mul]
      rw [← rpow_natCast r (m - 1), ← rpow_natCast r m, Nat.cast_sub (by omega : 1 ≤ m)]
      rw [← rpow_sub hr, mul_left_comm, ← rpow_add hr]
      congr 2
      push_cast
      ring
    · simp only [G, indicator_of_notMem h, smul_zero, mul_zero]
  rw [h1, integral_radial (by omega), setIntegral_congr_fun measurableSet_Ioi hG, integral_const_mul,
    integral_Ioi_indicator_Icc_rpow hm one_pos hα.le, one_rpow, smul_eq_mul]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (2 - 2 * (m : ℝ)) ≠ 0 := by linarith
  have h4 : (2 * (m : ℝ) - 2) ≠ 0 := by linarith
  rw [show (α ^ (2 - 2 * (m : ℝ)) - 1) / (2 - 2 * (m : ℝ)) = (1 - α ^ (2 - 2 * (m : ℝ))) / (2 * m - 2) by
    rw [div_eq_div_iff h3 h4]; ring]
  ring

theorem spinHaar_real_univ_eq : (spinHaar m).real univ = (sphereMeasure m).real univ := by
  have h : spinHaar m univ = sphereMeasure m univ := by
    rw [← rotationHaar_univ, ← map_spinRotation_spinHaar, Measure.map_apply measurable_spinRotation MeasurableSet.univ,
      preimage_univ]
  rw [measureReal_def, measureReal_def, h]

/-- **`C` is the admissibility integral of `Ψ_α`** [BS02, §6, p. 12]:
`C = ∫ |Ψ̂_α(u)|²/|u|ᵐ du`, `vol(Spin(m)) = σ(S^{m−1})`. -/
theorem besselAdmissibility_eq_integral_norm_sq (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) :
    besselAdmissibility m α = ∫ u, ‖besselWaveletScalarHat m α u‖ ^ 2 / ‖u‖ ^ m := by
  rw [integral_norm_sq_besselWaveletScalarHat_div hm hα, besselAdmissibility, spinHaar_real_univ_eq]

/-! ## Two printed forms of the complete transform -/

theorem measure_besselShell_set_pos (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    0 < volume {y : E | α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / α} := by
  have hα0 : 0 < α := lt_trans one_pos hα
  have hi : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hi0 : 0 < α⁻¹ := inv_pos.2 hα0
  set e : E := EuclideanSpace.single (⟨0, by omega⟩ : Fin m) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  set c : ℝ := (1 + α⁻¹) / 2
  set r : ℝ := (1 - α⁻¹) / 2
  have hr : 0 < r := by simp only [r]; linarith
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hy0 : ‖c • e‖ = c := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0]
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (c • e) hr) (measure_mono fun y hy => ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 := norm_sub_norm_le (c • e) y
  have h2 := norm_sub_norm_le y (c • e)
  rw [norm_sub_rev] at h1
  rw [hy0] at h1 h2
  refine ⟨?_, ?_⟩
  · simp only [c, r] at h1 hy; linarith
  · rw [div_self hα0.ne']; simp only [c, r] at h2 hy; linarith

/-- The comparison behind the two errata of [BS02, §7, pp. 12–13]: on the shell `α⁻¹ ≤ ρ ≤ 1`,
`ρ^{1−m} ≥ 1` and `(2π)^{−m/2} > (2π)^{−m}`. -/
theorem besselShell_errata_lt (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) {h : E → ℝ} (hc : Continuous h)
    (hpos : ∀ y : E, α⁻¹ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < h y) :
    (((2 * π) ^ m : ℝ)⁻¹ * α ^ (1 - (m : ℝ) / 2)) *
        ∫ y, indicator {y : E | α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / α} (fun _ => (1 : ℝ)) y * h y <
      ((2 * π) ^ (-((m : ℝ) / 2)) * α ^ (1 - (m : ℝ) / 2)) * ∫ y, besselShell m α α y * h y := by
  have hα0 : 0 < α := lt_trans one_pos hα
  set S : Set E := {y : E | α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / α}
  have hS : MeasurableSet S := measurableSet_besselShell α⁻¹ (α / α)
  have hSm : ∀ y ∈ S, α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 := fun y hy => ⟨hy.1, by rw [← div_self hα0.ne']; exact hy.2⟩
  have hSsub : S ⊆ Metric.closedBall (0 : E) 1 := fun y hy => by simpa using (hSm y hy).2
  have hhB : IntegrableOn h (Metric.closedBall (0 : E) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hχ : (fun y => indicator S (fun _ => (1 : ℝ)) y * h y) = indicator S h := funext fun y => by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  have hI1 : Integrable (indicator S h) := (hhB.mono_set hSsub).integrable_indicator hS
  have hle : ∀ y, indicator S h y ≤ besselShell m α α y * h y := fun y => by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, besselShell, indicator_of_mem (s := S) hy]
      have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (inv_pos.2 hα0) (hSm y hy).1
      have h1 : 1 ≤ ‖y‖ ^ (1 - (m : ℝ)) := one_le_rpow_of_pos_of_le_one_of_nonpos hy0 (hSm y hy).2
        (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
      have h2 := hpos y (hSm y hy).1 (hSm y hy).2
      nlinarith
    · rw [indicator_of_notMem hy, besselShell, indicator_of_notMem (s := S) hy, zero_mul]
  have hI2 : Integrable fun y => besselShell m α α y * h y := by
    refine Integrable.mono' (hI1.norm.const_mul (α ^ ((m : ℝ) - 1)))
      ((measurable_besselShell α α).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (besselShell_nonneg α α y)]
      exact mul_le_mul_of_nonneg_right (besselShell_le hm α hα0 y) (norm_nonneg _)
    · rw [besselShell, indicator_of_notMem (s := S) hy, zero_mul, norm_zero]
      positivity
  have hpos1 : 0 < ∫ y, indicator S h y := by
    rw [integral_indicator hS, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun y hy => (hpos y (hSm y hy).1 (hSm y hy).2).le))
      (hhB.mono_set hSsub)]
    rw [inter_eq_right.2 fun y hy => (hpos y (hSm y hy).1 (hSm y hy).2).ne']
    exact measure_besselShell_set_pos hm hα
  have hmono : ∫ y, indicator S h y ≤ ∫ y, besselShell m α α y * h y := integral_mono hI1 hI2 hle
  have hK : 0 < α ^ (1 - (m : ℝ) / 2) := rpow_pos_of_pos hα0 _
  have hc2 : ((2 * π) ^ m : ℝ)⁻¹ < (2 * π) ^ (-((m : ℝ) / 2)) := by
    rw [← rpow_natCast, ← rpow_neg (by positivity)]
    exact rpow_lt_rpow_of_exponent_lt (by linarith [Real.pi_gt_three]) (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
  rw [hχ]
  calc ((2 * π) ^ m : ℝ)⁻¹ * α ^ (1 - (m : ℝ) / 2) * ∫ y, indicator S h y
      < (2 * π) ^ (-((m : ℝ) / 2)) * α ^ (1 - (m : ℝ) / 2) * ∫ y, indicator S h y := by gcongr
    _ ≤ _ := by gcongr

theorem besselTwin_printed_ne (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) {h : E → ℝ} (hc : Continuous h)
    (hpos : ∀ y : E, α⁻¹ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < h y) {Q : E → V} {t : ℝ} (ht : t ≠ 0)
    (hQ : ∀ y, Q y = (t * h y) • cliffordC m 1) :
    ((2 * π) ^ (-((m : ℝ) / 2)) * α ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪(0 : E), y⟫) •
        (besselShell m α α y • Q y) ≠
      (((2 * π) ^ m : ℝ)⁻¹ * α ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪(0 : E), y⟫) •
        (indicator {y : E | α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / α} (fun _ => (1 : ℝ)) y • Q y) := by
  intro heq
  have hpt : ∀ (w : E → ℝ) (y : E), Complex.exp (Complex.I * ⟪(0 : E), y⟫) • (w y • Q y) =
      (t * (w y * h y)) • cliffordC m 1 := fun w y => by
    rw [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hQ, smul_smul]
    congr 1
    ring
  simp_rw [hpt] at heq
  rw [integral_smul_const, integral_smul_const, smul_smul, smul_smul, integral_const_mul, integral_const_mul] at heq
  have hne : cliffordC m 1 ≠ 0 := fun h0 => by
    have := norm_cliffordC_one (m := m)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h1 := smul_left_injective ℝ hne heq
  have h2 := besselShell_errata_lt hm hα hc hpos
  have h3 : ((2 * π) ^ (-((m : ℝ) / 2)) * α ^ (1 - (m : ℝ) / 2)) * ∫ y, besselShell m α α y * h y =
      (((2 * π) ^ m : ℝ)⁻¹ * α ^ (1 - (m : ℝ) / 2)) *
        ∫ y, indicator {y : E | α⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / α} (fun _ => (1 : ℝ)) y * h y := by
    have := h1
    rw [mul_left_comm _ t, mul_left_comm _ t] at this
    exact mul_left_cancel₀ ht this
  linarith

theorem cliffordHat_cliffordHermiteWaveletC_zero (hm : 1 ≤ m) (y : E) :
    cliffordHat (cliffordHermiteWaveletC m 0) y =
      (1 * ((2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))) • cliffordC m 1 := by
  rw [cliffordHat_cliffordHermiteWaveletC (by omega), pow_zero, pow_zero, mul_one, ← norm_sq_eq_euclideanNormSq_ofLp,
    one_mul, ← Complex.ofReal_mul, Complex.coe_smul]

theorem cliffordCoordMul_I_smul_cliffordHat_cliffordHermiteWaveletC_one (hm : 1 ≤ m) (y : E) :
    cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y)))
        (cliffordHat (cliffordHermiteWaveletC m 1) y) =
      (-1 * ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ * Real.exp (-‖y‖ ^ 2 / 2))) • cliffordC m 1 := by
  have hv : cliffordC m (euclideanVec (‖y‖⁻¹ • y)) = (‖y‖⁻¹ : ℝ) • cliffordC m (euclideanVec y) := by
    rw [euclideanVec, WithLp.ofLp_smul, map_smul, map_smul]
    rfl
  rw [cliffordHat_cliffordHermiteWaveletC (by omega), pow_one, pow_one, ← norm_sq_eq_euclideanNormSq_ofLp, hv,
    ← Complex.coe_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    show cliffordC m (ιₘ (WithLp.ofLp y)) = cliffordC m (euclideanVec y) from rfl, cliffordC_euclideanVec_mul_self,
    smul_smul, smul_smul, ← Complex.coe_smul (-‖y‖ ^ 2), smul_smul,
    ← Complex.coe_smul (-1 * ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ * Real.exp (-‖y‖ ^ 2 / 2)))]
  congr 1
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have h2 : ((‖y‖ : ℝ) : ℂ)⁻¹ * ((‖y‖ : ℝ) : ℂ) ^ 2 = ((‖y‖ : ℝ) : ℂ) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have : ((‖y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)
      field_simp
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_one]
  linear_combination (-(((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((Real.exp (-‖y‖ ^ 2 / 2) : ℝ) : ℂ) *
    (((‖y‖ : ℝ) : ℂ)⁻¹ * ((‖y‖ : ℝ) : ℂ) ^ 2)) * hI +
    (-(((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((Real.exp (-‖y‖ ^ 2 / 2) : ℝ) : ℂ)) * h2

/-- **The printed form of `F⁺ + F⁻` fails** [BS02, §7, p. 12]:
`F⁺ + F⁻ = (2π)^{−m} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} f̂(y) dy` is false (it misses `ρ^{1−m}`, and
the constant is `(2π)^{−m/2}`): the Gaussian at `a = α`, `b = 0` refutes it. -/
theorem not_forall_besselTwinTransform_add_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ b s, besselTwinTransform m 1 α f a b s + besselTwinTransform m (-1) α f a b s =
      (((2 * π) ^ m : ℝ)⁻¹ * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (indicator {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a} (fun _ => (1 : ℝ)) y • cliffordHat f y) := by
  intro H
  have hα0 : 0 < α := lt_trans one_pos hα
  have h := H (cliffordHermiteWaveletC m 0) α hα0 0 1
  rw [← cliffordSpinWaveletTransform_besselWaveletScalarC_eq_add hm hα.le _ hα0,
    cliffordSpinWaveletTransform_besselWaveletScalarC hm hα.le _ hα0] at h
  refine besselTwin_printed_ne hm hα (h := fun y => (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
    (by fun_prop) (fun y _ _ => by positivity) one_ne_zero (cliffordHat_cliffordHermiteWaveletC_zero hm) h

/-- **The printed form of `F⁺ − F⁻` fails** [BS02, §7, pp. 12–13]:
`F⁺ − F⁻ = (2π)^{−m} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} (iξ) f̂(y) dy` is false: `ψ₁ = x e^{−|x|²/2}` at
`a = α`, `b = 0` refutes it. -/
theorem not_forall_besselTwinTransform_sub_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ b s, besselTwinTransform m 1 α f a b s - besselTwinTransform m (-1) α f a b s =
      (((2 * π) ^ m : ℝ)⁻¹ * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (indicator {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a} (fun _ => (1 : ℝ)) y •
          cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y))) (cliffordHat f y)) := by
  intro H
  have hα0 : 0 < α := lt_trans one_pos hα
  have h := H (cliffordHermiteWaveletC m 1) α hα0 0 1
  rw [← cliffordSpinWaveletTransform_besselWaveletVectorC_eq_sub hm hα.le _ hα0,
    cliffordSpinWaveletTransform_besselWaveletVectorC hm hα.le _ hα0] at h
  refine besselTwin_printed_ne hm hα (h := fun y => (2 * π) ^ ((m : ℝ) / 2) * ‖y‖ * Real.exp (-‖y‖ ^ 2 / 2))
    (by fun_prop) (fun y hy _ => ?_) (by norm_num : (-1 : ℝ) ≠ 0)
    (cliffordCoordMul_I_smul_cliffordHat_cliffordHermiteWaveletC_one hm) h
  have : 0 < ‖y‖ := lt_of_lt_of_le (inv_pos.2 hα0) hy
  positivity

end CliffordAnalysis
