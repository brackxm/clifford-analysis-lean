/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletRotation

/-!
# The Parseval formula of the Clifford wavelet transform with rotations

[BS01, §4]: for a mother wavelet `ψ` with

(i) `ψ̂ ψ̂†` real valued, and (ii) `∫ |ψ̂(u)|²/|u|ᵐ du < ∞`

(`CliffordSpinAdmissible`, in mathlib's Fourier transform `𝓕ψ`; both conditions are invariant under
`u ↦ 2πu`), the continuous wavelet transform `T_ψ f(a, b, s)` of `Transform/CliffordWaveletRotation.lean`
satisfies, for `m ≥ 2` and Schwartz signals `f`, `g`,

`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b, s))† T_ψ g(a, b, s) da/a^{m+1} db ds = C_ψ ∫ f† g`,

`C_ψ = ∫ |𝓕ψ(u)|²/|u|ᵐ du` (`cliffordSpinAdmissibility`), `ds` the Haar measure `spinHaar m` of total
mass `a_m = σ(S^{m−1})` (`Axial/SpecialOrthogonalHaar.lean`).

## The argument

By (i), `𝓕ψ_s 𝓕ψ_s† = |𝓕ψ(s̄ · s)|²`, so Plancherel in `b` gives, for each `a` and `s`,
`a^{−(m+1)} ∫ (T_ψ f)† T_ψ g db = ∫ k(s, a, ξ) (𝓕f)† 𝓕g dξ` with the kernel
`k(R, a, ξ) = a⁻¹ |𝓕ψ(a R⁻¹ ξ)|²` (`cliffordSpinKernel`).  The rotation average of
`Axial/SpecialOrthogonalHaar.lean` gives `∫_{SO(m)} ∫₀^∞ k(R, a, ξ) da dR = C_ψ` for every `ξ ≠ 0`
(`lintegral_cliffordSpinKernel`), which makes `k (𝓕f)† 𝓕g` integrable on `SO(m) × (0, ∞) × ℝᵐ` and
the triple integral `C_ψ ∫ (𝓕f)† 𝓕g`.  For almost every `s` the `(a, b)`-integrand is integrable,
which allows the source's order of integration.

## Main results

* `integral_cliffordSpinWaveletTransform_pairing` — the Parseval formula, `a` outside `b`;
* `integral_integral_cliffordSpinWaveletTransform_pairing` — in the source's order, `b` outside `a`;
* `cliffordSpinWaveletBracket_eq` — `[F_ψ, G_ψ] = ⟨f, g⟩`;
* `lintegral_norm_sq_cliffordSpinWaveletTransform` — the isometry,
  `∫∫∫ |T_ψ f|² da/a^{m+1} db ds = C_ψ ∫ |f|²`;
* `cliffordSpinWaveletTransform_reconstruction` — the reconstruction formula, weakly;
* `cliffordSpinAdmissibility_eq_cliffordHat`, `lintegral_cliffordSpinKernel` — the admissibility
  constant in the source's Fourier transform and as the rotation average;
* `cliffordHat_zero_eq_zero_of_integrable`, `integral_eq_zero_of_integrable_cliffordHat` — (ii) implies
  `ψ̂(0) = 0` when `ψ̂` is continuous at `0`, and zero momentum `∫ ψ = 0` for Schwartz `ψ`;
* `exists_not_ae_eq_cliffordSpinWaveletTransform` — the transform is not onto
  `L²(ℝ₊ × ℝᵐ × Spin(m), C_ψ^{−1} a^{−(m+1)} da db ds)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open scoped RealInnerProductSpace ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## Admissibility -/

/-- `[λ λ†]₀ = |λ|²`. -/
theorem cliffordCoordMul_dagger_self_empty (v : V) :
    cliffordCoordMul v (cliffordDagger m v) ∅ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h := cliffordPairingC_self_empty (cliffordDagger m v)
  rwa [cliffordPairingC_apply, cliffordDagger_cliffordDagger, norm_cliffordDagger] at h

theorem cliffordC_one_empty : cliffordC m 1 ∅ = 1 := by
  rw [← euclideanCliffordBasis_empty, cliffordC_basis]
  simp

/-- **The admissibility conditions** of [BS01, §4]: (i) `𝓕ψ 𝓕ψ†` is real valued; (ii)
`|𝓕ψ(u)|²/|u|ᵐ` is integrable. -/
structure CliffordSpinAdmissible (ψ : 𝓢(E, V)) : Prop where
  real : ∀ u, ∃ r : ℝ, cliffordCoordMul (𝓕 ψ u) (cliffordDagger m (𝓕 ψ u)) = (r : ℂ) • cliffordC m 1
  integrable : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m

/-- The real value of `𝓕ψ 𝓕ψ†` is `|𝓕ψ|²`. -/
theorem CliffordSpinAdmissible.mul_dagger {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ) (u : E) :
    cliffordCoordMul (𝓕 ψ u) (cliffordDagger m (𝓕 ψ u)) = ((‖𝓕 ψ u‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := hψ.real u
  have h := congrArg (fun w : V => w ∅) hr
  simp only [cliffordCoordMul_dagger_self_empty, PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty,
    mul_one] at h
  rw [hr, ← h]

variable (m) in
/-- **The admissibility constant** `C_ψ = ∫ |𝓕ψ(u)|²/|u|ᵐ du`. -/
def cliffordSpinAdmissibility (ψ : 𝓢(E, V)) : ℝ := ∫ u : E, ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m

theorem cliffordSpinAdmissibility_nonneg (ψ : 𝓢(E, V)) : 0 ≤ cliffordSpinAdmissibility m ψ :=
  integral_nonneg fun u => by positivity

/-- **`C_ψ` in the source's Fourier transform**: `∫ |𝓕ψ(u)|²/|u|ᵐ du = ∫ |ψ̂(u)|²/|u|ᵐ du`. -/
theorem cliffordSpinAdmissibility_eq_cliffordHat (ψ : 𝓢(E, V)) :
    cliffordSpinAdmissibility m ψ = ∫ u : E, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m := by
  rw [integral_eq_pow_smul_integral_comp_smul volume _ (show (0 : ℝ) < 2 * π by positivity),
    finrank_euclideanSpace_fin, cliffordSpinAdmissibility, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_pow]
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  by_cases hu : ‖u‖ = 0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hu, zero_pow hm.ne']
  · field_simp
    ring

/-! ## The kernel `k(R, a, ξ) = a⁻¹ |𝓕ψ(a R⁻¹ ξ)|²` -/

/-- The kernel `k(R, a, ξ) = a⁻¹ |𝓕ψ(a R⁻¹ ξ)|²`. -/
def cliffordSpinKernel (ψ : 𝓢(E, V)) (R : SpecialOrthogonal m) (a : ℝ) (ξ : E) : ℝ :=
  a⁻¹ * ‖𝓕 ψ (a • (rotationAct R).symm ξ)‖ ^ 2

theorem continuous_fourier_smul_rotationAct_symm (ψ : 𝓢(E, V)) :
    Continuous fun p : (SpecialOrthogonal m × ℝ) × E => 𝓕 ψ (p.1.2 • (rotationAct p.1.1).symm p.2) := by
  have h : Continuous fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.1, p.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 := continuous_rotationAct_symm.comp h
  have h2 := (continuous_snd.comp continuous_fst).smul h1
  exact (𝓕 ψ).continuous.comp h2

theorem measurable_cliffordSpinKernel (ψ : 𝓢(E, V)) :
    Measurable fun p : (SpecialOrthogonal m × ℝ) × E => cliffordSpinKernel ψ p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.2)⁻¹ := (measurable_snd.comp measurable_fst).inv
  have h2 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ‖𝓕 ψ (p.1.2 • (rotationAct p.1.1).symm p.2)‖ ^ 2 :=
    ((continuous_fourier_smul_rotationAct_symm ψ).norm.pow 2).measurable
  exact h1.mul h2

theorem cliffordSpinKernel_nonneg (ψ : 𝓢(E, V)) (R : SpecialOrthogonal m) {a : ℝ} (ha : 0 ≤ a) (ξ : E) :
    0 ≤ cliffordSpinKernel ψ R a ξ :=
  mul_nonneg (inv_nonneg.2 ha) (by positivity)

/-- **A rotation average**: a measure `μ` on `SO(m)` with `∫ ∫₀^∞ h(a R⁻¹ξ) da/a dμ(R) = ∫ h(u)/|u|ᵐ du` for every
`ξ ≠ 0` and measurable `h ≥ 0` (the Haar measure of `SO(m)`, `isRotationAverage_rotationHaar`, or of a subgroup
transitive on the sphere). -/
def IsRotationAverage (μ : Measure (SpecialOrthogonal m)) : Prop :=
  ∀ ⦃h : E → ℝ≥0∞⦄, Measurable h → ∀ ⦃ξ : E⦄, ξ ≠ 0 →
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ)) ∂μ =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ m)⁻¹ * h u

theorem isRotationAverage_rotationHaar (hm : 2 ≤ m) : IsRotationAverage (rotationHaar m) :=
  fun _ hh _ hξ => lintegral_rotationHaar_Ioi hm hh hξ

/-- **The rotation average of the kernel** for a rotation average `μ`: `∫ ∫₀^∞ k(R, a, ξ) da dμ(R) = C_ψ`,
`ξ ≠ 0`, when `|𝓕ψ(u)|²/|u|ᵐ` is integrable. -/
theorem lintegral_cliffordSpinKernel_of {μ : Measure (SpecialOrthogonal m)} (hμ : IsRotationAverage μ)
    {ψ : 𝓢(E, V)} (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ)) ∂μ =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ) := by
  have hmeas : Measurable fun u : E => ENNReal.ofReal (‖𝓕 ψ u‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((𝓕 ψ).continuous.norm.pow 2).measurable
  have h := hμ hmeas hξ
  have hl : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * ENNReal.ofReal (‖𝓕 ψ (a • (rotationAct R).symm ξ)‖ ^ 2) :=
    fun R => setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
      ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt ha))
  simp_rw [hl]
  rw [h, cliffordSpinAdmissibility, ofReal_integral_eq_lintegral_ofReal hψ
    (Filter.Eventually.of_forall fun u => by positivity)]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- **The weighted rotation average** for a rotation average `μ`:
`∫ ∫₀^∞ ∫ k(R, a, ξ) w(ξ) dξ da dμ(R) = C_ψ ∫ w`, `m ≥ 1`. -/
theorem lintegral_cliffordSpinKernel_mul_of (hm : 0 < m) {μ : Measure (SpecialOrthogonal m)} [SFinite μ]
    (hμ : IsRotationAverage μ) {ψ : 𝓢(E, V)} (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * w ξ) ∂μ =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ) * ∫⁻ ξ, w ξ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hk := measurable_cliffordSpinKernel ψ
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordSpinKernel ψ p.1.1 p.1.2 p.2) * w p.2 :=
    (ENNReal.measurable_ofReal.comp hk).mul (hw.comp measurable_snd)
  have h1 : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * w ξ =
      ∫⁻ ξ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * w ξ := fun R =>
    lintegral_lintegral_swap ((hF.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)).aemeasurable)
  simp_rw [h1]
  have hG : Measurable fun q : SpecialOrthogonal m × E =>
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ q.1 a q.2) * w q.2 :=
    (hF.comp ((measurable_fst.comp measurable_fst |>.prodMk measurable_snd) |>.prodMk
      (measurable_snd.comp measurable_fst))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hG.aemeasurable]
  rw [← lintegral_const_mul _ hw]
  refine lintegral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  have h2 : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * w ξ =
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ)) * w ξ := fun R =>
    lintegral_mul_const _ ((ENNReal.measurable_ofReal.comp hk).comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  simp_rw [h2]
  have hM : Measurable fun R : SpecialOrthogonal m => ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) := by
    have h3 : Measurable fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordSpinKernel ψ q.1 q.2 ξ) :=
      (ENNReal.measurable_ofReal.comp hk).comp ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
    exact h3.lintegral_prod_right'
  rw [lintegral_mul_const _ hM, lintegral_cliffordSpinKernel_of hμ hψ hξ]

/-- **The rotation average of the kernel**: `∫_{SO(m)} ∫₀^∞ k(R, a, ξ) da dR = C_ψ`, `ξ ≠ 0`, `m ≥ 2`. -/
theorem lintegral_cliffordSpinKernel (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ) {ξ : E}
    (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordSpinKernel ψ R a ξ)) ∂rotationHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ) :=
  lintegral_cliffordSpinKernel_of (isRotationAverage_rotationHaar hm) hψ.integrable hξ

/-- **The weighted rotation average**: `∫_{SO(m)} ∫₀^∞ ∫ k(R, a, ξ) w(ξ) dξ da dR = C_ψ ∫ w`. -/
theorem lintegral_cliffordSpinKernel_mul (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * w ξ) ∂rotationHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ) * ∫⁻ ξ, w ξ :=
  lintegral_cliffordSpinKernel_mul_of (by omega) (isRotationAverage_rotationHaar hm) hψ.integrable hw

/-! ## Plancherel in `b` -/

theorem rotationAct_spinRotation_eq_spinSandwich (s : Spin) : rotationAct (spinRotation s) = spinSandwich s := rfl

/-- `𝓕ψ_s 𝓕ψ_s† = |𝓕ψ(s̄ · s)|²`. -/
theorem CliffordSpinAdmissible.mul_dagger_rotate {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ) (s : Spin) (ξ : E) :
    cliffordCoordMul (𝓕 (cliffordSpinRotateSchwartz s ψ) ξ) (cliffordDagger m (𝓕 (cliffordSpinRotateSchwartz s ψ) ξ)) =
      ((‖𝓕 ψ ((spinSandwich s).symm ξ)‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  rw [fourier_cliffordSpinRotateSchwartz, cliffordDagger_cliffordSpinConj, cliffordCoordMul_cliffordSpinConj,
    hψ.mul_dagger, map_smul, cliffordSpinConj_one]

theorem cliffordCoordMul_real_smul_one (r : ℝ) (y : V) :
    cliffordCoordMul ((r : ℂ) • cliffordC m 1) y = r • y := by
  rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_one_left, Complex.coe_smul]

/-- **Plancherel in `b`**: for `a > 0` and `s ∈ Spin(m)`,
`a^{−(m+1)} ∫ (T_ψ f(a, b, s))† T_ψ g(a, b, s) db = ∫ k(s, a, ξ) (𝓕f(ξ))† 𝓕g(ξ) dξ`. -/
theorem smul_integral_cliffordPairingC_cliffordSpinWaveletTransform {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (s : Spin) :
    ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s) =
      ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) := by
  have h := integral_cliffordPairingC_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f g ha
  have hr : (cliffordSpinRotateSchwartz s ψ : E → V) = cliffordSpinRotate s ψ := rfl
  rw [hr] at h
  simp only [cliffordSpinWaveletTransform]
  rw [h, smul_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hψ.mul_dagger_rotate, cliffordCoordMul_real_smul_one, ContinuousLinearMap.map_smul_of_tower, smul_smul,
    cliffordSpinKernel, rotationAct_spinRotation_eq_spinSandwich, map_smul]
  congr 1
  rw [pow_succ]
  field_simp

/-- **Plancherel in `b`, the norms**: `a^{−(m+1)} ∫ |T_ψ f(a, b, s)|² db = ∫ k(s, a, ξ) |𝓕f(ξ)|² dξ`. -/
theorem mul_integral_norm_sq_cliffordSpinWaveletTransform {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (s : Spin) :
    (a ^ (m + 1))⁻¹ * ∫ b, ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 =
      ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ * ‖𝓕 f ξ‖ ^ 2 := by
  have h := congrArg (cliffordEmptyCoordL m) (smul_integral_cliffordPairingC_cliffordSpinWaveletTransform hψ f f ha s)
  have hI : Integrable fun ξ => cliffordSpinKernel ψ (spinRotation s) a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 f ξ) := by
    refine (integrable_cliffordPairingC_schwartz (𝓕 f) (𝓕 f)).smul_of_top_right (𝕜 := ℝ)
      (φ := fun ξ => cliffordSpinKernel ψ (spinRotation s) a ξ) ?_
    refine memLp_top_of_bound ?_ (a⁻¹ * (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ)) ^ 2)
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((measurable_cliffordSpinKernel ψ).comp ((measurable_const.prodMk measurable_const).prodMk
        measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (cliffordSpinKernel_nonneg ψ _ ha.le ξ), cliffordSpinKernel]
      gcongr
      exact SchwartzMap.norm_le_seminorm ℝ _ _
  rw [ContinuousLinearMap.map_smul_of_tower, ← (cliffordEmptyCoordL m).integral_comp_comm hI] at h
  have hl : cliffordEmptyCoordL m (∫ b, cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
      (cliffordSpinWaveletTransform ψ f a b s)) = ((∫ b, ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 : ℝ) : ℂ) :=
    (integral_norm_sq_eq_cliffordEmptyCoordL (cliffordSpinRotateSchwartz s ψ) f ha).symm
  rw [hl] at h
  have hr : ∀ ξ, cliffordEmptyCoordL m (cliffordSpinKernel ψ (spinRotation s) a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 f ξ)) =
      ((cliffordSpinKernel ψ (spinRotation s) a ξ * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ => by
    rw [ContinuousLinearMap.map_smul_of_tower, cliffordEmptyCoordL_apply, cliffordPairingC_self_empty, Complex.real_smul,
      Complex.ofReal_mul]
  simp_rw [hr, integral_complex_ofReal] at h
  rw [Complex.real_smul, ← Complex.ofReal_mul] at h
  exact_mod_cast h

/-! ## The triple integral over `SO(m) × (0, ∞) × ℝᵐ` -/

theorem ae_prod_restrict_Ioi_pos (μ : Measure (SpecialOrthogonal m)) [SFinite μ] :
    ∀ᵐ q ∂μ.prod (volume.restrict (Ioi (0 : ℝ))), 0 < q.2 := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict,
    ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
  exact Filter.Eventually.of_forall fun q hq => hq.2

/-- **`k w` is integrable on `SO(m) × (0, ∞) × ℝᵐ`** for a rotation average `μ` and a continuous integrable
`w`, `m ≥ 1`. -/
theorem integrable_cliffordSpinKernel_smul_of (hm : 0 < m) {μ : Measure (SpecialOrthogonal m)} [SFinite μ]
    (hμ : IsRotationAverage μ) {ψ : 𝓢(E, V)} (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] {w : E → F}
    (hwc : Continuous w) (hw : Integrable w) :
    Integrable (fun p : (SpecialOrthogonal m × ℝ) × E => cliffordSpinKernel ψ p.1.1 p.1.2 p.2 • w p.2)
      ((μ.prod (volume.restrict (Ioi 0))).prod volume) := by
  have hk := measurable_cliffordSpinKernel ψ
  have h1 : StronglyMeasurable fun p : (SpecialOrthogonal m × ℝ) × E => cliffordSpinKernel ψ p.1.1 p.1.2 p.2 :=
    hk.stronglyMeasurable
  have h2 : StronglyMeasurable fun p : (SpecialOrthogonal m × ℝ) × E => w p.2 :=
    (hwc.comp continuous_snd).stronglyMeasurable
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordSpinKernel ψ p.1.1 p.1.2 p.2) * ‖w p.2‖ₑ :=
    (ENNReal.measurable_ofReal.comp hk).mul (hwc.comp continuous_snd).eNorm.measurable
  have hpos : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))).prod (volume : Measure E), 0 < p.1.2 :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ.prod (volume.restrict (Ioi (0 : ℝ))))
      (ν := (volume : Measure E))) (ae_prod_restrict_Ioi_pos μ)
  have hae : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))).prod volume,
      ‖cliffordSpinKernel ψ p.1.1 p.1.2 p.2 • w p.2‖ₑ =
        ENNReal.ofReal (cliffordSpinKernel ψ p.1.1 p.1.2 p.2) * ‖w p.2‖ₑ := by
    filter_upwards [hpos] with p hp
    rw [eNorm_smul, Real.eNorm_eq_ofReal (cliffordSpinKernel_nonneg ψ _ hp.le _)]
  have hfin : ∫⁻ p, ‖cliffordSpinKernel ψ p.1.1 p.1.2 p.2 • w p.2‖ₑ
      ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))).prod volume < ∞ := by
    rw [lintegral_congr_ae hae, lintegral_prod _ hF.aemeasurable,
      lintegral_prod _ hF.lintegral_prod_right'.aemeasurable,
      lintegral_cliffordSpinKernel_mul_of hm hμ hψ (hwc.eNorm.measurable)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2
  exact ⟨(h1.smul h2).aestronglyMeasurable, hfin⟩

/-- **The triple integral** for a rotation average `μ`: `∫ ∫₀^∞ ∫ k(R, a, ξ) w(ξ) dξ da dμ(R) = C_ψ ∫ w`, `m ≥ 1`. -/
theorem integral_cliffordSpinKernel_smul_of (hm : 0 < m) {μ : Measure (SpecialOrthogonal m)} [SFinite μ]
    (hμ : IsRotationAverage μ) {ψ : 𝓢(E, V)} (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    {w : E → F} (hwc : Continuous w)
    (hw : Integrable w) :
    ∫ R, (∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel ψ R a ξ • w ξ) ∂μ =
      cliffordSpinAdmissibility m ψ • ∫ ξ, w ξ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hQ := integrable_cliffordSpinKernel_smul_of hm hμ hψ hwc hw
  have h1 := integral_prod (fun q : SpecialOrthogonal m × ℝ =>
    ∫ ξ, cliffordSpinKernel ψ q.1 q.2 ξ • w ξ) hQ.integral_prod_left
  rw [← h1, integral_integral_swap hQ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  rw [integral_smul_const]
  congr 1
  have hk := measurable_cliffordSpinKernel ψ
  have hkm : Measurable fun q : SpecialOrthogonal m × ℝ => cliffordSpinKernel ψ q.1 q.2 ξ :=
    hk.comp (measurable_id.prodMk measurable_const)
  have hnn : ∀ᵐ q ∂μ.prod (volume.restrict (Ioi (0 : ℝ))), 0 ≤ cliffordSpinKernel ψ q.1 q.2 ξ :=
    (ae_prod_restrict_Ioi_pos μ).mono fun q hq => cliffordSpinKernel_nonneg ψ _ hq.le ξ
  rw [integral_eq_lintegral_of_nonneg_ae hnn hkm.aestronglyMeasurable,
    lintegral_prod (fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordSpinKernel ψ q.1 q.2 ξ))
      (ENNReal.measurable_ofReal.comp hkm).aemeasurable, lintegral_cliffordSpinKernel_of hμ hψ hξ,
    ENNReal.toReal_ofReal (cliffordSpinAdmissibility_nonneg ψ)]

variable (m) in
/-- The measure `dR da` on `SO(m) × (0, ∞)`. -/
abbrev rotationScaleMeasure : Measure (SpecialOrthogonal m × ℝ) := (rotationHaar m).prod (volume.restrict (Ioi 0))

theorem ae_rotationScaleMeasure_pos : ∀ᵐ q ∂rotationScaleMeasure m, 0 < q.2 :=
  ae_prod_restrict_Ioi_pos (rotationHaar m)

private theorem continuous_cliffordPairingC_fourier (f g : 𝓢(E, V)) :
    Continuous fun ξ : E => cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) :=
  Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2) (f := fun ξ => (𝓕 f ξ, 𝓕 g ξ))
    continuous_cliffordPairingC ((𝓕 f).continuous.prodMk (𝓕 g).continuous)

/-- **`k (𝓕f)† 𝓕g` is integrable on `SO(m) × (0, ∞) × ℝᵐ`**, `m ≥ 2`. -/
theorem integrable_cliffordSpinKernel_smul (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f g : 𝓢(E, V)) :
    Integrable (fun p : (SpecialOrthogonal m × ℝ) × E =>
      cliffordSpinKernel ψ p.1.1 p.1.2 p.2 • cliffordPairingC m (𝓕 f p.2) (𝓕 g p.2))
      ((rotationScaleMeasure m).prod volume) :=
  integrable_cliffordSpinKernel_smul_of (by omega) (isRotationAverage_rotationHaar hm) hψ.integrable
    (continuous_cliffordPairingC_fourier f g) (integrable_cliffordPairingC_schwartz (𝓕 f) (𝓕 g))

/-- **The triple integral**: `∫_{SO(m)} ∫₀^∞ ∫ k(R, a, ξ) (𝓕f)† 𝓕g dξ da dR = C_ψ ∫ f† g`, `m ≥ 2`. -/
theorem integral_cliffordSpinKernel_smul (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f g : 𝓢(E, V)) :
    ∫ R, (∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel ψ R a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ)) ∂rotationHaar m =
      cliffordSpinAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [integral_cliffordSpinKernel_smul_of (by omega) (isRotationAverage_rotationHaar hm) hψ.integrable
    (continuous_cliffordPairingC_fourier f g) (integrable_cliffordPairingC_schwartz (𝓕 f) (𝓕 g)),
    integral_sesq_fourier_fourier f g (cliffordPairingC m)]

/-! ## The Parseval formula -/

/-- **The Parseval formula**, `a` outside `b`: for `m ≥ 2` and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫₀^∞ (∫ (T_ψ f)† T_ψ g db) da/a^{m+1} ds = C_ψ ∫ f† g`. -/
theorem integral_cliffordSpinWaveletTransform_pairing (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f g : 𝓢(E, V)) :
    ∫ s, (∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s)) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  have h1 : ∀ s : Spin, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m
      (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s) =
        ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) :=
    fun s => setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      smul_integral_cliffordPairingC_cliffordSpinWaveletTransform hψ f g ha s
  simp_rw [h1]
  have hG : AEStronglyMeasurable (fun R : SpecialOrthogonal m =>
      ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel ψ R a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ)) (rotationHaar m) :=
    (integrable_cliffordSpinKernel_smul hm hψ f g).integral_prod_left.aestronglyMeasurable.integral_prod_right'
  rw [integral_spinHaar_comp hG]
  exact integral_cliffordSpinKernel_smul hm hψ f g

/-- `k |𝓕f|²` is integrable in `ξ`, `a > 0`. -/
theorem integrable_cliffordSpinKernel_mul_norm_sq (ψ f : 𝓢(E, V)) (R : SpecialOrthogonal m) {a : ℝ} (ha : 0 < a) :
    Integrable fun ξ => cliffordSpinKernel ψ R a ξ * ‖𝓕 f ξ‖ ^ 2 := by
  have hL : Integrable (fun ξ : E => ‖𝓕 f ξ‖ ^ 2) := ((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero
  refine (hL.const_mul (a⁻¹ * (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ)) ^ 2)).mono' ?_
    (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (((measurable_cliffordSpinKernel ψ).comp ((measurable_const.prodMk measurable_const).prodMk
      measurable_id)).mul ((𝓕 f).continuous.norm.pow 2).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cliffordSpinKernel_nonneg ψ R ha.le ξ) (by positivity)),
      cliffordSpinKernel]
    have hb := SchwartzMap.norm_le_seminorm ℝ (𝓕 ψ) (a • (rotationAct R).symm ξ)
    have ha0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
    gcongr

/-- **The `(a, b)`-norm of the transform for one rotation**:
`∫₀^∞ ∫ a^{−(m+1)} |T_ψ f(a, b, s)|² db da = ∫₀^∞ ∫ k(s, a, ξ) |𝓕f(ξ)|² dξ da`. -/
theorem lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f : 𝓢(E, V)) (s : Spin) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ (spinRotation s) a ξ) *
        ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  have hI : Integrable fun b => (a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 :=
    (integrable_norm_sq_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f ha').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun b => by positivity),
    integral_const_mul, mul_integral_norm_sq_cliffordSpinWaveletTransform hψ f ha' s,
    ofReal_integral_eq_lintegral_ofReal (integrable_cliffordSpinKernel_mul_norm_sq ψ f _ ha')
      (Filter.Eventually.of_forall fun ξ => mul_nonneg (cliffordSpinKernel_nonneg ψ _ ha'.le ξ) (by positivity))]
  exact lintegral_congr fun ξ => ENNReal.ofReal_mul (cliffordSpinKernel_nonneg ψ _ ha'.le ξ)

theorem measurable_lintegral_cliffordSpinKernel_mul (ψ f : 𝓢(E, V)) :
    Measurable fun R : SpecialOrthogonal m => ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ,
      ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) * ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) := by
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordSpinKernel ψ p.1.1 p.1.2 p.2) * ENNReal.ofReal (‖𝓕 f p.2‖ ^ 2) :=
    (ENNReal.measurable_ofReal.comp (measurable_cliffordSpinKernel ψ)).mul
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable |>.comp measurable_snd)
  exact hF.lintegral_prod_right'.lintegral_prod_right'

/-- **The isometry** [BS01, §4]: for `m ≥ 2` and a Schwartz signal,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |T_ψ f(a, b, s)|² da/a^{m+1} db ds = C_ψ ∫ |f|²`. -/
theorem lintegral_norm_sq_cliffordSpinWaveletTransform (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (f : 𝓢(E, V)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) := by
  have h1 : ∀ s : Spin, ∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
      ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) := fun s => by
    have hT := stronglyMeasurable_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f.continuous.measurable
    have hM : Measurable fun p : E × ℝ => ENNReal.ofReal ((p.2 ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f p.2 p.1 s‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const _).inv).mul
        ((hT.measurable.comp measurable_swap).norm.pow_const 2))
    exact lintegral_lintegral_swap hM.aemeasurable
  simp_rw [h1, lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform hψ f]
  rw [lintegral_spinHaar_comp (measurable_lintegral_cliffordSpinKernel_mul ψ f),
    lintegral_cliffordSpinKernel_mul hm hψ (w := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable),
    ← ofReal_integral_eq_lintegral_ofReal (((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun ξ => by positivity), integral_norm_sq_fourier,
    ← ENNReal.ofReal_mul (cliffordSpinAdmissibility_nonneg ψ)]

/-- For almost every rotation the `(a, b)`-norm of the transform is finite. -/
theorem ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdmissible ψ) (f : 𝓢(E, V)) :
    ∀ᵐ s ∂spinHaar m, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) < ∞ := by
  have hN := measurable_lintegral_cliffordSpinKernel_mul ψ f
  have htot : ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) *
      ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2)) ∂rotationHaar m ≠ ∞ := by
    rw [lintegral_cliffordSpinKernel_mul hm hψ (w := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable),
      ← ofReal_integral_eq_lintegral_ofReal (((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun ξ => by positivity)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := ae_lt_top hN htot
  rw [← map_spinRotation_spinHaar] at h
  filter_upwards [ae_of_ae_map measurable_spinRotation.aemeasurable h] with s hs
  rw [lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform hψ f s]
  exact hs

/-- For a rotation with finite `(a, b)`-norm, `a^{−(m+1)} |T_ψ f(·, ·, s)|²` is integrable. -/
theorem integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform {ψ f : 𝓢(E, V)} {s : Spin}
    (h : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) < ∞) :
    Integrable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ *
      ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hT := stronglyMeasurable_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f.continuous.measurable
  have hM : Measurable fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ *
      ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2 :=
    ((measurable_fst.pow_const _).inv).mul (hT.measurable.norm.pow_const 2)
  have hae : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E),
      ‖(p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2‖ₑ =
        ENNReal.ofReal ((p.1 ^ (m + 1))⁻¹ *
          ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2) := by
    filter_upwards [ae_pos_fst] with p hp
    exact Real.eNorm_eq_ofReal (by positivity)
  have hfin : ∫⁻ p, ‖(p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2‖ₑ
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E) < ∞ := by
    rw [lintegral_congr_ae hae, lintegral_prod (fun p : ℝ × E => ENNReal.ofReal ((p.1 ^ (m + 1))⁻¹ *
      ‖cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hM).aemeasurable]
    exact h
  exact ⟨hM.aestronglyMeasurable, hfin⟩

/-- **The Parseval formula in the source's order** [BS01, §4]: for `m ≥ 2` and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b, s))† T_ψ g(a, b, s) da/a^{m+1} db ds = C_ψ ∫ f† g`. -/
theorem integral_integral_cliffordSpinWaveletTransform_pairing (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdmissible ψ) (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s)) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [← integral_cliffordSpinWaveletTransform_pairing hm hψ f g]
  refine integral_congr_ae ?_
  filter_upwards [ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top hm hψ f,
    ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top hm hψ g] with s hsf hsg
  have hF := integrable_smul_cliffordPairingC_of_integrable_norm_sq
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsf)
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsg)
  have h := integral_integral_swap (f := fun (a : ℝ) (b : E) => ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordPairingC m (cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f a b)
      (cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) g a b)) hF
  have hr : (cliffordSpinRotateSchwartz s ψ : E → V) = cliffordSpinRotate s ψ := rfl
  rw [hr] at h
  simp only [cliffordSpinWaveletTransform]
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  rw [integral_smul]

variable (m) in
/-- **The inner product** `[F, G] = C^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} db ds`. -/
def cliffordSpinWaveletBracket (C : ℝ) (F G : ℝ → E → Spin → V) : V :=
  C⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (F a b s) (G a b s)) ∂spinHaar m

/-- **The Parseval formula** `[F_ψ, G_ψ] = ⟨f, g⟩`, `m ≥ 2`, `C_ψ ≠ 0`. -/
theorem cliffordSpinWaveletBracket_eq (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordSpinWaveletBracket, integral_integral_cliffordSpinWaveletTransform_pairing hm hψ f g, smul_smul,
    inv_mul_cancel₀ hC, one_smul]

/-- **The reconstruction formula, weakly** [BS01, §4]: for Schwartz `f`, `g`, `m ≥ 2`, `C_ψ ≠ 0`,
`C_ψ^{−1} ∫∫∫ (∫ g† ψ^{a,b,s}) F_ψ(a, b, s) da/a^{m+1} db ds = ∫ g† f`, the pairing with `g` of
`f = C_ψ^{−1} ∫∫∫ ψ^{a,b,s} F_ψ(a, b, s) da/a^{m+1} db ds`. -/
theorem cliffordSpinWaveletTransform_reconstruction (hm : 2 ≤ m) {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : 𝓢(E, V)) :
    (cliffordSpinAdmissibility m ψ)⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinWaveletFamily ψ a b s x))
          (cliffordSpinWaveletTransform ψ f a b s)) ∂spinHaar m =
      ∫ x, cliffordPairingC m (g x) (f x) := by
  have h : ∀ a b s, ∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinWaveletFamily ψ a b s x) =
      cliffordDagger m (cliffordSpinWaveletTransform ψ g a b s) := fun a b s =>
    (cliffordDagger_cliffordWaveletTransform (cliffordSpinRotate s ψ) g a b).symm
  simp_rw [h]
  exact cliffordSpinWaveletBracket_eq hm hψ hC g f

/-! ## The admissibility conditions in the source's Fourier transform -/

/-- **(i) and (ii) in the source's Fourier transform** `ψ̂(u) = 𝓕ψ(u/2π)` give the admissibility. -/
theorem cliffordSpinAdmissible_of_cliffordHat (ψ : 𝓢(E, V))
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : CliffordSpinAdmissible ψ := by
  refine ⟨fun u => by rw [fourier_eq_cliffordHat]; exact hi _, ?_⟩
  have h := (hii.comp_smul (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((2 * π) ^ m)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_pow]
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  by_cases hu : ‖u‖ = 0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hu, zero_pow hm.ne']
  · field_simp
    ring

/-- `s ψ̂(η) ψ̂(η)† s̄ = |ψ̂(η)|²` under (i). -/
theorem cliffordSpinConj_cliffordHat_mul_dagger {ψ : E → V}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (s : Spin) (η : E) :
    cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ η) (cliffordDagger m (cliffordHat ψ η))) =
      ((‖cliffordHat ψ η‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := hi η
  have h := congrArg (fun w : V => w ∅) hr
  simp only [cliffordCoordMul_dagger_self_empty, PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty, mul_one] at h
  rw [hr, map_smul, cliffordSpinConj_one, ← h]

/-- **The admissibility constant as the rotation average** [BS01, §4], p. 10: for `ξ ≠ 0`, `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ |ψ̂(a s̄ξs)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |ψ̂(rη)|² dσ(η) dr/r = ∫ |ψ̂(u)|²/|u|ᵐ du`. -/
theorem lintegral_cliffordHat_chain (hm : 2 ≤ m) (ψ : 𝓢(E, V)) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2)) ∂spinHaar m =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : E))‖ ^ 2) ∂sphereMeasure m ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : E))‖ ^ 2) ∂sphereMeasure m =
        ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) := by
  have hc : Continuous (cliffordHat ψ) := by
    have : cliffordHat ψ = fun u => 𝓕 ψ ((2 * π)⁻¹ • u) := funext fun u => by
      rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
    rw [this]
    exact (𝓕 ψ).continuous.comp (continuous_const_smul _)
  have hh : Measurable fun u : E => ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (hc.norm.pow 2).measurable
  have hl : ∀ (v : E), ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • v)‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * ENNReal.ofReal (‖cliffordHat ψ (a • v)‖ ^ 2) := fun v =>
    setLIntegral_congr_fun measurableSet_Ioi fun a ha => ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt ha))
  have hlast : ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ m)⁻¹ * ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2) :=
    lintegral_congr fun u => by rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hrot := lintegral_rotationHaar_Ioi hm hh hξ
  have hmid : ∫⁻ u, ENNReal.ofReal (‖u‖ ^ m)⁻¹ * ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : E))‖ ^ 2) ∂sphereMeasure m := by
    rw [lintegral_eq_lintegral_unitSphere_Ioi (F := fun u => ENNReal.ofReal (‖u‖ ^ m)⁻¹ *
      ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2)) (by omega)
      ((ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const m).inv)).mul hh)]
    have hM : Measurable fun p : unitSphere m × ℝ => ENNReal.ofReal (p.2⁻¹ * ‖cliffordHat ψ (p.2 • (p.1 : E))‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.inv.mul
        ((hc.norm.pow 2).measurable.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))))
    have hpt : ∀ ω : unitSphere m, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
        (ENNReal.ofReal (‖r • (ω : E)‖ ^ m)⁻¹ * ENNReal.ofReal (‖cliffordHat ψ (r • (ω : E))‖ ^ 2)) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (ω : E))‖ ^ 2) := fun ω =>
      setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
        have hr0 : 0 < r := hr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_unitSphere_iff.1 ω.2, mul_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
        field_simp
    simp_rw [hpt]
    exact lintegral_lintegral_swap (μ := sphereMeasure m) (ν := volume.restrict (Ioi 0))
      (f := fun η r => ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : E))‖ ^ 2)) hM.aemeasurable
  have hF : Measurable fun R : SpecialOrthogonal m => ∫⁻ a in Ioi (0 : ℝ),
      ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (rotationAct R).symm ξ)‖ ^ 2) := by
    have h0 : Continuous fun q : SpecialOrthogonal m × ℝ => (q.1, ξ) := continuous_fst.prodMk continuous_const
    have h1 := continuous_rotationAct_symm.comp h0
    have h2 := continuous_snd.smul h1
    have h3 : Measurable fun q : SpecialOrthogonal m × ℝ =>
        ENNReal.ofReal (q.2⁻¹ * ‖cliffordHat ψ (q.2 • (rotationAct q.1).symm ξ)‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.inv.mul ((hc.comp h2).norm.pow 2).measurable)
    exact h3.lintegral_prod_right'
  refine ⟨?_, hmid.symm.trans hlast.symm⟩
  calc ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2))
        ∂spinHaar m
      = ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ *
          ‖cliffordHat ψ (a • (rotationAct (spinRotation s)).symm ξ)‖ ^ 2)) ∂spinHaar m := rfl
    _ = ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (rotationAct R).symm ξ)‖ ^ 2))
          ∂rotationHaar m := lintegral_spinHaar_comp hF
    _ = _ := by simp_rw [hl]; exact hrot.trans hmid

/-! ## Zero momentum -/

/-- For `ψ` whose Fourier transform is continuous at the origin, `∫ |ψ̂(u)|²/|u|ᵐ du < ∞` forces
`ψ̂(0) = 0`, `m ≥ 1`. -/
theorem cliffordHat_zero_eq_zero_of_integrable (hm : 0 < m) {ψ : E → V} (hc : ContinuousAt (cliffordHat ψ) 0)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : cliffordHat ψ 0 = 0 := by
  by_contra hv
  set c : ℝ := ‖cliffordHat ψ 0‖ / 2
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc c hc0
  have hcdef : c = ‖cliffordHat ψ 0‖ / 2 := rfl
  have hlow : ∀ u : E, ‖u‖ < δ → c ≤ ‖cliffordHat ψ u‖ := fun u hu => by
    have h1 := hball (show dist u 0 < δ by rwa [dist_zero_right])
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (cliffordHat ψ 0) (cliffordHat ψ u)
    rw [norm_sub_rev] at h1
    linarith
  have hlt := hii.lintegral_lt_top
  have hinv : ∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal r⁻¹ = ∞ := by
    by_contra hfin
    have hI : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 δ) := by
      refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo fun r hr =>
        Real.eNorm_eq_ofReal (inv_nonneg.2 (le_of_lt hr.1))]
      exact lt_top_iff_ne_top.2 hfin
    have h3 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 hI
    rw [intervalIntegrable_inv_iff] at h3
    rcases h3 with h3 | h3
    · exact hδ.ne h3
    · exact h3 (Set.left_mem_uIcc)
  set G : E → ℝ≥0∞ := (Metric.ball (0 : E) δ).indicator fun u => ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖u‖ ^ m)⁻¹
  have hG : Measurable G := (Measurable.const_mul (ENNReal.measurable_ofReal.comp
    ((measurable_norm.pow_const m).inv)) _).indicator measurableSet_ball
  have hle : ∫⁻ u, G u ≤ ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) := by
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Metric.ball (0 : E) δ
    · rw [show G u = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖u‖ ^ m)⁻¹ from indicator_of_mem hu _,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      have := hlow u (by rwa [Metric.mem_ball, dist_zero_right] at hu)
      gcongr
    · rw [show G u = 0 from indicator_of_notMem hu _]; exact bot_le
  have htop : ∫⁻ u, G u = ∞ := by
    rw [lintegral_eq_lintegral_unitSphere_Ioi hm hG]
    have hω : ∀ ω : unitSphere m, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * G (r • (ω : E)) = ∞ := fun ω => by
      refine eq_top_iff.2 (le_trans ?_ (lintegral_mono_set (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) δ ⊆ Ioi 0)))
      rw [← ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hc0 2)).ne', ← hinv,
        ← lintegral_const_mul' (ENNReal.ofReal (c ^ 2)) (fun r : ℝ => ENNReal.ofReal r⁻¹) ENNReal.ofReal_ne_top]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).le
      have hr0 : 0 < r := hr.1
      have hrb : r • (ω : E) ∈ Metric.ball (0 : E) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
          mem_unitSphere_iff.1 ω.2, mul_one]
        exact hr.2
      rw [show G (r • (ω : E)) = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖r • (ω : E)‖ ^ m)⁻¹ from
        indicator_of_mem hrb _, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_unitSphere_iff.1 ω.2, mul_one]
      have hpow : r ^ (m - 1) * (r ^ m)⁻¹ = r⁻¹ := by
        rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
        field_simp
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← hpow]
      ring_nf
    simp_rw [hω]
    rw [lintegral_const, ENNReal.top_mul (sphereMeasure_univ_ne_zero hm)]
  exact absurd (lt_of_le_of_lt (htop ▸ hle) hlt) (lt_irrefl _)

/-- The Fourier transform of a Schwartz function is continuous. -/
theorem continuous_cliffordHat (ψ : 𝓢(E, V)) : Continuous (cliffordHat ψ) := by
  have : cliffordHat ψ = fun u => 𝓕 ψ ((2 * π)⁻¹ • u) := funext fun u => by
    rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [this]
  exact (𝓕 ψ).continuous.comp (continuous_const_smul _)

/-- **(ii) implies zero momentum** [BS01, §4], p. 11: for `m ≥ 1`, if `|ψ̂(u)|²/|u|ᵐ` is integrable then
`ψ̂(0) = ∫ ψ = 0`. -/
theorem integral_eq_zero_of_integrable_cliffordHat (hm : 0 < m) (ψ : 𝓢(E, V))
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : ∫ x, ψ x = 0 := by
  have h0 : cliffordHat ψ 0 = ∫ x, ψ x := by
    simp only [cliffordHat, inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul]
  rw [← h0]
  exact cliffordHat_zero_eq_zero_of_integrable hm (continuous_cliffordHat ψ).continuousAt hii

/-! ## The transform is not onto -/

/-- **The transform is not onto** `L²(ℝ₊ × ℝᵐ × Spin(m), C^{−1} a^{−(m+1)} da db ds)`, `C > 0`, `m ≥ 1`:
the indicator of `[1, 2] × B̄(0, 1) × Spin(m)` is not, almost everywhere, the transform of any signal of
`L²(ℝᵐ; ℂ_m)`. -/
theorem exists_not_ae_eq_cliffordSpinWaveletTransform (hm : 0 < m) (ψ : 𝓢(E, V)) {C : ℝ} (hC : 0 < C) :
    ∃ G : Lp V 2 ((cliffordWaveletMeasure m C).prod (spinHaar m)), ∀ f : Lp V 2 (volume : Measure E),
      ¬ (fun p : (ℝ × E) × Spin => cliffordSpinWaveletTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
        (spinHaar m)] G := by
  set S : Set (ℝ × E) := Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 1
  have hSm : MeasurableSet (S ×ˢ (univ : Set Spin)) :=
    (measurableSet_Icc.prod measurableSet_closedBall).prod MeasurableSet.univ
  have hfin : (cliffordWaveletMeasure m C).prod (spinHaar m) (S ×ˢ (univ : Set Spin)) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (cliffordWaveletMeasure_Icc_prod_closedBall_lt_top C).ne (measure_ne_top _ _)
  refine ⟨indicatorConstLp 2 hSm hfin (cliffordUnit ∅), fun f hf => ?_⟩
  have h1 : (fun p : (ℝ × E) × Spin => cliffordSpinWaveletTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
      (spinHaar m)] (S ×ˢ (univ : Set Spin)).indicator fun _ => cliffordUnit ∅ :=
    hf.trans (indicatorConstLp_coeFn (p := 2) (hs := hSm) (hμs := hfin) (c := cliffordUnit ∅))
  have h2 := QuasiMeasurePreserving.ae (Measure.measurePreserving_swap (μ := spinHaar m)
    (ν := cliffordWaveletMeasure m C)).quasiMeasurePreserving h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have : (ae (spinHaar m)).NeBot := ae_neBot.2 (spinHaar_ne_zero hm)
  obtain ⟨s, hs⟩ := h3.exists
  refine not_ae_eq_indicator_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) hC f ?_
  filter_upwards [hs] with p hp
  simp only [Prod.swap_prod_mk] at hp
  rw [show cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f p.1 p.2 =
    cliffordSpinWaveletTransform ψ f p.1 p.2 s from rfl, hp]
  by_cases hpS : p ∈ S
  · rw [indicator_of_mem (mk_mem_prod hpS (mem_univ s)), indicator_of_mem hpS]
  · rw [indicator_of_notMem (fun h => hpS (mem_prod.1 h).1), indicator_of_notMem hpS]

end CliffordAnalysis
