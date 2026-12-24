/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.UnitaryHaar
public import CliffordAnalysis.Transform.CliffordWaveletRotationParseval
public import ClassicalAnalysis.Fourier.OperatorMultiplierL2

/-!
# The Clifford wavelet transform with rotations in `Ũ(n)`, for scalar signals

[BDeSDeSS09, §§6–7]: the kernels `ψ^{a,B,s}(X) = a^{−n} s ψ(s̄ (X − B) s/a) s̄` with `s ∈ Ũ(n)` and the
transform `T[g](a, B, s) = ∫ (ψ^{a,B,s})† g` (`cliffordSpinWaveletTransform` of
`Transform/CliffordWaveletRotation.lean`, `m = 2n`), the inner product of the transforms
`∫_{Ũ(n)} ∫_{ℝ^{2n}} ∫₀^∞ (G₁, G₂) da/a^{2n+1} dB ds` with the Hermitean inner product `(λ, μ) = [λ†μ]₀` and `ds`
the Haar measure `unitarySpinHaar n` of `Ũ(n)` (`Hermitian/UnitaryHaar.lean`). The mother wavelet need not be
`Ũ(n)`-invariant and `𝓕ψ (𝓕ψ)†` need not be scalar: for **scalar-valued signals** (`IsScalarSignal`) only the
scalar part `[𝓕ψ (𝓕ψ)†]₀ = |𝓕ψ|²` enters, and the rotation average over `U(n)` turns
`∫_{U(n)} ∫₀^∞ |𝓕ψ(a R⁻¹ξ)|² da/a dR` into `C_ψ = ∫ |𝓕ψ(u)|²/|u|^{2n} du` (`cliffordSpinAdmissibility`):

* `IsScalarSignal.fourier` — the Fourier transform of a scalar signal is scalar;
* `smul_integral_scalar_cliffordSpinWaveletTransform` — Plancherel in `B` for the scalar part;
* `integral_scalar_cliffordSpinWaveletTransform_pairing`,
  `integral_integral_scalar_cliffordSpinWaveletTransform_pairing` — **the Parseval formula**
  `∫_{Ũ(n)} ∫ ∫₀^∞ (T f, T g) da/a^{2n+1} dB ds = C_ψ ∫ (f, g)`, in both orders;
* `lintegral_norm_sq_scalar_cliffordSpinWaveletTransform` — **the isometry**;
* `scalar_cliffordSpinWaveletTransform_reconstruction` — **the reconstruction formula**, weakly.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open scoped RealInnerProductSpace ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)
local notation "Spin" => spinGroup (euclideanQuadraticForm (n + n))

/-- **The Haar measure of `U(n)` is a rotation average**, `n ≥ 1`. -/
theorem isRotationAverage_unitaryHaar (hn : 0 < n) : IsRotationAverage (unitaryHaar n) :=
  fun _ hh _ hξ => lintegral_unitaryHaar_Ioi hn hh hξ

/-! ## Scalar signals -/

variable (n) in
/-- The scalar part `λ ↦ [λ]₀ 1` on `ℂ_{2n}`. -/
private def cliffordScalarProj : V →L[ℂ] V := (cliffordEmptyCoordL (n + n)).smulRight (cliffordC (n + n) 1)

/-- **A scalar-valued signal**: `f(x) = [f(x)]₀`. -/
def IsScalarSignal (f : 𝓢(E, V)) : Prop := ∀ x, f x = f x ∅ • cliffordC (n + n) 1

/-- The Fourier transform of a scalar signal is scalar. -/
theorem IsScalarSignal.fourier {f : 𝓢(E, V)} (hf : IsScalarSignal f) (ξ : E) :
    𝓕 f ξ = 𝓕 f ξ ∅ • cliffordC (n + n) 1 := by
  have h := fourier_postcompCLM (cliffordScalarProj n) f ξ
  rwa [show f.postcompCLM (cliffordScalarProj n) = f from SchwartzMap.ext fun x => (hf x).symm] at h

/-- `[(x 1)† M (y 1)]₀ = x̄ y [M]₀`. -/
private theorem cliffordPairingC_scalar_empty (x y : ℂ) (M : V) :
    cliffordPairingC (n + n) (x • cliffordC (n + n) 1) (cliffordCoordMul M (y • cliffordC (n + n) 1)) ∅ =
      starRingEnd ℂ x * y * M ∅ := by
  rw [cliffordPairingC_apply, cliffordDagger_smul, cliffordDagger_cliffordC, cliffordConj_one,
    cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC_one_right]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- `[(𝓕f)† 𝓕g]₀ = \overline{[𝓕f]₀} [𝓕g]₀` for scalar signals. -/
private theorem cliffordPairingC_fourier_empty {f g : 𝓢(E, V)} (hf : IsScalarSignal f) (hg : IsScalarSignal g)
    (ξ : E) : cliffordPairingC (n + n) (𝓕 f ξ) (𝓕 g ξ) ∅ = starRingEnd ℂ (𝓕 f ξ ∅) * 𝓕 g ξ ∅ := by
  have h := cliffordPairingC_scalar_empty (𝓕 f ξ ∅) (𝓕 g ξ ∅) (cliffordC (n + n) 1)
  rw [cliffordCoordMul_cliffordC_one_left, cliffordC_one_empty, mul_one, ← hf.fourier, ← hg.fourier] at h
  exact h

/-! ## Plancherel in `B` -/

/-- **Plancherel in `B`, the scalar part, for scalar signals**: for `a > 0` and `s ∈ Spin(2n)`,
`a^{−(2n+1)} ∫ [(T_ψ f(a, B, s))† T_ψ g(a, B, s)]₀ dB = ∫ k(s, a, ξ) [(𝓕f(ξ))† 𝓕g(ξ)]₀ dξ`,
`k(R, a, ξ) = a⁻¹ |𝓕ψ(a R⁻¹ ξ)|²`, for any Schwartz `ψ`. -/
theorem smul_integral_scalar_cliffordSpinWaveletTransform (ψ : 𝓢(E, V)) {f g : 𝓢(E, V)}
    (hf : IsScalarSignal f) (hg : IsScalarSignal g) {a : ℝ} (ha : 0 < a) (s : Spin) :
    ((a ^ (n + n + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC (n + n) (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s) ∅ =
      ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ • cliffordPairingC (n + n) (𝓕 f ξ) (𝓕 g ξ) ∅ := by
  set φ := cliffordSpinRotateSchwartz s ψ
  have hr : (φ : E → V) = cliffordSpinRotate s ψ := rfl
  have hT : ∀ (h : 𝓢(E, V)) (b : E), cliffordSpinWaveletTransform ψ h a b s = cliffordWaveletTransform φ h a b :=
    fun h b => by rw [hr]; rfl
  simp_rw [hT]
  have hb := integrable_cliffordPairingC_cliffordWaveletTransform φ f g ha
  have hI : Integrable fun ξ => cliffordWaveletScaleIntegrand φ f g a ξ := by
    refine ((𝓕 f).integrable.norm.mul_const ((2 ^ (n + n)) ^ 3 * SchwartzMap.seminorm ℝ 0 0 (𝓕 g) *
      (a⁻¹ * (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (((continuous_cliffordWaveletScaleIntegrand_mul φ f g).comp
        (continuous_const.prodMk continuous_id)).const_smul a⁻¹).aestronglyMeasurable
    · refine (norm_cliffordWaveletScaleIntegrand_le φ f g ha ξ).trans ?_
      have h1 := SchwartzMap.norm_le_seminorm ℝ (𝓕 g) ξ
      have h2 := SchwartzMap.norm_le_seminorm ℝ (𝓕 φ) (a • ξ)
      have ha' : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
      calc (2 ^ (n + n)) ^ 3 * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ * (a⁻¹ * ‖𝓕 φ (a • ξ)‖ ^ 2)
          ≤ (2 ^ (n + n)) ^ 3 * ‖𝓕 f ξ‖ * SchwartzMap.seminorm ℝ 0 0 (𝓕 g) *
            (a⁻¹ * (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2) := by gcongr
        _ = _ := by ring
  have hL : ∀ v : V, v ∅ = cliffordEmptyCoordL (n + n) v := fun v => rfl
  simp_rw [hL]
  rw [(cliffordEmptyCoordL (n + n)).integral_comp_comm hb, ← ContinuousLinearMap.map_smul_of_tower,
    smul_integral_cliffordPairingC_eq_integral_scaleIntegrand φ f g ha,
    ← (cliffordEmptyCoordL (n + n)).integral_comp_comm hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← hL, ← hL, cliffordWaveletScaleIntegrand, PiLp.smul_apply, hf.fourier ξ, hg.fourier ξ,
    cliffordPairingC_scalar_empty, cliffordCoordMul_dagger_self_empty, ← hf.fourier ξ, ← hg.fourier ξ,
    cliffordPairingC_fourier_empty hf hg, cliffordSpinKernel, fourier_cliffordSpinRotateSchwartz,
    norm_cliffordSpinConj, ← rotationAct_spinRotation_eq_spinSandwich, map_smul, Complex.real_smul,
    Complex.real_smul]
  push_cast
  ring

/-! ## The Parseval formula -/

private theorem continuous_scalar_pairing_fourier (f g : 𝓢(E, V)) :
    Continuous fun ξ : E => cliffordPairingC (n + n) (𝓕 f ξ) (𝓕 g ξ) ∅ :=
  (cliffordEmptyCoordL (n + n)).continuous.comp (Continuous.comp (g := fun p : V × V => cliffordPairingC (n + n) p.1 p.2)
    (f := fun ξ => (𝓕 f ξ, 𝓕 g ξ)) continuous_cliffordPairingC ((𝓕 f).continuous.prodMk (𝓕 g).continuous))

private theorem integrable_scalar_pairing (f g : 𝓢(E, V)) :
    Integrable fun ξ : E => cliffordPairingC (n + n) (f ξ) (g ξ) ∅ :=
  (cliffordEmptyCoordL (n + n)).integrable_comp (integrable_cliffordPairingC_schwartz f g)

/-- Plancherel for the scalar part, `∫ [(𝓕f)† 𝓕g]₀ = ∫ [f† g]₀`. -/
private theorem integral_scalar_pairing_fourier (f g : 𝓢(E, V)) :
    ∫ ξ, cliffordPairingC (n + n) (𝓕 f ξ) (𝓕 g ξ) ∅ = ∫ x, cliffordPairingC (n + n) (f x) (g x) ∅ := by
  have h1 := (cliffordEmptyCoordL (n + n)).integral_comp_comm (integrable_cliffordPairingC_schwartz (𝓕 f) (𝓕 g))
  have h2 := (cliffordEmptyCoordL (n + n)).integral_comp_comm (integrable_cliffordPairingC_schwartz f g)
  simp only [cliffordEmptyCoordL_apply] at h1 h2
  rw [h1, h2, integral_sesq_fourier_fourier f g (cliffordPairingC (n + n))]

/-- **The Parseval formula for scalar signals**, `a` outside `B`: for `n ≥ 1`, a Schwartz `ψ` with
`|𝓕ψ(u)|²/|u|^{2n}` integrable and scalar Schwartz signals `f`, `g`,
`∫_{Ũ(n)} ∫₀^∞ (∫ (T_ψ f, T_ψ g) dB) da/a^{2n+1} ds = C_ψ ∫ (f, g)`. -/
theorem integral_scalar_cliffordSpinWaveletTransform_pairing (hn : 0 < n) {ψ : 𝓢(E, V)}
    (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) {f g : 𝓢(E, V)} (hf : IsScalarSignal f)
    (hg : IsScalarSignal g) :
    ∫ s, (∫ a in Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) • ∫ b,
        cliffordPairingC (n + n) (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s) ∅)
        ∂unitarySpinHaar n =
      cliffordSpinAdmissibility (n + n) ψ • ∫ x, cliffordPairingC (n + n) (f x) (g x) ∅ := by
  have h1 : ∀ s : Spin, ∫ a in Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC (n + n)
      (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s) ∅ =
        ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ •
          cliffordPairingC (n + n) (𝓕 f ξ) (𝓕 g ξ) ∅ :=
    fun s => setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      smul_integral_scalar_cliffordSpinWaveletTransform ψ hf hg ha s
  simp_rw [h1]
  have hμ := isRotationAverage_unitaryHaar hn
  have hQ := integrable_cliffordSpinKernel_smul_of (by omega) hμ hψ (continuous_scalar_pairing_fourier f g)
    (integrable_scalar_pairing (𝓕 f) (𝓕 g))
  rw [integral_unitarySpinHaar_comp hQ.integral_prod_left.aestronglyMeasurable.integral_prod_right',
    integral_cliffordSpinKernel_smul_of (by omega) hμ hψ (continuous_scalar_pairing_fourier f g)
      (integrable_scalar_pairing (𝓕 f) (𝓕 g)), integral_scalar_pairing_fourier]

/-- `a^{−(2n+1)} ∫ |T_ψ f|² dB = ∫ k |𝓕f|² dξ` for a scalar signal. -/
private theorem mul_integral_norm_sq_scalar (ψ : 𝓢(E, V)) {f : 𝓢(E, V)} (hf : IsScalarSignal f) {a : ℝ}
    (ha : 0 < a) (s : Spin) :
    (a ^ (n + n + 1))⁻¹ * ∫ b, ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 =
      ∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ * ‖𝓕 f ξ‖ ^ 2 := by
  have h := smul_integral_scalar_cliffordSpinWaveletTransform ψ hf hf ha s
  simp only [cliffordPairingC_self_empty, integral_complex_ofReal, Complex.real_smul] at h
  have h2 : ∫ ξ, ((cliffordSpinKernel ψ (spinRotation s) a ξ : ℂ) * ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ ξ, cliffordSpinKernel ψ (spinRotation s) a ξ * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  rw [h2] at h
  exact_mod_cast h

/-- The `(a, B)`-norm of the transform for one rotation, scalar signals. -/
private theorem lintegral_lintegral_norm_sq_scalar (ψ : 𝓢(E, V)) {f : 𝓢(E, V)} (hf : IsScalarSignal f) (s : Spin) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ (spinRotation s) a ξ) *
        ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  have hI : Integrable fun b => (a ^ (n + n + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 :=
    (integrable_norm_sq_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f ha').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun b => by positivity),
    integral_const_mul, mul_integral_norm_sq_scalar ψ hf ha' s,
    ofReal_integral_eq_lintegral_ofReal (integrable_cliffordSpinKernel_mul_norm_sq ψ f _ ha')
      (Filter.Eventually.of_forall fun ξ => mul_nonneg (cliffordSpinKernel_nonneg ψ _ ha'.le ξ) (by positivity))]
  exact lintegral_congr fun ξ => ENNReal.ofReal_mul (cliffordSpinKernel_nonneg ψ _ ha'.le ξ)

/-- **The isometry for scalar signals**: for `n ≥ 1`,
`∫_{Ũ(n)} ∫ ∫₀^∞ |T_ψ f(a, B, s)|² da/a^{2n+1} dB ds = C_ψ ∫ |f|²`. -/
theorem lintegral_norm_sq_scalar_cliffordSpinWaveletTransform (hn : 0 < n) {ψ : 𝓢(E, V)}
    (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) {f : 𝓢(E, V)} (hf : IsScalarSignal f) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) ψ * ∫ x, ‖f x‖ ^ 2) := by
  have h1 : ∀ s : Spin, ∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
      ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal
        ((a ^ (n + n + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) := fun s => by
    have hT := stronglyMeasurable_cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f.continuous.measurable
    have hM : Measurable fun p : E × ℝ => ENNReal.ofReal ((p.2 ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f p.2 p.1 s‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const _).inv).mul
        ((hT.measurable.comp measurable_swap).norm.pow_const 2))
    exact lintegral_lintegral_swap hM.aemeasurable
  simp_rw [h1, lintegral_lintegral_norm_sq_scalar ψ hf]
  rw [lintegral_unitarySpinHaar_comp (measurable_lintegral_cliffordSpinKernel_mul ψ f),
    lintegral_cliffordSpinKernel_mul_of (by omega) (isRotationAverage_unitaryHaar hn) hψ
      (w := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable),
    ← ofReal_integral_eq_lintegral_ofReal (((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun ξ => by positivity), integral_norm_sq_fourier,
    ← ENNReal.ofReal_mul (cliffordSpinAdmissibility_nonneg ψ)]

/-- For almost every `s ∈ Ũ(n)` the `(a, B)`-norm of the transform of a scalar signal is finite. -/
private theorem ae_lintegral_norm_sq_scalar_lt_top (hn : 0 < n) {ψ : 𝓢(E, V)}
    (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) {f : 𝓢(E, V)} (hf : IsScalarSignal f) :
    ∀ᵐ s ∂unitarySpinHaar n, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) < ∞ := by
  have hN := measurable_lintegral_cliffordSpinKernel_mul ψ f
  have htot : ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel ψ R a ξ) *
      ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2)) ∂unitaryHaar n ≠ ∞ := by
    rw [lintegral_cliffordSpinKernel_mul_of (by omega) (isRotationAverage_unitaryHaar hn) hψ
      (w := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable),
      ← ofReal_integral_eq_lintegral_ofReal (((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun ξ => by positivity)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := ae_lt_top hN htot
  rw [← map_spinRotation_unitarySpinHaar] at h
  filter_upwards [ae_of_ae_map measurable_spinRotation.aemeasurable h] with s hs
  rw [lintegral_lintegral_norm_sq_scalar ψ hf s]
  exact hs

/-- **The Parseval formula for scalar signals in the source's order**: for `n ≥ 1`,
`∫_{Ũ(n)} ∫_{ℝ^{2n}} ∫₀^∞ (T_ψ f(a, B, s), T_ψ g(a, B, s)) da/a^{2n+1} dB ds = C_ψ ∫ (f, g)`,
`(λ, μ) = [λ†μ]₀`. -/
theorem integral_integral_scalar_cliffordSpinWaveletTransform_pairing (hn : 0 < n) {ψ : 𝓢(E, V)}
    (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) {f g : 𝓢(E, V)} (hf : IsScalarSignal f)
    (hg : IsScalarSignal g) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) •
        cliffordPairingC (n + n) (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s) ∅)
        ∂unitarySpinHaar n =
      cliffordSpinAdmissibility (n + n) ψ • ∫ x, cliffordPairingC (n + n) (f x) (g x) ∅ := by
  rw [← integral_scalar_cliffordSpinWaveletTransform_pairing hn hψ hf hg]
  refine integral_congr_ae ?_
  filter_upwards [ae_lintegral_norm_sq_scalar_lt_top hn hψ hf, ae_lintegral_norm_sq_scalar_lt_top hn hψ hg]
    with s hsf hsg
  have hF := integrable_smul_cliffordPairingC_of_integrable_norm_sq
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsf)
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsg)
  have hF' := (cliffordEmptyCoordL (n + n)).integrable_comp hF
  have h := integral_integral_swap (f := fun (a : ℝ) (b : E) => cliffordEmptyCoordL (n + n)
    (((a ^ (n + n + 1))⁻¹ : ℝ) • cliffordPairingC (n + n) (cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) f a b)
      (cliffordWaveletTransform (cliffordSpinRotateSchwartz s ψ) g a b))) hF'
  have hr : (cliffordSpinRotateSchwartz s ψ : E → V) = cliffordSpinRotate s ψ := rfl
  rw [hr] at h
  simp only [ContinuousLinearMap.map_smul_of_tower, cliffordEmptyCoordL_apply] at h
  simp only [cliffordSpinWaveletTransform]
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  rw [integral_smul]

/-- **The reconstruction formula for scalar signals, weakly**: for scalar Schwartz `f`, `g`, `n ≥ 1` and
`C_ψ ≠ 0`, `C_ψ^{−1} ∫_{Ũ(n)} ∫ ∫₀^∞ [(∫ g† ψ^{a,B,s}) T_ψ f(a, B, s)]₀ da/a^{2n+1} dB ds = ∫ [g† f]₀`, the pairing
with `g` of `f = C_ψ^{−1} ∫∫∫ ψ^{a,B,s} T_ψ f(a, B, s) da/a^{2n+1} dB ds`. -/
theorem scalar_cliffordSpinWaveletTransform_reconstruction (hn : 0 < n) {ψ : 𝓢(E, V)}
    (hψ : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) (hC : cliffordSpinAdmissibility (n + n) ψ ≠ 0)
    {f g : 𝓢(E, V)} (hf : IsScalarSignal f) (hg : IsScalarSignal g) :
    (cliffordSpinAdmissibility (n + n) ψ)⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger (n + n) (g x)) (cliffordSpinWaveletFamily ψ a b s x))
          (cliffordSpinWaveletTransform ψ f a b s) ∅) ∂unitarySpinHaar n =
      ∫ x, cliffordPairingC (n + n) (g x) (f x) ∅ := by
  have h : ∀ a b s, ∫ x, cliffordCoordMul (cliffordDagger (n + n) (g x)) (cliffordSpinWaveletFamily ψ a b s x) =
      cliffordDagger (n + n) (cliffordSpinWaveletTransform ψ g a b s) := fun a b s =>
    (cliffordDagger_cliffordWaveletTransform (cliffordSpinRotate s ψ) g a b).symm
  simp_rw [h, ← cliffordPairingC_apply]
  rw [integral_integral_scalar_cliffordSpinWaveletTransform_pairing hn hψ hg hf, smul_smul, inv_mul_cancel₀ hC,
    one_smul]

end CliffordAnalysis
