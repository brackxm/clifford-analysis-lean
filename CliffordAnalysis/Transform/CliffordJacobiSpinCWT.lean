/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordJacobiCWT

/-!
# The generalized Clifford–Jacobi continuous wavelet transform

[BDeSS06d, §6.3] (preprint, pp. 36–39): for `P_k` homogeneous of degree `k` and monogenic, `0 < t < (−2β − m − k)/2`,
`m ≥ 2`, the Fourier transform of the generalized Clifford–Jacobi wavelet `ψ = ψ_{t,β,k}` (Lemma 6.1) is
`ψ̂(u) = (φ⁺(|u|) P⁺ + φ⁻(|u|) P⁻) P_k(u/|u|)` with the axial symbols

`φ^σ(r) = (−i)^{t+k} (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) r^{−m/2−β−t} (−σir)^t (K_ν(r) − σK_{ν+1}(r))`,
`ν = m/2 + β + t + k`

(`jacobiSpinHatSymbol`, `cliffordHat_cliffordJacobiWavelet_axial`).  Axial functions are rotation covariant,
`s (pP⁺ + qP⁻)(s̄ξs) s̄ = (pP⁺ + qP⁻)(ξ)`, so the rotated symbol is `(φ⁺P⁺ + φ⁻P⁻)(aξ) s P_k(s̄ηs) s̄`, `η = ξ/|ξ|`
(`cliffordSpinConj_cliffordHat_cliffordJacobiWavelet`), and against `P^σ f̂` only `φ^σ` survives.  The "half"
transforms with rotations

`F^σ(a, b, s) = ⟨ψ^{a,b,s}, f^σ⟩ = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s ψ̂(a s̄ξs) s̄)† P^σ(ξ) f̂(ξ) dξ`

(`jacobiSpinHalfCWT`, (25), `cliffordSpinWaveletTransform_hardyPart`) are, for each `s`, radial-kernel transforms
(`jacobiSpinHalfCWT_eq_radialKernelTransform`).  When `P_k P̄_k` is scalar, the Plancherel identity in `(a, b)` and the
`Spin(m)`-average of `|P_k(s̄ηs)|²` give the Parseval formulas
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F^σ† G^σ da/a^{m+1} dV(b) ds = C^σ ⟨f^σ, g^σ⟩` with

`C^± = (2π)^m (c₁ ∓ ic₂) = (2π)^m (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−2β−m−1}(K_ν² + K_{ν+1}² ∓ 2K_νK_{ν+1}) dr
∫_{S^{m−1}} |P_k(η)|² dS(η)`

(`integral_integral_integral_jacobiSpinHalfCWT_pairing`, `jacobiSpinAdmissibility_eq`, `jacobiSpinAdmissibility_eq_c`,
`integral_spinHaar_cliffordHat_mul_dagger_cliffordJacobiWavelet`), exactly as printed for the Haar measure
`spinHaar` of `Spin(m)`, whose total mass is the area `A_m` of `S^{m−1}`: this normalization is the one in which the
preprint's step `∫_{Spin(m)} F(s̄ωs) ds = ∫_{S^{m−1}} F(η) dS(η)` holds (`integral_spinHaar_norm_sq_realize`).
The complete transform is `T = F⁺ + F⁻` (`cliffordSpinWaveletTransform_eq_jacobiSpinHalfCWT_add`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis Metric
open scoped RealInnerProductSpace ContDiff
open SchwartzMap

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## The axial form of `ψ̂_{t,β,k}` -/

variable (m) in
/-- **The axial symbols of `ψ̂_{t,β,k}`** [BDeSS06d, Lemma 6.1] (preprint, p. 33):
`φ^σ(r) = (−i)^{t+k} (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) r^{−m/2−β−t} (−σir)^t (K_ν(r) − σK_{ν+1}(r))` for `r > 0`,
`ν = m/2 + β + t + k`, and `0` for `r ≤ 0`; the factor `r^k` of `P_k(rη) = r^k P_k(η)` is included. -/
def jacobiSpinHatSymbol (σ : ℝ) (k t : ℕ) (β r : ℝ) : ℂ :=
  if 0 < r then (-Complex.I) ^ (t + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
    r ^ (-(m : ℝ) / 2 - β - t) : ℝ) : ℂ) * (-(σ : ℂ) * Complex.I * r) ^ t *
      ((macdonaldK (m / 2 + β + t + k) r : ℂ) - σ * macdonaldK (m / 2 + β + t + k + 1) r)
  else 0

/-- `P_k(u) = |u|^k P_k(u/|u|)` in `ℂ_m`. -/
theorem cliffordC_realize_eq_norm_pow_complex_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {u : E} (hu : u ≠ 0) :
    cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u)) =
      ((‖u‖ ^ k : ℝ) : ℂ) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u))) := by
  have hρ : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, Complex.coe_smul, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hρ, one_pow, one_smul]

/-- **The axial form of Lemma 6.1** [BDeSS06d, Lemma 6.1] (preprint, p. 33): for `0 < t < (−2β − m − k)/2`, `m ≥ 2`,
`u ≠ 0`, `ψ̂_{t,β,k}(u) = (φ⁺(|u|) P⁺ + φ⁻(|u|) P⁻) P_k(u/|u|)`. -/
theorem cliffordHat_cliffordJacobiWavelet_axial (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) u =
      cliffordCoordMul (axialC m (jacobiSpinHatSymbol m 1 k t β ‖u‖) (jacobiSpinHatSymbol m (-1) k t β ‖u‖) u)
        (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u)))) := by
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 : cliffordC m (ιₘ (WithLp.ofLp u) ^ t * cliffordPolynomialRealize m P (WithLp.ofLp u)) =
      cliffordCoordMul (vecPowC m u t) (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))) := by
    rw [← cliffordC_ι_pow_eq_vecPowC, cliffordCoordMul_cliffordC]
  have h2 : cliffordC m (ιₘ (WithLp.ofLp u) ^ t * ιₘ (WithLp.ofLp u) * cliffordPolynomialRealize m P (WithLp.ofLp u)) =
      cliffordCoordMul (vecPowC m u (t + 1)) (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))) := by
    rw [← cliffordC_ι_pow_eq_vecPowC, cliffordCoordMul_cliffordC, pow_succ]
  rw [cliffordHat_cliffordJacobiWavelet hm hP hPm ht htβ hu, h1, h2, cliffordC_realize_eq_norm_pow_complex_smul hP hu]
  simp only [cliffordCoordMul_smul_right, ← cliffordCoordMul_smul_left, ← cliffordCoordMul_sub_left]
  congr 1
  rw [vecPowC_eq_axialC hu, vecPowC_eq_axialC hu, axialC_smul, axialC_smul, axialC_smul, axialC_smul, axialC_sub,
    axialC_smul, jacobiSpinHatSymbol, jacobiSpinHatSymbol]
  simp only [hρ, ↓reduceIte]
  have hr : ‖u‖ ^ (-(m : ℝ) / 2 - β - t - k) = ‖u‖ ^ (-(m : ℝ) / 2 - β - t) / ‖u‖ ^ k := by
    rw [eq_div_iff (pow_ne_zero _ hρ.ne'), ← Real.rpow_natCast, ← Real.rpow_add hρ]
    congr 1; ring
  rw [hr]
  have hρc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  congr 1
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ## Rotation covariance -/

/-- `s x s̄` in `ℂ_m`. -/
theorem cliffordSpinConj_cliffordVecCL (s : Spin) (x : E) :
    cliffordSpinConj s (cliffordVecCL m x) = cliffordVecCL m (spinSandwich s x) := by
  rw [cliffordVecCL_apply, cliffordVecCL_apply, cliffordSpinConj_cliffordC, euclideanVec_spinSandwich]

/-- **Axial functions are rotation covariant** [BDeSS06d, §6.3] (preprint, p. 37):
`s (pP⁺ + qP⁻)(x) s̄ = (pP⁺ + qP⁻)(s x s̄)`. -/
theorem cliffordSpinConj_axialC (s : Spin) (p q : ℂ) (x : E) :
    cliffordSpinConj s (axialC m p q x) = axialC m p q (spinSandwich s x) := by
  rw [axialC_eq, axialC_eq, map_add, map_smul, map_smul, cliffordSpinConj_one, cliffordSpinConj_cliffordVecCL,
    LinearIsometryEquiv.norm_map]

/-- **The rotated symbol**: for `a > 0`, `ξ ≠ 0`, `η = ξ/|ξ|`,
`s ψ̂_{t,β,k}(a s̄ξs) s̄ = (φ⁺(a|ξ|) P⁺ + φ⁻(a|ξ|) P⁻)(ξ) s P_k(s̄ηs) s̄`. -/
theorem cliffordSpinConj_cliffordHat_cliffordJacobiWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) (s : Spin) {a : ℝ} (ha : 0 < a) {ξ : E} (hξ : ξ ≠ 0) :
    cliffordSpinConj s (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (a • (spinSandwich s).symm ξ)) =
      cliffordCoordMul (axialC m (jacobiSpinHatSymbol m 1 k t β (a * ‖ξ‖)) (jacobiSpinHatSymbol m (-1) k t β (a * ‖ξ‖)) ξ)
        (cliffordSpinConj s (cliffordC m (cliffordPolynomialRealize m P
          (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ)))))) := by
  have hn : ‖a • (spinSandwich s).symm ξ‖ = a * ‖ξ‖ := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg ha.le]
  have hne : a • (spinSandwich s).symm ξ ≠ 0 := by
    rw [← norm_pos_iff, hn]; exact mul_pos ha (norm_pos_iff.2 hξ)
  have hη : ‖a • (spinSandwich s).symm ξ‖⁻¹ • (a • (spinSandwich s).symm ξ) = (spinSandwich s).symm (‖ξ‖⁻¹ • ξ) := by
    rw [hn, smul_smul, map_smul]
    congr 1
    field_simp
  rw [cliffordHat_cliffordJacobiWavelet_axial hm hP hPm ht htβ hne, hη, hn, ← cliffordCoordMul_cliffordSpinConj,
    cliffordSpinConj_axialC, map_smul, LinearIsometryEquiv.apply_symm_apply, axialC_scale ha]

/-- **The pairing with a Hardy projection sees one component**: for `ξ ≠ 0`, `σ = ±1`,
`((pP⁺ + qP⁻)(ξ) B)† P^σ(ξ) y = φ̄ B† P^σ(ξ) y` with `φ = p` for `σ = 1`, `φ = q` for `σ = −1`. -/
theorem cliffordPairingC_cliffordCoordMul_axialC_heavisideC {ξ : E} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p q : ℂ) (B y : V) :
    cliffordPairingC m (cliffordCoordMul (axialC m p q ξ) B) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      starRingEnd ℂ (if σ = 1 then p else q) • cliffordPairingC m B (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) := by
  rw [cliffordPairingC_apply, cliffordDagger_mul, cliffordCoordMul_assoc, ← cliffordPairingC_apply (axialC m p q ξ),
    cliffordPairingC_axialC_heavisideC hξ hσ, cliffordCoordMul_smul_right, ← cliffordPairingC_apply]

theorem jacobiSpinHatSymbol_one_neg (k t : ℕ) (β r : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (if σ = 1 then jacobiSpinHatSymbol m 1 k t β r else jacobiSpinHatSymbol m (-1) k t β r) =
      jacobiSpinHatSymbol m σ k t β r := by
  rcases hσ with rfl | rfl <;> norm_num

/-! ## The half transforms with rotations -/

variable (m) in
/-- **The "half" CWTs with rotations** of a wavelet `ψ`, in frequency space [BDeSS06d, (25)] (preprint, p. 36):
`F^σ(a, b, s) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s ψ̂(a s̄ξs) s̄)† P^σ(ξ) f̂(ξ) dξ`, `σ = ±1`, the preprint's
`(2π)^{m/2} a^{m/2} 𝓕[(s 𝓕[ψ](a s̄ · s) s̄)† 𝓕[f^±]](−b)` in the unnormalized transform. -/
def cliffordSpinHalfCWT (ψ : E → V) (σ : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) •
    cliffordPairingC m (cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ)))
      (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))

variable (m) in
/-- **The "half" generalized Clifford–Jacobi CWTs** `F^±_{t,k,β}(a, b, s)` [BDeSS06d, §6.3] (preprint, p. 36). -/
def jacobiSpinHalfCWT (P : CliffordPolynomial m) (k : ℕ) (σ : ℝ) (t : ℕ) (β : ℝ) (f : E → V) (a : ℝ) (b : E)
    (s : Spin) : V :=
  cliffordSpinHalfCWT m (cliffordCFun (cliffordJacobiWavelet m P k t β)) σ f a b s

/-- **The Fourier transform of the rotated family** [BDeSS06d, §6.3] (preprint, p. 36), for the generalized
Clifford–Jacobi wavelets: `ψ̂^{a,b,s}(ξ) = a^{m/2} e^{−i⟨b, ξ⟩} s ψ̂(a s̄ξs) s̄`, `a > 0`. -/
theorem cliffordHat_cliffordSpinWaveletFamily_cliffordJacobiWavelet (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) (ξ : E) :
    cliffordHat (cliffordSpinWaveletFamily (cliffordCFun (cliffordJacobiWavelet m P k t β)) a b s) ξ =
      Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • ((a ^ ((m : ℝ) / 2)) •
        cliffordSpinConj s (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (a • (spinSandwich s).symm ξ))) :=
  (cliffordHat_cliffordSpinWaveletFamily _ ha b s ξ).2.2.2

/-- **The half transforms are the inner products** `F^σ(a, b, s) = ⟨ψ^{a,b,s}, f^σ⟩` [BDeSS06d, (25)] (preprint,
p. 36), for an integrable wavelet, a Schwartz `f` and `a > 0`. -/
theorem cliffordSpinWaveletTransform_hardyPart {ψ : E → V} (hψ : Integrable ψ) (σ : ℝ) (f : 𝓢(E, V)) {a : ℝ}
    (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ (hardyPart m σ f) a b s = cliffordSpinHalfCWT m ψ σ f a b s := by
  rw [cliffordSpinWaveletTransform_eq]
  simp only [hardyPart]
  rw [integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordSpinWaveletFamily hψ ha b s)
    (integrable_symbol_cliffordHat (continuous_heavisideC σ) f), cliffordSpinHalfCWT, ← integral_smul,
    ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [(cliffordHat_cliffordSpinWaveletFamily ψ ha b s ξ).2.2.2, cliffordPairingC_smul_left,
    cliffordPairingC_real_smul_left, smul_comm (starRingEnd ℂ _) (a ^ ((m : ℝ) / 2)), smul_smul, ← Complex.exp_conj]
  congr 1
  · ring
  · congr 2
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_comm]

/-- **The complete transform is the sum of the half transforms** [BDeSS06d, §6.3] (preprint, p. 39):
`T[f](a, b, s) = F⁺(a, b, s) + F⁻(a, b, s)`, for an integrable wavelet, a Schwartz `f` and `a > 0`. -/
theorem cliffordSpinWaveletTransform_eq_cliffordSpinHalfCWT_add {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s = cliffordSpinHalfCWT m ψ 1 f a b s + cliffordSpinHalfCWT m ψ (-1) f a b s := by
  rw [← cliffordSpinWaveletTransform_hardyPart hψ 1 f ha, ← cliffordSpinWaveletTransform_hardyPart hψ (-1) f ha,
    cliffordSpinWaveletTransform_eq, cliffordSpinWaveletTransform_eq, cliffordSpinWaveletTransform_eq]
  simp only [hardyPart]
  rw [integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordSpinWaveletFamily hψ ha b s)
      (integrable_symbol_cliffordHat (continuous_heavisideC 1) f),
    integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordSpinWaveletFamily hψ ha b s)
      (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f), ← smul_add]
  have hf : ∀ x, f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordHat f ξ := fun x => by
    have h := integral_cexp_smul_cliffordHat f x
    simp_rw [real_inner_comm x] at h ⊢
    rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simp_rw [hf]
  rw [integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordSpinWaveletFamily hψ ha b s)
    (integrable_cliffordHat f)]
  congr 1
  have hc : Continuous (cliffordHat (cliffordSpinWaveletFamily ψ a b s)) :=
    continuous_cliffordHat_of_integrable (integrable_cliffordSpinWaveletFamily hψ ha b s)
  have hb : ∀ σ : ℝ, Integrable fun ξ => cliffordPairingC m (cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ)
      (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)) := fun σ => by
    refine Integrable.mono' ((integrable_symbol_cliffordHat (continuous_heavisideC σ) f).norm.const_mul
      (‖cliffordPairingC m‖ * ∫ x, ‖cliffordSpinWaveletFamily ψ a b s x‖))
      (measurable_cliffordPairingC_comp hc.measurable
        (measurable_symbol_cliffordHat (continuous_heavisideC σ) f)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    refine ((cliffordPairingC m).le_opNorm₂ _ _).trans ?_
    rw [mul_assoc, mul_assoc]
    gcongr
    exact norm_cliffordHat_le_integral_norm _ ξ
  rw [← integral_add (hb 1) (hb (-1))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← map_add, ← cliffordCoordMul_add_left, heavisideC_add, cliffordCoordMul_cliffordC_one_left]

/-- **The half generalized Clifford–Jacobi CWTs are the inner products** `F^±(a, b, s) = ⟨ψ^{a,b,s}_{t,k,β}, f^±⟩`
[BDeSS06d, §6.3] (preprint, p. 36), Schwartz `f`, `a > 0`. -/
theorem cliffordSpinWaveletTransform_hardyPart_jacobi (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (σ : ℝ) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (cliffordCFun (cliffordJacobiWavelet m P k t β)) (hardyPart m σ f) a b s =
      jacobiSpinHalfCWT m P k σ t β f a b s :=
  cliffordSpinWaveletTransform_hardyPart (integrable_cliffordJacobiWaveletC hm hP ht htβ).1 σ f ha b s

/-- **The complete generalized Clifford–Jacobi CWT** [BDeSS06d, §6.3] (preprint, p. 39):
`T_{t,k,β}[f](a, b, s) = ⟨ψ^{a,b,s}_{t,k,β}, f⟩ = F⁺(a, b, s) + F⁻(a, b, s)`, Schwartz `f`, `a > 0`. -/
theorem cliffordSpinWaveletTransform_eq_jacobiSpinHalfCWT_add (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (cliffordCFun (cliffordJacobiWavelet m P k t β)) f a b s =
      jacobiSpinHalfCWT m P k 1 t β f a b s + jacobiSpinHalfCWT m P k (-1) t β f a b s :=
  cliffordSpinWaveletTransform_eq_cliffordSpinHalfCWT_add (integrable_cliffordJacobiWaveletC hm hP ht htβ).1 f ha b s

/-! ## Lemma 6.1, the two pieces -/

/-- **The first piece of Lemma 6.1** [BDeSS06d, Lemma 6.1] (preprint, p. 35), Hecke's identity: for
`(m + k)/2 < −γ`, `u ≠ 0`, `𝓕[(1 + |x|²)^γ P_k](u) = (−i)^k (2π)^{m/2} 2^{γ+1}/Γ(−γ) |u|^{−γ−m/2−k} K_{k+m/2+γ}(|u|) P_k(u)`
in the unnormalized transform (`γ = β + t`). -/
theorem cliffordHat_one_add_sq_rpow_smul_realize (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {γ : ℝ} (h : ((m : ℝ) + k) / 2 < -γ)
    {u : E} (hu : u ≠ 0) :
    cliffordHat (fun x : E => (1 + ‖x‖ ^ 2) ^ γ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) u =
      ((-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) * ‖u‖ ^ (-γ - m / 2 - k) *
        macdonaldK (k + m / 2 + γ) ‖u‖ : ℝ) : ℂ)) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  have h0 := integral_cexp_smul_one_add_sq_rpow_smul_realize hm hP hPm 0 (Nat.zero_le 1) (s := -γ)
    (by push_cast; linarith) hu
  simp only [neg_neg, pow_zero, one_mul, zero_add] at h0
  rw [cliffordHat, h0]
  congr 4 <;> ring_nf

/-- **The second piece of Lemma 6.1** [BDeSS06d, Lemma 6.1] (preprint, p. 35), Hecke's identity: for
`(m + k + 1)/2 < −γ` (the integrability of `x (1 + |x|²)^γ P_k`), `u ≠ 0`,
`𝓕[(1 + |x|²)^γ x P_k](u) = (−i)^{k+1} (2π)^{m/2} 2^{γ+1}/Γ(−γ) |u|^{−γ−m/2−k−1} K_{k+m/2+γ+1}(|u|) u P_k(u)`. -/
theorem cliffordHat_one_add_sq_rpow_smul_vec_realize (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {γ : ℝ}
    (h : ((m : ℝ) + k + 1) / 2 < -γ) {u : E} (hu : u ≠ 0) :
    cliffordHat (fun x : E => (1 + ‖x‖ ^ 2) ^ γ •
        cliffordC m (ιₘ (WithLp.ofLp x) * cliffordPolynomialRealize m P (WithLp.ofLp x))) u =
      ((-Complex.I) ^ (k + 1) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) * ‖u‖ ^ (-γ - m / 2 - k - 1) *
        macdonaldK (k + m / 2 + γ + 1) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  have h0 := integral_cexp_smul_one_add_sq_rpow_smul_realize hm hP hPm 1 le_rfl (s := -γ)
    (by push_cast; linarith) hu
  simp only [neg_neg, pow_one] at h0
  rw [cliffordHat, h0, add_comm 1 k]
  congr 4 <;> push_cast <;> ring_nf

/-! ## The symbols as radial kernels -/

/-- `|φ^σ(r)|² = (2π)^m (2^{β+t+1}/Γ(−β − t))² r^{−m−2β} (K_ν(r) − σK_{ν+1}(r))²`, `r > 0`, `σ² = 1`. -/
theorem norm_sq_jacobiSpinHatSymbol {σ : ℝ} (hσ : |σ| = 1) (k t : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖jacobiSpinHatSymbol m σ k t β r‖ ^ 2 = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      r ^ (-(m : ℝ) - 2 * β) * (macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r) ^ 2 := by
  rw [jacobiSpinHatSymbol]
  simp only [hr, ↓reduceIte]
  set X : ℝ := (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t)
  set Y : ℝ := macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r
  have h1 : (((macdonaldK (m / 2 + β + t + k) r : ℂ) - σ * macdonaldK (m / 2 + β + t + k + 1) r)) = (Y : ℂ) := by
    simp only [Y]; push_cast; ring
  have hn : ‖-(σ : ℂ) * Complex.I * r‖ = r := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hσ, abs_of_pos hr, one_mul, one_mul]
  rw [h1, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, hn,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 * π) m]
    congr 1; push_cast; ring
  have hr2 : (r ^ (-(m : ℝ) / 2 - β - t)) ^ 2 * (r ^ t) ^ 2 = r ^ (-(m : ℝ) - 2 * β) := by
    rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← pow_mul, ← Real.rpow_natCast r (t * 2),
      ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hX : X ^ 2 = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 := by
    simp only [X]; rw [mul_div_assoc, mul_pow, hpi]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination Y ^ 2 * (r ^ (-(m : ℝ) / 2 - β - t)) ^ 2 * (r ^ t) ^ 2 * hX +
    (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * Y ^ 2 * hr2

theorem norm_sq_jacobiSpinHatSymbol_div {σ : ℝ} (hσ : |σ| = 1) (k t : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖jacobiSpinHatSymbol m σ k t β r‖ ^ 2 / r = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      (r ^ (-(m : ℝ) - 2 * β - 1) *
        (macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r) ^ 2) := by
  rw [norm_sq_jacobiSpinHatSymbol hσ k t β hr, Real.rpow_sub_one hr.ne']; ring

/-- The two radial integrands `r^{−m−2β−1} K_ν(r)²`, `r^{−m−2β−1} K_{ν+1}(r)²` are integrable on `(0, ∞)` for
`0 < t < (−2β − m − k)/2`, `ν = m/2 + β + t + k`. -/
theorem integrableOn_rpow_mul_macdonaldK_spin {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + k) r ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + k + 1) r ^ 2) (Ioi 0) := by
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have a1 : |(m : ℝ) / 2 + β + t + k| < (-(m : ℝ) - 2 * β) / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have a2 : |(m : ℝ) / 2 + β + t + k + 1| < (-(m : ℝ) - 2 * β) / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨integrableOn_rpow_mul_macdonaldK_sq (by linarith), integrableOn_rpow_mul_macdonaldK_sq (by linarith)⟩

theorem integrableOn_rpow_mul_macdonald_sub_sq_spin {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {σ : ℝ} (hσ : |σ| = 1) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) *
      (macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r) ^ 2) (Ioi 0) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_spin ht htβ
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  refine ((i1.add i2).const_mul 2).mono' ?_ ?_
  · exact (((measurable_id.pow_const _).mul (((measurable_macdonaldK _).sub
      (measurable_const.mul (measurable_macdonaldK _))).pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hp := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t + k) r +
      σ * macdonaldK (m / 2 + β + t + k + 1) r)), mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t + k + 1) r))]

theorem integrableOn_rpow_mul_macdonaldK_mul_macdonaldK_spin {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) *
      (macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r)) (Ioi 0) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_spin ht htβ
  refine (i1.add i2).mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul ((measurable_macdonaldK _).mul
      (measurable_macdonaldK _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hp := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
    have h1 := macdonaldK_pos (m / 2 + β + t + k + 1) hr
    have h2 := macdonaldK_pos (m / 2 + β + t + k) hr
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t + k + 1) r - macdonaldK (m / 2 + β + t + k) r))]

theorem measurable_jacobiSpinHatSymbol (σ : ℝ) (k t : ℕ) (β : ℝ) : Measurable (jacobiSpinHatSymbol m σ k t β) := by
  unfold jacobiSpinHatSymbol
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul
    (measurable_id.pow_const _)))).mul ((measurable_const.mul Complex.measurable_ofReal).pow_const t)).mul
    ((Complex.measurable_ofReal.comp (measurable_macdonaldK _)).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_macdonaldK _))))

/-- `r^p K_ν(r)` is bounded on `(0, ∞)` for `|ν| ≤ p`, `p > 0`. -/
theorem exists_rpow_mul_macdonaldK_le {ν p : ℝ} (hp : 0 < p) (hν : |ν| ≤ p) :
    ∃ B, ∀ r, 0 < r → r ^ p * macdonaldK ν r ≤ B := by
  obtain ⟨C, hC⟩ := macdonaldK_le_rpow_mul_exp hp hν
  refine ⟨|C|, fun r hr => ?_⟩
  have h1 := hC r hr
  have h2 : r ^ p * r ^ (-p) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have h3 : Real.exp (-(r / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.exp_pos (-(r / 2))
  calc r ^ p * macdonaldK ν r ≤ r ^ p * (C * r ^ (-p) * Real.exp (-(r / 2))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le _)
    _ = C * Real.exp (-(r / 2)) := by rw [mul_comm C, mul_assoc, ← mul_assoc (r ^ p), h2, one_mul]
    _ ≤ |C| * Real.exp (-(r / 2)) := mul_le_mul_of_nonneg_right (le_abs_self C) h4.le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    _ = |C| := mul_one _

/-- **The symbols are bounded**: `|φ^σ(r)| ≤ B`, `0 < t < (−2β − m − k)/2`. -/
theorem exists_norm_jacobiSpinHatSymbol_le {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ B, ∀ r, ‖jacobiSpinHatSymbol m σ k t β r‖ ≤ B := by
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  set p : ℝ := -(m : ℝ) / 2 - β
  have hp : 0 < p := by simp only [p]; linarith
  obtain ⟨B₁, hB₁⟩ := exists_rpow_mul_macdonaldK_le (ν := m / 2 + β + t + k) hp
    (abs_le.2 ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩)
  obtain ⟨B₂, hB₂⟩ := exists_rpow_mul_macdonaldK_le (ν := m / 2 + β + t + k + 1) hp
    (abs_le.2 ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩)
  set X : ℝ := (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t)
  have hX : 0 < X := by
    have := Real.Gamma_pos_of_pos (show 0 < -β - t by linarith)
    positivity
  refine ⟨X * (max B₁ 0 + max B₂ 0), fun r => ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · rw [jacobiSpinHatSymbol]
    simp only [show ¬ 0 < r by linarith, ↓reduceIte, norm_zero]
    positivity
  rw [jacobiSpinHatSymbol]
  simp only [hr, ↓reduceIte]
  have hK1 := macdonaldK_pos (m / 2 + β + t + k) hr
  have hK2 := macdonaldK_pos (m / 2 + β + t + k + 1) hr
  have h1 : (((macdonaldK (m / 2 + β + t + k) r : ℂ) - σ * macdonaldK (m / 2 + β + t + k + 1) r)) =
      ((macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r : ℝ) : ℂ) := by
    push_cast; ring
  have hn : ‖-(σ : ℂ) * Complex.I * r‖ = r := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hσ, abs_of_pos hr, one_mul, one_mul]
  rw [h1, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, hn,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hX (Real.rpow_pos_of_pos hr _))]
  have hrt : r ^ (-(m : ℝ) / 2 - β - t) * r ^ t = r ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; simp only [p]; ring_nf
  have hab : |macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r| ≤
      macdonaldK (m / 2 + β + t + k) r + macdonaldK (m / 2 + β + t + k + 1) r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hK1, abs_mul, hσ, one_mul, abs_of_pos hK2]
  have hrp := Real.rpow_pos_of_pos hr p
  calc X * r ^ (-(m : ℝ) / 2 - β - t) * r ^ t *
        |macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r|
      = X * (r ^ p * |macdonaldK (m / 2 + β + t + k) r - σ * macdonaldK (m / 2 + β + t + k + 1) r|) := by
        rw [← hrt]; ring
    _ ≤ X * (r ^ p * macdonaldK (m / 2 + β + t + k) r + r ^ p * macdonaldK (m / 2 + β + t + k + 1) r) := by
        rw [← mul_add]; gcongr
    _ ≤ X * (max B₁ 0 + max B₂ 0) := by
        gcongr
        · exact (hB₁ r hr).trans (le_max_left _ _)
        · exact (hB₂ r hr).trans (le_max_left _ _)

/-- **The symbols `φ^±` are radial kernels**: measurable, bounded, with `∫₀^∞ |φ^±(r)|²/r dr < ∞` (the finiteness of
the admissibility constants, [BDeSS06d, §6.3] (preprint, p. 39)). -/
theorem radialKernel_jacobiSpinHatSymbol {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    RadialKernel (jacobiSpinHatSymbol m σ k t β) := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨measurable_jacobiSpinHatSymbol σ k t β, exists_norm_jacobiSpinHatSymbol_le ht htβ hσ', ?_⟩
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_macdonald_sub_sq_spin ht htβ hσ').const_mul
    ((2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2)) (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  rw [norm_sq_jacobiSpinHatSymbol_div hσ' k t β hr]

/-! ## The half transforms as radial-kernel transforms -/

theorem continuous_cliffordC_realize (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) :
    Continuous fun y : E => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y)) := by
  have h := (hecke_hypotheses hm hP hPm 0 (Nat.zero_le 1)).1
  simpa only [pow_zero, one_mul] using h

/-- `|P_k(y)| ≤ M` on the unit ball, in `ℂ_m`. -/
theorem exists_norm_cliffordC_realize_le (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) :
    ∃ M, 0 ≤ M ∧ ∀ y : E, ‖y‖ ≤ 1 → ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y))‖ ≤ M := by
  obtain ⟨C, hC⟩ := (hecke_hypotheses hm hP hPm 0 (Nat.zero_le 1)).2.1
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hC y
  simp only [pow_zero, one_mul, zero_add] at h
  have h1 : ‖y‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  calc _ ≤ C * ‖y‖ ^ k := h
    _ ≤ max C 0 * ‖y‖ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C 0 := mul_one _

theorem norm_spinSandwich_symm_inv_norm_smul_le (s : Spin) (ξ : E) : ‖(spinSandwich s).symm (‖ξ‖⁻¹ • ξ)‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]

variable (m) in
/-- **The rotated spherical factor of the symbol**: `Q_s(ξ) = (s P_k(s̄ηs) s̄)† P^σ(ξ) f̂(ξ)`, `η = ξ/|ξ|`. -/
def jacobiSpinSymbol (P : CliffordPolynomial m) (σ : ℝ) (s : Spin) (f : E → V) (ξ : E) : V :=
  cliffordPairingC m (cliffordSpinConj s (cliffordC m (cliffordPolynomialRealize m P
    (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ))))))
    (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))

/-- **For each rotation the half transform is a radial-kernel transform** with kernel `φ^σ` and symbol `Q_s`,
`a > 0`. -/
theorem jacobiSpinHalfCWT_eq_radialKernelTransform (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E → V) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) :
    jacobiSpinHalfCWT m P k σ t β f a b s =
      radialKernelTransform m (jacobiSpinHatSymbol m σ k t β) (jacobiSpinSymbol m P σ s f) a b := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [jacobiSpinHalfCWT, cliffordSpinHalfCWT, radialKernelTransform]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  rw [cliffordSpinConj_cliffordHat_cliffordJacobiWavelet hm hP hPm ht htβ s ha hξ,
    cliffordPairingC_cliffordCoordMul_axialC_heavisideC hξ hσ, jacobiSpinHatSymbol_one_neg k t β _ hσ]
  rfl

theorem measurable_jacobiSpinSymbol (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (σ : ℝ) (s : Spin) (f : 𝓢(E, V)) :
    Measurable (jacobiSpinSymbol m P σ s f) := by
  have hc := continuous_cliffordC_realize hm hP hPm
  have h1 : Measurable fun ξ : E => cliffordSpinConj s (cliffordC m (cliffordPolynomialRealize m P
      (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ))))) :=
    ((cliffordSpinConj s).continuous.comp (hc.comp (spinSandwich s).symm.continuous)).measurable.comp
      (measurable_norm.inv.smul measurable_id)
  exact measurable_cliffordPairingC_comp h1 (measurable_symbol_cliffordHat (continuous_heavisideC σ) f)

theorem norm_jacobiSpinSymbol_le {M : ℝ} {P : CliffordPolynomial m}
    (hM : ∀ y : E, ‖y‖ ≤ 1 → ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y))‖ ≤ M) (σ : ℝ) (s : Spin)
    (f : E → V) (ξ : E) :
    ‖jacobiSpinSymbol m P σ s f ξ‖ ≤ (2 ^ m * M) * ‖cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)‖ := by
  refine (norm_cliffordPairingC_le _ _).trans ?_
  rw [norm_cliffordSpinConj]
  have := hM _ (norm_spinSandwich_symm_inv_norm_smul_le s ξ)
  gcongr

theorem integrable_jacobiSpinSymbol (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (σ : ℝ) (s : Spin) (f : 𝓢(E, V)) :
    Integrable (jacobiSpinSymbol m P σ s f) := by
  obtain ⟨M, -, hM⟩ := exists_norm_cliffordC_realize_le hm hP hPm
  exact Integrable.mono' ((integrable_symbol_cliffordHat (continuous_heavisideC σ) f).norm.const_mul _)
    (measurable_jacobiSpinSymbol hm hP hPm σ s f).aestronglyMeasurable
    (Eventually.of_forall (norm_jacobiSpinSymbol_le hM σ s f))

theorem memLp_two_jacobiSpinSymbol (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (σ : ℝ) (s : Spin) (f : 𝓢(E, V)) :
    MemLp (jacobiSpinSymbol m P σ s f) 2 := by
  obtain ⟨M, -, hM⟩ := exists_norm_cliffordC_realize_le hm hP hPm
  exact (memLp_two_symbol_cliffordHat (continuous_heavisideC σ) f).of_le_mul
    (measurable_jacobiSpinSymbol hm hP hPm σ s f).aestronglyMeasurable
    (Eventually.of_forall (norm_jacobiSpinSymbol_le hM σ s f))

/-- **`Q_s^f(ξ)† Q_s^g(ξ) = |P_k(s̄ηs)|² (P^σ f̂)† P^σ ĝ`** when `P_k P̄_k` is scalar [BDeSS06d, §6.3] (preprint,
p. 37). -/
theorem cliffordPairingC_jacobiSpinSymbol {P : CliffordPolynomial m}
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (σ : ℝ) (s : Spin) (f g : E → V) (ξ : E) :
    cliffordPairingC m (jacobiSpinSymbol m P σ s f ξ) (jacobiSpinSymbol m P σ s g ξ) =
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ))))‖ ^ 2 •
        cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
          (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) := by
  set p := cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ)))
  set B := cliffordSpinConj s (cliffordC m p)
  have hB : cliffordCoordMul B (cliffordDagger m B) = ((‖B‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
    apply cliffordCoordMul_dagger_eq_norm_sq_smul
    obtain ⟨r, hr⟩ := hPP (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ)))
    refine ⟨r, ?_⟩
    rw [cliffordDagger_cliffordSpinConj, cliffordCoordMul_cliffordSpinConj, cliffordDagger_cliffordC,
      cliffordCoordMul_cliffordC, hr, map_smul, ← Complex.coe_smul, map_smul, cliffordSpinConj_one]
  change cliffordPairingC m (cliffordCoordMul (cliffordDagger m B) _) (cliffordCoordMul (cliffordDagger m B) _) = _
  rw [cliffordPairingC_mul_mul, cliffordDagger_cliffordDagger, hB, cliffordCoordMul_real_smul_one,
    ContinuousLinearMap.map_smul_of_tower, norm_cliffordSpinConj]

/-! ## The `Spin(m)`-average -/

/-- **The `Spin(m)`-average of `|P_k(s̄ηs)|²` is the sphere integral** [BDeSS06d, §6.3] (preprint, p. 38): for the
Haar measure `spinHaar` (total mass `A_m`, the area of `S^{m−1}`), `m ≥ 2`, `|η| = 1`,
`∫_{Spin(m)} |P_k(s̄ηs)|² ds = ∫_{S^{m−1}} |P_k(ω)|² dS(ω)`. -/
theorem integral_spinHaar_norm_sq_realize (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {η : E} (hη : ‖η‖ = 1) :
    ∫ s, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm η)))‖ ^ 2 ∂spinHaar m =
      ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m := by
  have hc := continuous_cliffordC_realize (by omega) hP hPm
  have hH : Continuous fun y : E => ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y))‖ ^ 2 :=
    hc.norm.pow 2
  have hG : Continuous fun R : SpecialOrthogonal m =>
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((rotationAct R).symm η)))‖ ^ 2 :=
    hH.comp (Continuous.comp (g := fun p : SpecialOrthogonal m × E => (rotationAct p.1).symm p.2)
      (f := fun R : SpecialOrthogonal m => (R, η)) continuous_rotationAct_symm (by fun_prop))
  have hS : Continuous fun y : unitSphere m =>
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 := hH.comp continuous_subtype_val
  refine (integral_spinHaar_comp (m := m) (F := fun R =>
    ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((rotationAct R).symm η)))‖ ^ 2)
    hG.aestronglyMeasurable).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun R => by positivity) hG.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity) hS.aestronglyMeasurable]
  congr 1
  exact lintegral_rotationHaar_sphere hm (ENNReal.measurable_ofReal.comp hS.measurable) ⟨η, mem_unitSphere_iff.2 hη⟩

/-! ## The Parseval formulas -/

variable (m) in
/-- The weight `|P_k(s̄ηs)|²`, `η = ξ/|ξ|`. -/
def jacobiSpinWeight (P : CliffordPolynomial m) (s : Spin) (ξ : E) : ℝ :=
  ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm (‖ξ‖⁻¹ • ξ))))‖ ^ 2

theorem measurable_jacobiSpinWeight (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) :
    Measurable fun p : Spin × E => jacobiSpinWeight m P p.1 p.2 := by
  have hc := continuous_cliffordC_realize hm hP hPm
  have hGc : Continuous fun q : SpecialOrthogonal m × E =>
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((rotationAct q.1).symm q.2)))‖ ^ 2 :=
    (Continuous.comp (g := fun y : E => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y)))
      (f := fun q : SpecialOrthogonal m × E => (rotationAct q.1).symm q.2) hc continuous_rotationAct_symm).norm.pow 2
  have hF : Measurable fun p : Spin × E => (spinRotation p.1, ‖p.2‖⁻¹ • p.2) :=
    (measurable_spinRotation.comp measurable_fst).prodMk ((measurable_norm.inv.smul measurable_id).comp measurable_snd)
  have e : (fun p : Spin × E => jacobiSpinWeight m P p.1 p.2) = (fun q : SpecialOrthogonal m × E =>
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((rotationAct q.1).symm q.2)))‖ ^ 2) ∘
        (fun p : Spin × E => (spinRotation p.1, ‖p.2‖⁻¹ • p.2)) := by
    funext p
    simp only [Function.comp_apply, jacobiSpinWeight, rotationAct_spinRotation_eq_spinSandwich]
  rw [e]
  exact hGc.measurable.comp hF

variable (m) in
/-- **The admissibility constants** [BDeSS06d, §6.3] (preprint, p. 39):
`C^σ = ∫₀^∞ |φ^σ(r)|²/r dr ∫_{S^{m−1}} |P_k(η)|² dS(η)`. -/
def jacobiSpinAdmissibility (P : CliffordPolynomial m) (k : ℕ) (σ : ℝ) (t : ℕ) (β : ℝ) : ℝ :=
  radialKernelConst (jacobiSpinHatSymbol m σ k t β) *
    ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m

/-- **The unnormalized Parseval identities of the half transforms** [BDeSS06d, §6.3] (preprint, pp. 37–39): for
`0 < t < (−2β − m − k)/2`, `m ≥ 2`, `P_k P̄_k` scalar and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F^σ(a, b, s)† G^σ(a, b, s) da/a^{m+1} dV(b) ds = C^σ ⟨f^σ, g^σ⟩`. -/
theorem integral_integral_integral_jacobiSpinHalfCWT_pairing (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (jacobiSpinHalfCWT m P k σ t β f a b s) (jacobiSpinHalfCWT m P k σ t β g a b s)) ∂spinHaar m =
      jacobiSpinAdmissibility m P k σ t β • ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hφ := radialKernel_jacobiSpinHatSymbol ht htβ hσ
  have he := continuous_heavisideC (m := m) σ
  have hHi : Integrable fun ξ =>
      cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) :=
    integrable_cliffordPairingC_of_memLp (memLp_two_symbol_cliffordHat he f) (memLp_two_symbol_cliffordHat he g)
  have step1 : ∀ s : Spin, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (jacobiSpinHalfCWT m P k σ t β f a b s) (jacobiSpinHalfCWT m P k σ t β g a b s)) =
      (((2 * π) ^ m)⁻¹ * radialKernelConst (jacobiSpinHatSymbol m σ k t β)) •
        ∫ ξ, jacobiSpinWeight m P s ξ •
          cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
            (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) := fun s => by
    have h := integral_integral_radialKernelTransform_pairing (by omega) hφ
      (measurable_jacobiSpinSymbol hm0 hP hPm σ s f) (integrable_jacobiSpinSymbol hm0 hP hPm σ s f)
      (memLp_two_jacobiSpinSymbol hm0 hP hPm σ s f) (measurable_jacobiSpinSymbol hm0 hP hPm σ s g)
      (integrable_jacobiSpinSymbol hm0 hP hPm σ s g) (memLp_two_jacobiSpinSymbol hm0 hP hPm σ s g)
    calc (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
          cliffordPairingC m (jacobiSpinHalfCWT m P k σ t β f a b s) (jacobiSpinHalfCWT m P k σ t β g a b s))
        = ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
            cliffordPairingC m (radialKernelTransform m (jacobiSpinHatSymbol m σ k t β) (jacobiSpinSymbol m P σ s f) a b)
              (radialKernelTransform m (jacobiSpinHatSymbol m σ k t β) (jacobiSpinSymbol m P σ s g) a b) := by
          refine integral_congr_ae (Eventually.of_forall fun b => ?_)
          refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
          rw [jacobiSpinHalfCWT_eq_radialKernelTransform hm hP hPm ht htβ hσ f ha,
            jacobiSpinHalfCWT_eq_radialKernelTransform hm hP hPm ht htβ hσ g ha]
      _ = _ := by
          rw [h]
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun ξ => cliffordPairingC_jacobiSpinSymbol hPP σ s f g ξ)
  rw [integral_congr_ae (Eventually.of_forall step1), integral_smul]
  -- Fubini over `Spin(m) × ℝᵐ`
  obtain ⟨M, hM0, hM⟩ := exists_norm_cliffordC_realize_le hm0 hP hPm
  have hwm := measurable_jacobiSpinWeight hm0 hP hPm
  have hw0 : ∀ s ξ, 0 ≤ jacobiSpinWeight m P s ξ := fun s ξ => by unfold jacobiSpinWeight; positivity
  have hwM : ∀ s ξ, jacobiSpinWeight m P s ξ ≤ M ^ 2 := fun s ξ =>
    pow_le_pow_left₀ (norm_nonneg _) (hM _ (norm_spinSandwich_symm_inv_norm_smul_le s ξ)) 2
  have hint : Integrable (Function.uncurry fun (s : Spin) (ξ : E) => jacobiSpinWeight m P s ξ •
      cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)))
      ((spinHaar m).prod volume) := by
    refine Integrable.mono' ((integrable_const (M ^ 2 : ℝ)).mul_prod hHi.norm)
      (hwm.aestronglyMeasurable.smul hHi.aestronglyMeasurable.comp_snd) (Eventually.of_forall fun p => ?_)
    obtain ⟨s, ξ⟩ := p
    simp only [Function.uncurry_apply_pair, norm_smul, Real.norm_of_nonneg (hw0 _ _)]
    exact mul_le_mul_of_nonneg_right (hwM _ _) (norm_nonneg _)
  rw [integral_integral_swap hint]
  have hA : ∀ᵐ ξ : E, (∫ s, jacobiSpinWeight m P s ξ •
      cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) ∂spinHaar m) =
      (∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m) •
        cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) := by
    filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
    rw [integral_smul_const]
    congr 1
    exact integral_spinHaar_norm_sq_realize hm hP hPm (norm_smul_inv_norm hξ)
  rw [integral_congr_ae hA, integral_smul, integral_cliffordPairingC_hardyPart, smul_smul, smul_smul,
    jacobiSpinAdmissibility]
  congr 1
  ring

/-- **The Parseval formulas** [BDeSS06d, §6.3] (preprint, p. 39): `[F^σ, G^σ] = ⟨f^σ, g^σ⟩` with
`[F, G] = (C^σ)^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} dV(b) ds`, for Schwartz signals,
`P_k P̄_k` scalar and `C^σ ≠ 0`. -/
theorem cliffordSpinWaveletBracket_jacobiSpinHalfCWT (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hC : jacobiSpinAdmissibility m P k σ t β ≠ 0) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (jacobiSpinAdmissibility m P k σ t β) (jacobiSpinHalfCWT m P k σ t β f)
      (jacobiSpinHalfCWT m P k σ t β g) = ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) := by
  rw [cliffordSpinWaveletBracket, integral_integral_integral_jacobiSpinHalfCWT_pairing hm hP hPm ht htβ hPP hσ f g,
    smul_smul, inv_mul_cancel₀ hC, one_smul]

/-! ## The admissibility constants -/

/-- **The sphere factor is finite**: `|P_k|²` is integrable on `S^{m−1}` [BDeSS06d, §6.3] (preprint, p. 39). -/
theorem integrable_norm_sq_realize_sphere (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) :
    Integrable (fun y : unitSphere m => ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2)
      (sphereMeasure m) := by
  obtain ⟨M, -, hM⟩ := exists_norm_cliffordC_realize_le hm hP hPm
  have hS : Continuous fun y : unitSphere m =>
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 :=
    ((continuous_cliffordC_realize hm hP hPm).norm.pow 2).comp continuous_subtype_val
  refine (integrable_const (M ^ 2)).mono' hS.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM _ (norm_coe_unitSphere y).le) 2

/-- `∫₀^∞ |φ^σ(r)|²/r dr = (2π)^m (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−m−2β−1}(K_ν² + K_{ν+1}² − σ 2K_{ν+1}K_ν) dr`. -/
theorem radialKernelConst_jacobiSpinHatSymbol {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k t : ℕ) (β : ℝ) :
    radialKernelConst (jacobiSpinHatSymbol m σ k t β) = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t + k) r ^ 2 +
        macdonaldK (m / 2 + β + t + k + 1) r ^ 2 -
          σ * (2 * macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r)) := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ', one_pow]
  rw [radialKernelConst, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [norm_sq_jacobiSpinHatSymbol_div hσ' k t β hr]
  linear_combination ((2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * r ^ (-(m : ℝ) - 2 * β - 1) *
    macdonaldK (m / 2 + β + t + k + 1) r ^ 2) * hσ2

/-- **The admissibility constants in closed form** [BDeSS06d, §6.3] (preprint, p. 39), as printed:
`C^± = (2π)^m (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−2β−m−1}(K_ν(r)² + K_{ν+1}(r)² ∓ 2K_ν(r)K_{ν+1}(r)) dr
∫_{S^{m−1}} |P_k(η)|² dS(η)`, `ν = m/2 + β + t + k`. -/
theorem jacobiSpinAdmissibility_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) :
    jacobiSpinAdmissibility m P k σ t β = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      (∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t + k) r ^ 2 +
        macdonaldK (m / 2 + β + t + k + 1) r ^ 2 -
          σ * (2 * macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r))) *
      ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m := by
  rw [jacobiSpinAdmissibility, radialKernelConst_jacobiSpinHatSymbol hσ]

/-- **The admissibility constants are finite** [BDeSS06d, §6.3] (preprint, p. 39): the radial integrand
`|φ^σ(r)|²/r` is integrable on `(0, ∞)`, and so is `|P_k|²` on `S^{m−1}` (`integrable_norm_sq_realize_sphere`). -/
theorem integrableOn_jacobiSpinAdmissibility {k t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IntegrableOn (fun r => ‖jacobiSpinHatSymbol m σ k t β r‖ ^ 2 / r) (Ioi 0) :=
  (radialKernel_jacobiSpinHatSymbol ht htβ hσ).integrableOn

theorem jacobiSpinAdmissibility_nonneg (P : CliffordPolynomial m) (k : ℕ) (σ : ℝ) (t : ℕ) (β : ℝ) :
    0 ≤ jacobiSpinAdmissibility m P k σ t β :=
  mul_nonneg (radialKernelConst_nonneg _) (integral_nonneg fun y => by positivity)

variable (m) in
/-- **`c₁`** [BDeSS06d, §6.3] (preprint, p. 38): `c₁ = (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−2β−m−1}(K_ν(r)² + K_{ν+1}(r)²) dr
∫_{S^{m−1}} |P_k(η)|² dS(η)`. -/
def jacobiSpinC1 (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) : ℂ :=
  (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
    (macdonaldK (m / 2 + β + t + k) r ^ 2 + macdonaldK (m / 2 + β + t + k + 1) r ^ 2)) *
    ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m : ℝ) : ℂ)

variable (m) in
/-- **`c₂`** [BDeSS06d, §6.3] (preprint, p. 38): `c₂ = −2i (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−2β−m−1} K_ν(r) K_{ν+1}(r) dr
∫_{S^{m−1}} |P_k(η)|² dS(η)`. -/
def jacobiSpinC2 (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) : ℂ :=
  -2 * Complex.I * (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
    (macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r)) *
    ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : E)))‖ ^ 2 ∂sphereMeasure m : ℝ) : ℂ)

/-- `∫₀^∞ |φ^σ(r)|²/r dr = (2π)^m (2^{β+t+1}/Γ(−β − t))² (I₁ − 2σ I₂)`, `I₁ = ∫ r^{−m−2β−1}(K_ν² + K_{ν+1}²)`,
`I₂ = ∫ r^{−m−2β−1} K_{ν+1}K_ν`. -/
theorem radialKernelConst_jacobiSpinHatSymbol_split {k t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    radialKernelConst (jacobiSpinHatSymbol m σ k t β) = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      ((∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
        (macdonaldK (m / 2 + β + t + k) r ^ 2 + macdonaldK (m / 2 + β + t + k + 1) r ^ 2)) -
        2 * σ * ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
          (macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r)) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_spin ht htβ
  have i3 := integrableOn_rpow_mul_macdonaldK_mul_macdonaldK_spin ht htβ
  rw [radialKernelConst_jacobiSpinHatSymbol hσ]
  congr 1
  rw [← integral_const_mul, ← integral_sub ((i1.add i2).congr_fun (fun r _ => by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi) (i3.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring

/-- **`C^± = (2π)^m (c₁ ∓ i c₂)`** [BDeSS06d, §6.3] (preprint, p. 39). -/
theorem jacobiSpinAdmissibility_eq_c {k t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : CliffordPolynomial m) :
    (jacobiSpinAdmissibility m P k σ t β : ℂ) =
      (2 * π) ^ m * (jacobiSpinC1 m P k t β - σ * Complex.I * jacobiSpinC2 m P k t β) := by
  rw [jacobiSpinAdmissibility, radialKernelConst_jacobiSpinHatSymbol_split ht htβ hσ, jacobiSpinC1, jacobiSpinC2]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## `∫_{Spin(m)} ∫₀^∞ s 𝓕ψ 𝓕ψ† s̄ dr/r ds = c₁ + c₂ η` -/

/-- **`ψ̂ ψ̂† = |P_k(u/|u|)|² (|φ⁺|² P⁺ + |φ⁻|² P⁻)(u)`** when `P_k P̄_k` is scalar [BDeSS06d, §6.3] (preprint, p. 37),
`u ≠ 0`. -/
theorem cliffordHat_mul_dagger_cliffordJacobiWavelet_axial (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {u : E} (hu : u ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) u)) =
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u)))‖ ^ 2 •
        axialC m ((‖jacobiSpinHatSymbol m 1 k t β ‖u‖‖ ^ 2 : ℝ) : ℂ) ((‖jacobiSpinHatSymbol m (-1) k t β ‖u‖‖ ^ 2 : ℝ) : ℂ)
          u := by
  have hBB : cliffordCoordMul (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u))))
      (cliffordDagger m (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u))))) =
      ((‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u)))‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
    apply cliffordCoordMul_dagger_eq_norm_sq_smul
    obtain ⟨r, hr⟩ := hPP (WithLp.ofLp (‖u‖⁻¹ • u))
    exact ⟨r, by rw [cliffordDagger_cliffordC, cliffordCoordMul_cliffordC, hr, map_smul, Complex.coe_smul]⟩
  rw [cliffordHat_cliffordJacobiWavelet_axial hm hP hPm ht htβ hu, cliffordDagger_mul, cliffordCoordMul_assoc,
    ← cliffordCoordMul_assoc (cliffordC m _), hBB, cliffordCoordMul_real_smul_one, ← Complex.coe_smul,
    cliffordCoordMul_smul_right, Complex.coe_smul, cliffordCoordMul_axialC_dagger hu]

/-- **The integral over the scales and rotations** [BDeSS06d, (27)] (preprint, pp. 37–38): with the normalized
transform `𝓕 = (2π)^{−m/2} ̂` and `P_k P̄_k` scalar, for `|η| = 1`,
`∫_{Spin(m)} ∫₀^∞ s 𝓕[ψ](r s̄ηs) 𝓕[ψ](r s̄ηs)† s̄ dr/r ds = c₁ + c₂ η`. -/
theorem integral_spinHaar_cliffordHat_mul_dagger_cliffordJacobiWavelet (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ}
    (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {η : E} (hη : ‖η‖ = 1) :
    ∫ s, (∫ r in Ioi (0 : ℝ), (r⁻¹ * ((2 * π) ^ m)⁻¹) • cliffordSpinConj s (cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η)))))
        ∂spinHaar m =
      jacobiSpinC1 m P k t β • cliffordC m 1 + jacobiSpinC2 m P k t β • cliffordVecCL m η := by
  have hφ1 := radialKernel_jacobiSpinHatSymbol (σ := 1) ht htβ (Or.inl rfl)
  have hφ2 := radialKernel_jacobiSpinHatSymbol (σ := -1) ht htβ (Or.inr rfl)
  have hpt : ∀ s : Spin, ∀ r ∈ Ioi (0 : ℝ), (r⁻¹ * ((2 * π) ^ m)⁻¹) • cliffordSpinConj s (cliffordCoordMul
      (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η))
      (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η)))) =
      (((2 * π) ^ m)⁻¹ * ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm η)))‖ ^ 2 *
        (‖jacobiSpinHatSymbol m 1 k t β r‖ ^ 2 / r)) • heavisidePos m η +
      (((2 * π) ^ m)⁻¹ * ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm η)))‖ ^ 2 *
        (‖jacobiSpinHatSymbol m (-1) k t β r‖ ^ 2 / r)) • heavisideNeg m η := by
    intro s r (hr : 0 < r)
    have hn : ‖r • (spinSandwich s).symm η‖ = r := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, hη, mul_one, Real.norm_of_nonneg hr.le]
    have hu : r • (spinSandwich s).symm η ≠ 0 := by rw [← norm_pos_iff, hn]; exact hr
    have hη' : ‖r • (spinSandwich s).symm η‖⁻¹ • (r • (spinSandwich s).symm η) = (spinSandwich s).symm η := by
      rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [cliffordHat_mul_dagger_cliffordJacobiWavelet_axial hm hP hPm ht htβ hPP hu, hη', hn,
      ContinuousLinearMap.map_smul_of_tower, cliffordSpinConj_axialC, map_smul, LinearIsometryEquiv.apply_symm_apply,
      axialC_scale hr, axialC, Complex.coe_smul, Complex.coe_smul, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 2 <;> field_simp
  have hint : ∀ (c : ℝ) {φ : ℝ → ℂ}, RadialKernel φ → (v : V) →
      Integrable (fun r => (c * (‖φ r‖ ^ 2 / r)) • v) (volume.restrict (Ioi (0 : ℝ))) :=
    fun c φ hφ v => (hφ.integrableOn.const_mul c).smul_const v
  have hr : ∀ s : Spin, ∫ r in Ioi (0 : ℝ), (r⁻¹ * ((2 * π) ^ m)⁻¹) • cliffordSpinConj s (cliffordCoordMul
      (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η))
      (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η)))) =
      ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ((spinSandwich s).symm η)))‖ ^ 2 •
        ((((2 * π) ^ m)⁻¹ * radialKernelConst (jacobiSpinHatSymbol m 1 k t β)) • heavisidePos m η +
          (((2 * π) ^ m)⁻¹ * radialKernelConst (jacobiSpinHatSymbol m (-1) k t β)) • heavisideNeg m η) := fun s => by
    rw [setIntegral_congr_fun measurableSet_Ioi (hpt s), integral_add (hint _ hφ1 _) (hint _ hφ2 _),
      integral_smul_const, integral_smul_const, integral_const_mul, integral_const_mul, smul_add, smul_smul,
      smul_smul, radialKernelConst, radialKernelConst]
    congr 2 <;> ring
  rw [integral_congr_ae (Eventually.of_forall hr), integral_smul_const,
    integral_spinHaar_norm_sq_realize hm hP hPm hη, heavisidePos, heavisideNeg, heavisideC, heavisideC, hη,
    inv_one, one_smul, radialKernelConst_jacobiSpinHatSymbol_split ht htβ (Or.inl rfl),
    radialKernelConst_jacobiSpinHatSymbol_split ht htβ (Or.inr rfl), jacobiSpinC1, jacobiSpinC2, cliffordVecCL_apply]
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  simp only [smul_add, smul_smul, ← Complex.coe_smul]
  match_scalars <;> field_simp <;> ring

end CliffordAnalysis
