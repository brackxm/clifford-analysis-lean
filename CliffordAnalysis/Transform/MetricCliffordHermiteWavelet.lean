/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.MetricCliffordFourier
public import CliffordAnalysis.Transform.MetricCliffordHermite
public import CliffordAnalysis.Transform.CliffordHermiteWaveletSignals

/-!
# The `g`-Clifford–Hermite continuous wavelet transform

[BDeSS06f, §4.2–§4.3]: the `g`-Clifford–Hermite wavelets `ψ_t = H_t e^{−‖x‖²/2}` as Schwartz
functions with values in `ℂ_m` (`metricCliffordHermiteWaveletC hG t`, `ψ_t(x) = ψ_t^{eucl}(Bx)`,
`BᵀB = G`), their `g`-Fourier transform and the continuous wavelet transform they generate.

* `matrixCLE_fourier` — **the change of variables** `𝓕(ψ ∘ A)(ξ) = |det A|⁻¹ 𝓕ψ(A⁻ᵀξ)`, and
  `cliffordWaveletAdmissible_comp` — **admissibility transported**: `ψ ∘ A` is admissible with
  constant `C/(det A)²`;
* `metricCliffordFourier_metricCliffordHermiteWaveletC` — **Lemma 4.3**
  `𝓕_g[ψ_t](y) = (λ₁ ⋯ λₘ)^{−1/2} (−i)ᵗ yᵗ e^{−‖y‖²/2}`;
* `metricCliffordFourier_cliffordWaveletFamily` —
  `𝓕_g[ψ^{a,b}](y) = a^{m/2} e^{−i⟨b, y⟩} 𝓕_g[ψ](ay)`;
* `metricCliffordHermiteTransform_eq_fourier`, `…_eq_fourier_dilate` — (4.3) and (4.4);
* `metricCliffordHermiteAdmissibility` — **`C_t = (2π)ᵐ(t − 1)!/(2 λ₁ ⋯ λₘ)`** (4.5), with the
  admissibility of `ψ_t`, the Parseval formula `[F_t, Q_t] = ⟨f, q⟩` and the isometry
  `L₂(ℝᵐ) → L₂(ℝ₊ × ℝᵐ, C_t^{−1}a^{−(m+1)} da db)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap Matrix Module FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Admissibility under a linear change of variables -/

/-- **`𝓕(ψ ∘ A)(ξ) = |det A|⁻¹ 𝓕ψ(A⁻ᵀξ)`**, mathlib's Fourier transform. -/
theorem fourier_comp_matrixCLE {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0) (ψ : 𝓢(E, V))
    (ξ : E) :
    𝓕 (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ) ξ =
      |A.det|⁻¹ • 𝓕 ψ (WithLp.toLp 2 ((A⁻¹)ᵀ *ᵥ WithLp.ofLp ξ)) := by
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]
  rw [show ⇑(compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ) =
    fun x => ψ (matrixCLE m A hA x) from rfl, cliffordHat_comp_matrixCLE]
  congr 2
  ext i
  simp [mulVec_smul]

/-- **Admissibility is transported**: if `ψ` is admissible with constant `C`, `ψ ∘ A` is admissible
with constant `C/(det A)²`. -/
theorem cliffordWaveletAdmissible_comp {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0)
    {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) :
    CliffordWaveletAdmissible (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ)
      (C / A.det ^ 2) := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hT : ((A⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA
  set L : E → E := fun ξ => WithLp.toLp 2 ((A⁻¹)ᵀ *ᵥ WithLp.ofLp ξ)
  have hL : ∀ (a : ℝ) ξ, L (a • ξ) = a • L ξ := fun a ξ => by
    ext i; simp [L, mulVec_smul]
  have hL0 : ∀ ξ : E, ξ ≠ 0 → L ξ ≠ 0 := fun ξ hξ h => by
    apply hξ
    have h' : (A⁻¹)ᵀ *ᵥ WithLp.ofLp ξ = 0 := by
      have := congrArg WithLp.ofLp h; simpa [L] using this
    have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hT))
    have : WithLp.ofLp ξ = 0 := hinj (h'.trans (mulVec_zero _).symm)
    ext i; simp [this]
  have hF : ∀ (a : ℝ) (ξ : E), 𝓕 (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ) (a • ξ) =
      |A.det|⁻¹ • 𝓕 ψ (a • L ξ) := fun a ξ => by
    rw [fourier_comp_matrixCLE, ← hL]
  have hsq : |A.det|⁻¹ * |A.det|⁻¹ = (A.det ^ 2)⁻¹ := by
    rw [← mul_inv, ← sq, sq_abs]
  have hnorm : ∀ (a : ℝ) (ξ : E), a⁻¹ * ‖𝓕 (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ)
      (a • ξ)‖ ^ 2 = (A.det ^ 2)⁻¹ * (a⁻¹ * ‖𝓕 ψ (a • L ξ)‖ ^ 2) := fun a ξ => by
    rw [hF, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, mul_pow, ← hsq]
    ring
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, ?_⟩
  · have hpt : ∀ a : ℝ, a⁻¹ • cliffordCoordMul
        (𝓕 (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ) (a • ξ))
        (cliffordDagger m (𝓕 (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m A hA) ψ) (a • ξ))) =
        (A.det ^ 2)⁻¹ • (a⁻¹ • cliffordCoordMul (𝓕 ψ (a • L ξ))
          (cliffordDagger m (𝓕 ψ (a • L ξ)))) := fun a => by
      rw [hF, (cliffordDagger m).map_smul, cliffordCoordMul_real_smul_left,
        cliffordCoordMul_real_smul_right,
        smul_smul, smul_smul, smul_smul, ← hsq]
      congr 1
      ring
    simp_rw [hpt]
    rw [integral_smul, hψ.integral_eq _ (hL0 ξ hξ), smul_smul, div_eq_inv_mul]
  · simp_rw [hnorm]
    exact (hψ.integrableOn (L ξ) (hL0 ξ hξ)).const_mul _
  · obtain ⟨D, hD⟩ := hψ.bounded
    refine ⟨(A.det ^ 2)⁻¹ * D, fun ξ hξ => ?_⟩
    simp_rw [hnorm]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hD _ (hL0 ξ hξ)) (by positivity)

/-! ## The wavelets in `ℂ_m` -/

variable {G : Matrix (Fin m) (Fin m) ℝ}

/-- **The `g`-Clifford–Hermite wavelet** `ψ_t ∈ 𝓢(ℝᵐ; ℂ_m)`, `ψ_t(x) = ψ_t^{eucl}(Bx)`. -/
def metricCliffordHermiteWaveletC (hG : G.PosDef) (t : ℕ) : 𝓢(E, V) :=
  compCLMOfContinuousLinearEquiv ℂ (matrixCLE m (metricFactor G) (det_metricFactor_ne_zero hG))
    (cliffordHermiteWaveletC m t)

/-- `ψ_t(x) = H_t(x) e^{−‖x‖²/2}` in `ℂ_m`. -/
theorem metricCliffordHermiteWaveletC_apply (hG : G.PosDef) (t : ℕ) (x : E) :
    metricCliffordHermiteWaveletC hG t x =
      cliffordC m (metricCliffordHermiteWavelet G t (WithLp.ofLp x)) := by
  rw [show metricCliffordHermiteWaveletC hG t x = cliffordHermiteWaveletC m t
    (matrixCLE m (metricFactor G) (det_metricFactor_ne_zero hG) x) from rfl,
    cliffordHermiteWaveletC_apply, matrixCLE_apply, WithLp.ofLp_toLp,
    metricCliffordHermiteWavelet_eq hG]

/-- **`ψ_t ∈ L¹ ∩ L²`**. -/
theorem integrable_memLp_metricCliffordHermiteWaveletC (hG : G.PosDef) (t : ℕ) :
    Integrable (metricCliffordHermiteWaveletC hG t) ∧
      MemLp (metricCliffordHermiteWaveletC hG t) 2 :=
  ⟨(metricCliffordHermiteWaveletC hG t).integrable, (metricCliffordHermiteWaveletC hG t).memLp 2⟩

theorem inv_transpose_mul_metric (hG : G.PosDef) (v : Fin m → ℝ) :
    ((metricFactor G)⁻¹)ᵀ *ᵥ (G *ᵥ v) = metricFactor G *ᵥ v := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  have hGG := metricFactor_transpose_mul_self hG
  have h : ((metricFactor G)⁻¹)ᵀ * G = metricFactor G := by
    calc ((metricFactor G)⁻¹)ᵀ * G = ((metricFactor G)⁻¹)ᵀ * ((metricFactor G)ᵀ * metricFactor G) :=
          by rw [hGG]
      _ = metricFactor G := by
          rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hU, transpose_one,
            Matrix.one_mul]
  rw [mulVec_mulVec, h]

theorem two_pi_rpow_mul_neg :
    ((2 * π) ^ ((m : ℝ) / 2)) * ((2 * π) ^ (-(m : ℝ) / 2)) = 1 := by
  rw [← Real.rpow_add (by positivity), show (m : ℝ) / 2 + -m / 2 = 0 by ring, Real.rpow_zero]

theorem two_pi_rpow_neg_mul_rpow :
    ((2 * π) ^ (-(m : ℝ) / 2)) * ((2 * π) ^ ((m : ℝ) / 2)) = 1 := by
  rw [← Real.rpow_add (by positivity), show -(m : ℝ) / 2 + m / 2 = 0 by ring, Real.rpow_zero]

/-- **Lemma 4.3**: `𝓕_g[ψ_t](y) = (λ₁ ⋯ λₘ)^{−1/2} (−i)ᵗ yᵗ e^{−‖y‖²/2}`, `λ₁ ⋯ λₘ = det G`. -/
theorem metricCliffordFourier_metricCliffordHermiteWaveletC (hm : 0 < m) (hG : G.PosDef) (t : ℕ)
    (y : E) :
    metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y =
      ((((√G.det)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ t *
        (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) •
        cliffordC m (metricVector G (WithLp.ofLp y) ^ t) := by
  rw [metricCliffordFourier_eq_cliffordHat, show ⇑(metricCliffordHermiteWaveletC hG t) =
    fun x => cliffordHermiteWaveletC m t (matrixCLE m (metricFactor G)
      (det_metricFactor_ne_zero hG) x) from rfl, cliffordHat_comp_matrixCLE, WithLp.ofLp_toLp,
    inv_transpose_mul_metric hG, abs_det_metricFactor hG, cliffordHat_cliffordHermiteWaveletC hm,
    WithLp.ofLp_toLp, CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG, ← metricVector_eq_ι,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  have h := two_pi_rpow_neg_mul_rpow (m := m)
  have h' : (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, h, Complex.ofReal_one]
  linear_combination ((((√G.det)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ t *
    (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) * h'

/-- `ψ₀ = e^{−‖x‖²/2}`. -/
theorem metricCliffordHermiteWaveletC_zero (hG : G.PosDef) (x : E) :
    metricCliffordHermiteWaveletC hG 0 x =
      (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) • cliffordC m 1 := by
  rw [metricCliffordHermiteWaveletC_apply, metricCliffordHermiteWavelet,
    (metricCliffordHermite_le_four hG _).1, map_smul, Complex.coe_smul]

/-- **Lemma 4.3, the Gaussian**: `𝓕_g[e^{−‖x‖²/2}](y) = (λ₁ ⋯ λₘ)^{−1/2} e^{−‖y‖²/2}`. -/
theorem metricCliffordFourier_metricGaussianC (hm : 0 < m) (hG : G.PosDef) (y : E) :
    metricCliffordFourier G (fun x => (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) •
        cliffordC m 1) y =
      ((((√G.det)⁻¹ : ℝ) : ℂ) * (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) •
        cliffordC m 1 := by
  rw [show (fun x : E => (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) • cliffordC m 1) =
    metricCliffordHermiteWaveletC hG 0 from funext fun x =>
      (metricCliffordHermiteWaveletC_zero hG x).symm,
    metricCliffordFourier_metricCliffordHermiteWaveletC hm hG, pow_zero, pow_zero, mul_one]

/-- **Lemma 4.3, the first display**: `𝓕_g[ψ_t](y) = (−i)ᵗ yᵗ 𝓕_g[e^{−‖x‖²/2}](y)`. -/
theorem metricCliffordFourier_metricCliffordHermiteWaveletC_eq_mul (hm : 0 < m) (hG : G.PosDef)
    (t : ℕ) (y : E) :
    metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y =
      (-Complex.I) ^ t • cliffordCoordMul (cliffordC m (metricVector G (WithLp.ofLp y) ^ t))
        (metricCliffordFourier G (fun x => (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) •
          cliffordC m 1) y) := by
  rw [metricCliffordFourier_metricGaussianC hm hG,
    metricCliffordFourier_metricCliffordHermiteWaveletC
    hm hG, cliffordCoordMul_smul_right', cliffordCoordMul_cliffordC_one_right, smul_smul]
  congr 1
  ring

/-! ## The family and the transform -/

theorem inner_toLp_mulVec_eq_metricInner (b y : E) :
    ⟪b, WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)⟫ = metricInner G (WithLp.ofLp b) (WithLp.ofLp y) := by
  simp only [metricInner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]

/-- **The `g`-Fourier transform of the family**
`𝓕_g[ψ^{a,b}](y) = a^{m/2} exp(−i⟨b, y⟩) 𝓕_g[ψ](ay)`, `a > 0`. -/
theorem metricCliffordFourier_cliffordWaveletFamily (ψ : E → V) {a : ℝ} (ha : 0 < a) (b y : E) :
    metricCliffordFourier G (cliffordWaveletFamily ψ a b) y =
      (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I *
        metricInner G (WithLp.ofLp b) (WithLp.ofLp y))) • metricCliffordFourier G ψ (a • y)) := by
  have hsc : (WithLp.toLp 2 (G *ᵥ WithLp.ofLp (a • y)) : E) =
      a • WithLp.toLp 2 (G *ᵥ WithLp.ofLp y) := by
    ext i; simp [mulVec_smul]
  rw [metricCliffordFourier_eq_cliffordHat, (cliffordHat_cliffordWaveletFamily ψ ha b _).2,
    metricCliffordFourier_eq_cliffordHat (G := G) ψ (a • y), inner_toLp_mulVec_eq_metricInner, hsc,
    smul_comm ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) (a ^ ((m : ℝ) / 2)),
    smul_comm ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) (Complex.exp _)]

variable (hG : G.PosDef) in
/-- **The `g`-Clifford–Hermite CWT**
`T_t[f](a, b) = F_t(a, b) = ⟨ψ_t^{a,b}, f⟩ = ∫ (ψ_t^{a,b})† f`. -/
def metricCliffordHermiteTransform (t : ℕ) (f : E → V) (a : ℝ) (b : E) : V :=
  cliffordWaveletTransform (metricCliffordHermiteWaveletC hG t) f a b

/-- **The explicit form**
`F_t(a, b) = a^{−m/2} ∫ exp(−‖x − b‖²/(2a²)) (H_t((x − b)/a))† f(x) dx`. -/
theorem metricCliffordHermiteTransform_eq (hG : G.PosDef) (t : ℕ) (f : E → V) (a : ℝ) (b : E) :
    metricCliffordHermiteTransform hG t f a b =
      (a ^ (-(m : ℝ) / 2)) • ∫ x,
        Real.exp (-metricSq G (WithLp.ofLp x - WithLp.ofLp b) / (2 * a ^ 2)) •
        cliffordCoordMul (cliffordC m (cliffordConj (metricCliffordHermite G t
          (a⁻¹ • (WithLp.ofLp x - WithLp.ofLp b))))) (f x) := by
  rw [metricCliffordHermiteTransform, cliffordWaveletTransform, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [cliffordWaveletFamily, metricCliffordHermiteWaveletC_apply,
    metricCliffordHermiteWavelet,
    cliffordPairingC_apply, map_smul, cliffordDagger_cliffordC, cliffordCoordMul_real_smul_left,
    smul_smul, WithLp.ofLp_smul, WithLp.ofLp_sub, metricSq_smul]
  congr 2
  ring_nf


/-- **(4.3)**: `F_t(a, b) = λ₁ ⋯ λₘ ⟨𝓕_g[ψ_t^{a,b}], 𝓕_g[f]⟩`, for a Schwartz signal, `a > 0`. -/
theorem metricCliffordHermiteTransform_eq_fourier (hG : G.PosDef) (t : ℕ) (f : 𝓢(E, V)) {a : ℝ}
    (ha : 0 < a) (b : E) :
    metricCliffordHermiteTransform hG t f a b = G.det • ∫ y, cliffordPairingC m
      (metricCliffordFourier G (cliffordWaveletFamily (metricCliffordHermiteWaveletC hG t) a b) y)
      (metricCliffordFourier G f y) := by
  rw [metricCliffordHermiteTransform, cliffordWaveletTransform]
  exact integral_cliffordPairingC_metricCliffordFourier hG
    (cliffordWaveletFamilySchwartz m (metricCliffordHermiteWaveletC hG t) ha b) f

theorem cliffordPairingC_real_complex_smul (r : ℝ) (e : ℂ) (v w : V) :
    cliffordPairingC m (r • e • v) w = (r : ℂ) • starRingEnd ℂ e • cliffordPairingC m v w := by
  rw [← Complex.coe_smul, cliffordPairingC_smul_left, cliffordPairingC_smul_left,
    Complex.conj_ofReal]

/-- **(4.4)**: `F_t(a, b) = λ₁ ⋯ λₘ a^{m/2} ∫ exp(i⟨b, y⟩) (𝓕_g[ψ_t](ay))† 𝓕_g[f](y) dy
= λ₁ ⋯ λₘ a^{m/2} (2π)^{m/2} 𝓕_g[(𝓕_g[ψ_t](a ·))† 𝓕_g[f]](−b)`. -/
theorem metricCliffordHermiteTransform_eq_fourier_dilate (hG : G.PosDef) (t : ℕ) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) :
    metricCliffordHermiteTransform hG t f a b = (G.det * a ^ ((m : ℝ) / 2) : ℝ) • ∫ y,
        Complex.exp (Complex.I * metricInner G (WithLp.ofLp b) (WithLp.ofLp y)) •
          cliffordPairingC m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))
            (metricCliffordFourier G f y) ∧
      metricCliffordHermiteTransform hG t f a b =
        (G.det * a ^ ((m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2) : ℝ) • metricCliffordFourier G
          (fun y => cliffordPairingC m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t)
            (a • y)) (metricCliffordFourier G f y)) (-b) := by
  have h1 : metricCliffordHermiteTransform hG t f a b = (G.det * a ^ ((m : ℝ) / 2) : ℝ) • ∫ y,
      Complex.exp (Complex.I * metricInner G (WithLp.ofLp b) (WithLp.ofLp y)) •
        cliffordPairingC m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))
          (metricCliffordFourier G f y) := by
    rw [metricCliffordHermiteTransform_eq_fourier hG t f ha b, mul_smul,
      ← integral_smul (a ^ ((m : ℝ) / 2) : ℝ)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [metricCliffordFourier_cliffordWaveletFamily _ ha, cliffordPairingC_real_complex_smul,
      ← Complex.exp_conj, Complex.coe_smul]
    congr 3
    simp [Complex.conj_ofReal]
  refine ⟨h1, ?_⟩
  rw [h1, metricCliffordFourier, smul_smul]
  congr 1
  · rw [mul_assoc, two_pi_rpow_mul_neg, mul_one]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [WithLp.ofLp_neg, show metricInner G (WithLp.ofLp y) (-WithLp.ofLp b) =
      -metricInner G (WithLp.ofLp b) (WithLp.ofLp y) by
        rw [metricInner_symm hG]; simp [metricInner]]
    push_cast
    ring_nf

/-! ## The admissibility constant and the Parseval formula -/

variable (G) in
/-- **The admissibility constant** `C_t = (2π)ᵐ(t − 1)!/(2 λ₁ ⋯ λₘ)` (4.5). -/
def metricCliffordHermiteAdmissibility (t : ℕ) : ℝ := cliffordHermiteAdmissibility m t / G.det

/-- **`ψ_t` is admissible** with constant `C_t`. -/
theorem cliffordWaveletAdmissible_metricCliffordHermiteWaveletC (hm : 0 < m) (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t) :
    CliffordWaveletAdmissible (metricCliffordHermiteWaveletC hG t)
      (metricCliffordHermiteAdmissibility G t) := by
  have h := cliffordWaveletAdmissible_comp (det_metricFactor_ne_zero hG)
    (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm ht)
  rwa [det_metricFactor_sq hG] at h

/-- **(4.5)**: `C_t = (2π)ᵐ/(λ₁ ⋯ λₘ) (t − 1)!/2`. -/
theorem metricCliffordHermiteAdmissibility_eq (hm : 0 < m) (hG : G.PosDef) {t : ℕ} (ht : 1 ≤ t) :
    metricCliffordHermiteAdmissibility G t = (2 * π) ^ m / G.det * ((t - 1).factorial / 2) ∧
      metricCliffordHermiteAdmissibility G t =
        (2 * π) ^ m / (∏ j, metricEigenvalue hG j) * ((t - 1).factorial / 2) := by
  have h : metricCliffordHermiteAdmissibility G t =
      (2 * π) ^ m / G.det * ((t - 1).factorial / 2) := by
    rw [metricCliffordHermiteAdmissibility, cliffordHermiteAdmissibility_eq hm ht]
    ring
  exact ⟨h, by rw [h, det_eq_prod_metricEigenvalue hG]⟩

theorem metricCliffordHermiteAdmissibility_pos (hm : 0 < m) (hG : G.PosDef) {t : ℕ} (ht : 1 ≤ t) :
    0 < metricCliffordHermiteAdmissibility G t :=
  div_pos (cliffordHermiteAdmissibility_pos hm ht) (det_pos_of_posDef hG)

/-- **The Parseval formula** `[F_t, Q_t] = λ₁ ⋯ λₘ ⟨𝓕_g f, 𝓕_g q⟩ = ⟨f, q⟩`,
`[F, Q] = C_t^{−1} ∫∫ F(a, b)† Q(a, b) da/a^{m+1} db`. -/
theorem cliffordWaveletBracket_metricCliffordHermiteTransform (hm : 0 < m) (hG : G.PosDef) {t : ℕ}
    (ht : 1 ≤ t) (f q : 𝓢(E, V)) :
    cliffordWaveletBracket (metricCliffordHermiteAdmissibility G t)
        (metricCliffordHermiteTransform hG t f) (metricCliffordHermiteTransform hG t q) =
      G.det • ∫ y, cliffordPairingC m (metricCliffordFourier G f y) (metricCliffordFourier G q y) ∧
    G.det • ∫ y, cliffordPairingC m (metricCliffordFourier G f y) (metricCliffordFourier G q y) =
      ∫ x, cliffordPairingC m (f x) (q x) := by
  have h := cliffordWaveletBracket_eq hm
    (cliffordWaveletAdmissible_metricCliffordHermiteWaveletC hm hG ht)
    (metricCliffordHermiteAdmissibility_pos hm hG ht).ne' f q
  have h2 := integral_cliffordPairingC_metricCliffordFourier hG f q
  exact ⟨h.trans h2, h2.symm⟩

/-- **The isometry** `T_t : L₂(ℝᵐ) → L₂(ℝ₊ × ℝᵐ, C_t^{−1}a^{−(m+1)} da db)`. -/
def metricCliffordHermiteTransformL2 (hm : 0 < m) (hG : G.PosDef) {t : ℕ} (ht : 1 ≤ t) :
    Lp V 2 (volume : Measure E) →ₗᵢ[ℂ] Lp V 2 (cliffordWaveletMeasure m
      (metricCliffordHermiteAdmissibility G t)) :=
  cliffordWaveletL2 hm (metricCliffordHermiteAdmissibility_pos hm hG ht)
    (cliffordWaveletAdmissible_metricCliffordHermiteWaveletC hm hG ht)

/-- The isometry is given by the transform, almost everywhere. -/
theorem metricCliffordHermiteTransformL2_ae_eq (hm : 0 < m) (hG : G.PosDef) {t : ℕ} (ht : 1 ≤ t)
    (f : Lp V 2 (volume : Measure E)) :
    metricCliffordHermiteTransformL2 hm hG ht f =ᵐ[cliffordWaveletMeasure m
      (metricCliffordHermiteAdmissibility G t)]
        fun p => metricCliffordHermiteTransform hG t f p.1 p.2 :=
  cliffordWaveletL2_ae_eq hm _ _ f


/-! ## The admissibility integrals -/

/-- `xᵗ (xᵗ)† = ‖x‖^{2t}`. -/
theorem metricVector_pow_mul_cliffordConj (hG : G.PosDef) (x : Fin m → ℝ) (t : ℕ) :
    metricVector G x ^ t * cliffordConj (metricVector G x ^ t) =
      (metricSq G x ^ t) • (1 : EuclideanCliffordAlgebra m) := by
  induction t with
  | zero => simp [cliffordConj_one]
  | succ t ih =>
    rw [pow_succ, cliffordConj_mul, metricVector_eq_ι, cliffordConj_ι, ← metricVector_eq_ι,
      mul_assoc, ← mul_assoc (metricVector G x), mul_neg, metricVector_mul_self' hG, neg_smul,
      neg_neg, smul_mul_assoc, one_mul, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm]

/-- **`𝓕_g[ψ_t](y)(𝓕_g[ψ_t](y))† = (λ₁ ⋯ λₘ)^{−1} ‖y‖^{2t} e^{−‖y‖²}`**, radial. -/
theorem metricCliffordFourier_mul_dagger (hm : 0 < m) (hG : G.PosDef) (t : ℕ) (y : E) :
    cliffordCoordMul (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y)
        (cliffordDagger m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y)) =
      ((G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t * Real.exp (-metricSq G (WithLp.ofLp y))) •
        cliffordC m 1 := by
  have hd := det_pos_of_posDef hG
  have hc : ((((√G.det)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ t *
      (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) * starRingEnd ℂ ((((√G.det)⁻¹ : ℝ) : ℂ) *
        (-Complex.I) ^ t * (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) =
      (((G.det)⁻¹ * Real.exp (-metricSq G (WithLp.ofLp y)) : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    congr 1
    simp only [map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_neg, Complex.normSq_I,
      one_pow, mul_one]
    rw [← mul_inv, Real.mul_self_sqrt hd.le, ← Real.exp_add]
    ring_nf
  rw [metricCliffordFourier_metricCliffordHermiteWaveletC hm hG, cliffordDagger_smul,
    cliffordDagger_cliffordC, cliffordCoordMul_smul_left', cliffordCoordMul_smul_right',
    cliffordCoordMul_cliffordC, metricVector_pow_mul_cliffordConj hG, map_smul, smul_smul, hc,
    Complex.coe_smul, smul_smul]
  congr 1
  ring


/-- `∫₀^∞ a⁻¹ (a²s)ᵗ e^{−a²s} da = (t − 1)!/2` for `s > 0`, `t ≥ 1`. -/
theorem integral_inv_mul_pow_mul_exp {s : ℝ} (hs : 0 < s) {t : ℕ} (ht : 1 ≤ t) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ((a ^ 2 * s) ^ t * Real.exp (-(a ^ 2 * s))) =
      (t - 1).factorial / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hpt : ∀ a ∈ Set.Ioi (0 : ℝ), a⁻¹ * ((a ^ 2 * s) ^ (k + 1) * Real.exp (-(a ^ 2 * s))) =
      s ^ (k + 1) * (a ^ (((2 * k + 1 : ℕ)) : ℝ) * Real.exp (-s * a ^ (2 : ℝ))) := fun a ha => by
    have ha : 0 < a := ha
    rw [Real.rpow_natCast, Real.rpow_two, mul_pow, ← pow_mul]
    field_simp
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by
      have : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith) hs]
  have hq : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by push_cast; ring
  have hq' : -(((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1) := by push_cast; ring
  rw [hq, hq', Real.Gamma_nat_eq_factorial, Real.rpow_neg hs.le, show ((k : ℝ) + 1) =
    ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, Nat.add_sub_cancel]
  field_simp

/-- **The integral between brackets**:
`∫₀^∞ 𝓕_g[ψ_t](ay)(𝓕_g[ψ_t](ay))† da/a = (t − 1)!/(2 λ₁ ⋯ λₘ)`
for `y ≠ 0`, `t ≥ 1`. -/
theorem integral_metricCliffordFourier_mul_dagger (hm : 0 < m) (hG : G.PosDef) {t : ℕ}
    (ht : 1 ≤ t) {y : E} (hy : y ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul
        (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))
        (cliffordDagger m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))) =
      ((t - 1).factorial / (2 * G.det) : ℝ) • cliffordC m 1 := by
  have hs : 0 < metricSq G (WithLp.ofLp y) := metricSq_pos hG (fun h => hy (by
    ext i; simp [h]))
  simp_rw [metricCliffordFourier_mul_dagger hm hG, smul_smul, WithLp.ofLp_smul, metricSq_smul]
  rw [integral_smul_const]
  congr 1
  have h := integral_inv_mul_pow_mul_exp hs ht
  rw [show (∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ((G.det)⁻¹ * (a ^ 2 * metricSq G (WithLp.ofLp y)) ^ t *
      Real.exp (-(a ^ 2 * metricSq G (WithLp.ofLp y))))) = (G.det)⁻¹ * ∫ a in Set.Ioi (0 : ℝ),
        a⁻¹ * ((a ^ 2 * metricSq G (WithLp.ofLp y)) ^ t *
          Real.exp (-(a ^ 2 * metricSq G (WithLp.ofLp y)))) by
    rw [← integral_const_mul]; congr 1; funext a; ring, h]
  field_simp

/-- `∫ |ξ|^{2t} e^{−|ξ|²}/|ξ|ᵐ dξ = A_m (t − 1)!/2`, `A_m` the area of `S^{m−1}`. -/
theorem integral_norm_pow_mul_exp_div (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ξ : E, ‖ξ‖ ^ (2 * t) * Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ m =
      (sphereMeasure m).real Set.univ * ((t - 1).factorial / 2) := by
  have hA := (sphereMeasure_real_univ_pos hm).ne'
  have h := cliffordHermiteAdmissibility_eq hm ht
  rw [cliffordHermiteAdmissibility] at h
  have hpt : ∀ ξ : E, ‖cliffordHermiteWaveletFourier m t ξ‖ ^ 2 / ‖ξ‖ ^ m =
      (2 * π) ^ m * (‖ξ‖ ^ (2 * t) * Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ m) := fun ξ => by
    rw [norm_cliffordHermiteWaveletFourier hm, mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * π) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
      show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      ← Real.exp_nat_mul, ← pow_mul]
    push_cast
    ring_nf
  simp_rw [hpt] at h
  rw [integral_const_mul] at h
  have h2pi : (0 : ℝ) < (2 * π) ^ m := by positivity
  field_simp at h
  linarith [h]

theorem metricSq_eq_norm_sq (hG : G.PosDef) (y : E) :
    metricSq G (WithLp.ofLp y) =
      ‖matrixCLE m (metricFactor G) (det_metricFactor_ne_zero hG) y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, matrixCLE_apply,
    metricSq_eq_dotProduct hG]
  simp

/-- **(4.5)**, the area of the unit sphere `S^{m−1} = {‖ω‖ = 1}` read through the Leray form,
`∫_{S^{m−1}} L(ω, dω) = A_m/√(λ₁ ⋯ λₘ)`:
`C_t = (2π)ᵐ/A_m ∫ 𝓕_g[ψ_t](𝓕_g[ψ_t])†/‖y‖ᵐ dy = (2π)ᵐ(t − 1)!/(2 λ₁ ⋯ λₘ)`. -/
theorem metricCliffordHermiteAdmissibility_eq_integral (hm : 0 < m) (hG : G.PosDef) {t : ℕ}
    (ht : 1 ≤ t) :
    (2 * π) ^ m / ((sphereMeasure m).real Set.univ / √G.det) * ∫ y : E,
        (G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t * Real.exp (-metricSq G (WithLp.ofLp y)) /
          √(metricSq G (WithLp.ofLp y)) ^ m = metricCliffordHermiteAdmissibility G t := by
  have hd := det_pos_of_posDef hG
  have hA := (sphereMeasure_real_univ_pos hm).ne'
  have hfun : (fun y : E => (G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t *
      Real.exp (-metricSq G (WithLp.ofLp y)) / √(metricSq G (WithLp.ofLp y)) ^ m) =
      fun y => (fun ξ : E => (G.det)⁻¹ * (‖ξ‖ ^ (2 * t) * Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ m))
        (matrixCLE m (metricFactor G) (det_metricFactor_ne_zero hG) y) :=
    funext fun y => by
      simp only [metricSq_eq_norm_sq hG, Real.sqrt_sq (norm_nonneg _), pow_mul]
      ring
  rw [hfun, integral_comp_matrixCLE (det_metricFactor_ne_zero hG)
    (fun ξ : E => (G.det)⁻¹ * (‖ξ‖ ^ (2 * t) * Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ m)),
    integral_const_mul, integral_norm_pow_mul_exp_div hm ht,
    abs_det_metricFactor hG, (metricCliffordHermiteAdmissibility_eq hm hG ht).1, smul_eq_mul]
  have hs := Real.sqrt_pos.2 hd
  field_simp

/-- **(4.5) with `A_m` the Euclidean area** `2π^{m/2}/Γ(m/2)` of the unit sphere of `ℝᵐ`: the
middle expression is `C_t/√(λ₁ ⋯ λₘ)`, not `C_t` unless `λ₁ ⋯ λₘ = 1`. -/
theorem metricCliffordHermiteAdmissibility_euclidean_area (hm : 0 < m) (hG : G.PosDef) {t : ℕ}
    (ht : 1 ≤ t) :
    (2 * π) ^ m / (sphereMeasure m).real Set.univ * ∫ y : E,
        (G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t * Real.exp (-metricSq G (WithLp.ofLp y)) /
          √(metricSq G (WithLp.ofLp y)) ^ m =
      metricCliffordHermiteAdmissibility G t / √G.det := by
  have h := metricCliffordHermiteAdmissibility_eq_integral hm hG ht
  have hs := Real.sqrt_pos.2 (det_pos_of_posDef hG)
  rw [← h, div_div_eq_mul_div]
  field_simp

/-! ## The `g`-Fourier transform on `L²` -/

variable {G : Matrix (Fin m) (Fin m) ℝ}

/-- `𝓕_g[f]` as a Schwartz function, `f ∈ 𝓢(ℝᵐ; ℂ_m)`. -/
def metricCliffordFourierSchwartz (hG : G.PosDef) : 𝓢(E, V) →ₗ[ℂ] 𝓢(E, V) :=
  (compCLMOfContinuousLinearEquiv ℂ (matrixCLE m G (det_pos_of_posDef hG).ne')).toLinearMap ∘ₗ
    (unitaryFourier E V).toLinearMap

theorem metricCliffordFourierSchwartz_apply (hG : G.PosDef) (f : 𝓢(E, V)) (y : E) :
    metricCliffordFourierSchwartz hG f y = metricCliffordFourier G f y := by
  rw [metricCliffordFourier_eq_unitaryFourier]
  rfl

/-- `∫ ‖𝓕_g f‖² = (det G)⁻¹ ∫ ‖f‖²`. -/
theorem integral_norm_sq_metricCliffordFourier (hG : G.PosDef) (f : 𝓢(E, V)) :
    ∫ y, ‖metricCliffordFourier G f y‖ ^ 2 = (G.det)⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  have hdet := (det_pos_of_posDef hG).ne'
  have h := integral_comp_matrixCLE hdet (fun u => ‖unitaryFourier E V f u‖ ^ 2)
  simp only [matrixCLE_apply] at h
  simp_rw [metricCliffordFourier_eq_unitaryFourier]
  rw [h, integral_norm_sq_unitaryFourier, abs_of_pos (det_pos_of_posDef hG), smul_eq_mul]

/-- The isometry `f ↦ √det G 𝓕_g f` on Schwartz functions, into `L²`. -/
def metricCliffordFourierSchwartzL2 (hG : G.PosDef) : 𝓢(E, V) →ₗ[ℂ] Lp V 2 (volume : Measure E) :=
  (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap ∘ₗ
    (((√G.det : ℝ) : ℂ) • metricCliffordFourierSchwartz hG)

theorem norm_metricCliffordFourierSchwartzL2 (hG : G.PosDef) (f : 𝓢(E, V)) :
    ‖metricCliffordFourierSchwartzL2 hG f‖ = ‖SchwartzMap.toLpCLM ℂ V 2 volume f‖ := by
  have hd := det_pos_of_posDef hG
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), metricCliffordFourierSchwartzL2,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
    SchwartzMap.toLpCLM_apply, norm_toLp_two_sq, norm_toLp_two_sq]
  simp only [LinearMap.smul_apply, smul_apply, norm_smul, mul_pow,
    metricCliffordFourierSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hd.le]
  rw [integral_const_mul, integral_norm_sq_metricCliffordFourier hG, ← mul_assoc,
    mul_inv_cancel₀ hd.ne', one_mul]

variable (G) in
/-- **The `g`-Fourier transform on `L²(ℝᵐ; ℂ_m)`**, the continuous extension of `𝓕_g` from the
Schwartz functions. -/
def metricCliffordFourierL2 (hG : G.PosDef) :
    Lp V 2 (volume : Measure E) →L[ℂ] Lp V 2 (volume : Measure E) :=
  (((√G.det)⁻¹ : ℝ) : ℂ) • ((metricCliffordFourierSchwartzL2 hG).extendOfIsometry
    (e := (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap) denseRange_toLpCLM_complex
    (norm_metricCliffordFourierSchwartzL2 hG)).toContinuousLinearMap

/-- `𝓕_g` on `L²` extends `𝓕_g` on Schwartz functions. -/
theorem metricCliffordFourierL2_toLp (hG : G.PosDef) (f : 𝓢(E, V)) :
    metricCliffordFourierL2 G hG (f.toLp 2) = (metricCliffordFourierSchwartz hG f).toLp 2 := by
  have hd := det_pos_of_posDef hG
  have h := LinearMap.extendOfIsometry_eq (f := metricCliffordFourierSchwartzL2 hG)
    (e := (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap) denseRange_toLpCLM_complex
    (norm_metricCliffordFourierSchwartzL2 hG) f
  rw [metricCliffordFourierL2, smul_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [show f.toLp 2 volume = (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap f from rfl, h,
    metricCliffordFourierSchwartzL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    SchwartzMap.toLpCLM_apply, LinearMap.smul_apply,
    show (((√G.det : ℝ) : ℂ) • metricCliffordFourierSchwartz hG f).toLp 2 volume =
      ((√G.det : ℝ) : ℂ) • (metricCliffordFourierSchwartz hG f).toLp 2 volume from
        map_smul (SchwartzMap.toLpCLM ℂ V 2 volume) _ _, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', Complex.ofReal_one, one_smul]

/-- **The Parseval formula (2.9) on `L²`**: `‖f‖² = λ₁ ⋯ λₘ ‖𝓕_g f‖²` and
`⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g f, 𝓕_g h⟩`. -/
theorem metricCliffordFourierL2_parseval (hG : G.PosDef) (f h : Lp V 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = G.det * ‖metricCliffordFourierL2 G hG f‖ ^ 2 ∧
      inner ℂ f h = (G.det : ℂ) * inner ℂ (metricCliffordFourierL2 G hG f)
        (metricCliffordFourierL2 G hG h) := by
  have hd := det_pos_of_posDef hG
  set T := (metricCliffordFourierSchwartzL2 hG).extendOfIsometry
    (e := (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap) denseRange_toLpCLM_complex
    (norm_metricCliffordFourierSchwartzL2 hG)
  have hF : ∀ u, metricCliffordFourierL2 G hG u = (((√G.det)⁻¹ : ℝ) : ℂ) • T u := fun u => rfl
  constructor
  · rw [hF, norm_smul, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hd)), mul_pow, inv_pow, Real.sq_sqrt hd.le]
    field_simp
  · rw [hF, hF, inner_smul_left, inner_smul_right, LinearIsometry.inner_map_map,
      Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_assoc, ← mul_inv, Real.mul_self_sqrt hd.le, mul_inv_cancel₀ hd.ne', Complex.ofReal_one,
      one_mul]

end CliffordAnalysis
