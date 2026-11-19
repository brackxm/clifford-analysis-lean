/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.QuaternionHermiteWavelet
public import ClassicalAnalysis.Fourier.HaarScaling
public import ClassicalAnalysis.Calculus.QuaternionIntegral

/-!
# The Parseval formula of the `ℍ`-Hermite continuous wavelet transform

[BDeSSqh, §5.3] rewrites the `ℍ`-Hermite transform `F_n(a, b) = ∫ \overline{ψ_n^{a,b}} F` (7) in terms
of the Fourier transform, introduces the inner product
`[F_n, G_n] = C_n^{−1} ∫_{ℝ³} ∫₀^∞ \overline{F_n(a, b)} G_n(a, b) da/a⁴ dV(b)`, shows
`[F_n, G_n] = (2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩` (`⟨F, G⟩ = ∫ F̄ G`) under the admissibility condition
`∫₀^∞ ψ̂_n(a u) \overline{ψ̂_n}(a u) da/a = C_n`, computes `C_n = (2π)³ (n − 1)!/2`, and states the
reconstruction (8).  Here all of it is proved for `ℍ`-valued Schwartz signals, with the full
quaternion-valued pairing, by the source's own route.

## Proof

* Complex quaternions are handled in their complex coordinates `ℂ⁴` (`quaternionToCoordC`,
  `ClassicalAnalysis/Algebra/ComplexQuaternion.lean`), where
  the quaternion product is a continuous bilinear map (`quaternionMulC`) and `(p, q) ↦ p̄ q` a
  continuous sesquilinear one (`quaternionPairingC`), so that mathlib's convolution theorem and its
  Plancherel theorem for sesquilinear forms (`integral_sesq_fourier_fourier`) apply;
* in `b`, `F_n(a, ·) = a^{−3/2} Φ_a ⋆ F` for `Φ_a = ψ_n(·/a)` and the quaternion product
  (`quaternionCoordC_quaternionHermiteCWT`), using `ψ̄_n(y) = ψ_n(−y)`;
* `Φ̂_a(ξ) = a³ ψ̂_n(2πaξ)` is a complex number times a real quaternion, so
  `\overline{Φ̂_a F̂} Φ̂_a Ĝ = |Φ̂_a|² \overline{F̂} Ĝ` (`quaternionPairingC_quaternionMulC_smul`): the
  scalar `ψ̂_n \overline{ψ̂_n}` is what makes the noncommutative pairing go through;
* the scale integral is the Gamma integral `reconstructionKernel` of
  `Spherical/CliffordHermiteReconstruction.lean`, and Fubini and Plancherel once more give `C_n ⟨F, G⟩`.

## Main results

* `quaternionToComplex_quaternionHermiteCWT_eq_fourier`, `quaternionToComplex_quaternionHermiteCWT_eq_exp`,
  `quaternionToComplex_quaternionHermiteCWT_eq_quaternionFourierC` — the three Fourier forms of `F_n(a, b)`;
* `quaternionFourier_mul_quaternionConjC`, `quaternionFourier_mul_quaternionConjC_linearIsometryEquiv` —
  `ψ̂_n(ξ) \overline{ψ̂_n}(ξ) = (2π)³ |ξ|^{2n} e^{−|ξ|²}`, a scalar invariant under `O(3)`;
* `quaternionIntegralC_inv_smul_quaternionFourier_mul_quaternionConjC` — **the admissibility condition**
  `∫₀^∞ ψ̂_n(a u) \overline{ψ̂_n}(a u) da/a = C_n` for every `u ≠ 0`, `C_n = cliffordHermiteAdmissibility 3 n`,
  and `quaternionHermiteAdmissibility_eq_integral_Ioi`, `quaternionHermiteAdmissibility_eq_integral`,
  `quaternionHermiteAdmissibility_eq_integral_zpow` — the source's chain for `C_n`, ending in
  `cliffordHermiteAdmissibility_eq` (`C_n = (2π)³ (n − 1)!/2`);
* `quaternionIntegralC_conjC_quaternionFourier_mul` — Plancherel `(2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩`;
* `integral_quaternionHermiteCWT_star_mul`, `integral_integral_quaternionHermiteCWT_star_mul` — **the
  Parseval formula** `∫∫ \overline{F_n} G_n da/a⁴ dV(b) = C_n ⟨F, G⟩`, in both orders of integration;
  `quaternionHermiteCWTInner` (`[F_n, G_n]`), `quaternionHermiteCWTInner_eq` (`[F_n, G_n] = ⟨F, G⟩`),
  `quaternionToComplex_quaternionHermiteCWTInner`, and the two intermediate lines of the source's chain
  `quaternionToComplex_quaternionHermiteCWTInner_eq_fourierC`,
  `quaternionToComplex_quaternionHermiteCWTInner_eq_integral_fourier`;
* `integrable_inv_mul_norm_sq_quaternionHermiteCWT`, `integral_integral_inv_mul_norm_sq_quaternionHermiteCWT`
  — the transform maps into `L²((0, ∞) × ℝ³, C_n^{−1} a^{−4})` isometrically;
* `exists_not_ae_eq_quaternionHermiteCWT` — it is not onto: the transforms are continuous
  (`continuousOn_quaternionHermiteCWT`), an indicator is not;
* `quaternionHermiteCWT_reconstruction` — **the reconstruction (8), weak form**
  `C_n^{−1} ∫∫ ⟨G, ψ_n^{a,b}⟩ F_n(a, b) da/a⁴ dV(b) = ⟨G, F⟩`, and
  `quaternionScaleInner_star_quaternionHermiteWaveletFamily` — its second line.

## Reading

The signals are `ℍ`-valued Schwartz functions, where the source takes `F, G ∈ L²(ℝ³)`.  The
integrals over `ℝ³` of complex-quaternion-valued functions are taken coordinatewise
(`quaternionIntegralC`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℂ (Fin 4)

/-! ## Schwartz signals in complex coordinates -/

/-- An `ℍ`-valued Schwartz function in complex coordinates. -/
def quaternionSchwartzC (f : 𝓢(E3, Quaternion ℝ)) : 𝓢(E3, E4) :=
  postcompCLM (𝕜 := ℝ) quaternionCoordCLM f

theorem quaternionSchwartzC_apply (f : 𝓢(E3, Quaternion ℝ)) (x : E3) :
    quaternionSchwartzC f x = quaternionCoordC (f x) := rfl

/-- **The two Fourier transforms**: mathlib's `𝓕 g(ξ) = ∫ e^{−2πi⟨x, ξ⟩} g(x) dx` is the source's
`Ĝ(u) = ∫ e^{−i⟨x, u⟩} G(x) dV(x)` at `u = 2πξ`, in coordinates. -/
theorem fourier_eq_quaternionFourier {g : 𝓢(E3, E4)} {G : EuclideanPoint 3 → Quaternion ℝ}
    (hg : ∀ x, g x = quaternionCoordC (G (WithLp.ofLp x))) (ξ : E3) :
    𝓕 g ξ = quaternionToCoordC (quaternionFourier G ((2 * π) • ξ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', quaternionFourier, quaternionToCoordC_quaternionOfCoordC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hg, real_inner_smul_right]
  congr 1
  push_cast
  ring_nf

/-- The dilated wavelet `Φ_a(y) = ψ_n(y/a)` in complex coordinates. -/
def quaternionHermiteWaveletDilate (n : ℕ) {a : ℝ} (ha : 0 < a) : 𝓢(E3, E4) :=
  schwartzDilation E3 E4 a⁻¹ (inv_ne_zero ha.ne') (quaternionSchwartzC (quaternionHermiteWaveletSchwartz n))

theorem quaternionHermiteWaveletDilate_apply (n : ℕ) {a : ℝ} (ha : 0 < a) (y : E3) :
    quaternionHermiteWaveletDilate n ha y =
      quaternionCoordC (quaternionHermiteWavelet n (a⁻¹ • WithLp.ofLp y)) := by
  rw [quaternionHermiteWaveletDilate, schwartzDilation_apply, quaternionSchwartzC_apply,
    quaternionHermiteWaveletSchwartz_apply, WithLp.ofLp_smul]

/-- `𝓕Φ_a(ξ) = a³ ψ̂_n(2πaξ)`. -/
theorem fourier_quaternionHermiteWaveletDilate (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : E3) :
    𝓕 (quaternionHermiteWaveletDilate n ha) ξ =
      quaternionToCoordC
        ((((a ^ 3 * (2 * π) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ n *
            (Real.exp (-euclideanNormSq (WithLp.ofLp (a • (2 * π) • ξ)) / 2) : ℂ)) •
          quaternionToComplex (pureQuaternion (WithLp.ofLp (a • (2 * π) • ξ)) ^ n)) := by
  rw [fourier_eq_quaternionFourier (G := fun y => (1 : ℝ) • quaternionHermiteWavelet n (a⁻¹ • (y - 0)))
    (fun x => by simp only [quaternionHermiteWaveletDilate_apply, sub_zero, one_smul]),
    quaternionFourier_smul_dilate_translate _ _ ha,
    quaternionFourier_quaternionHermiteWavelet, smul_smul]
  congr 2
  simp only [WithLp.toLp_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    mul_one, one_mul]
  push_cast
  ring

/-! ## The transform as a convolution -/

/-- **The transform in `b` is a convolution**: `F_n(a, b) = a^{−3/2} (Φ_a ⋆ F)(b)`, the product the
quaternion product, using `ψ̄_n(y) = ψ_n(−y)`. -/
theorem quaternionCoordC_quaternionHermiteCWT (n : ℕ) {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(E3, Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (b : E3) :
    quaternionCoordC (quaternionHermiteCWT F n a (WithLp.ofLp b)) =
      (a ^ (-(3 : ℝ) / 2)) • SchwartzMap.convolution quaternionMulC (quaternionHermiteWaveletDilate n ha)
        (quaternionSchwartzC f) b := by
  rw [quaternionHermiteCWT, ← integral_euclideanSpaceEquiv, quaternionCoordC_integral,
    SchwartzMap.convolution_apply, MeasureTheory.convolution_def, ← integral_smul]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [quaternionCoordC_mul, hF, ContinuousLinearEquiv.symm_apply_apply, quaternionHermiteWaveletFamily,
    Quaternion.star_smul, star_quaternionHermiteWavelet, map_smul, sub_sub_cancel,
    quaternionHermiteWaveletDilate_apply, quaternionSchwartzC_apply, ContinuousLinearMap.map_smul_of_tower,
    FunLike.coe_smul, Pi.smul_apply]
  congr 5
  change -(a⁻¹ • (WithLp.ofLp y - WithLp.ofLp b)) = a⁻¹ • WithLp.ofLp (b - y)
  rw [WithLp.ofLp_sub, ← smul_neg, neg_sub]

/-- **Plancherel in `b`**: for fixed `a > 0`,
`∫ F̄_n(a, b) G_n(a, b) db = a^{−3} ∫ \overline{Φ̂_a F̂} Φ̂_a Ĝ`, in coordinates. -/
theorem integral_quaternionCoordC_star_mul_quaternionHermiteCWT (n : ℕ) {a : ℝ} (ha : 0 < a)
    {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    ∫ b, quaternionCoordC (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) =
      ((a ^ 3)⁻¹ : ℝ) • ∫ ξ, quaternionPairingC
        (quaternionMulC (𝓕 (quaternionHermiteWaveletDilate n ha) ξ) (𝓕 (quaternionSchwartzC f) ξ))
        (quaternionMulC (𝓕 (quaternionHermiteWaveletDilate n ha) ξ) (𝓕 (quaternionSchwartzC g) ξ)) := by
  set Φ := quaternionHermiteWaveletDilate n ha
  have hs : a ^ (-(3 : ℝ) / 2) * a ^ (-(3 : ℝ) / 2) = (a ^ 3)⁻¹ := by
    rw [← Real.rpow_add ha, show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  rw [← integral_euclideanSpaceEquiv]
  have hpt : ∀ b : E3, quaternionCoordC (star (quaternionHermiteCWT F n a (euclideanSpaceEquiv 3 b)) *
      quaternionHermiteCWT G n a (euclideanSpaceEquiv 3 b)) =
        ((a ^ 3)⁻¹ : ℝ) • quaternionPairingC (SchwartzMap.convolution quaternionMulC Φ (quaternionSchwartzC f) b)
          (SchwartzMap.convolution quaternionMulC Φ (quaternionSchwartzC g) b) := fun b => by
    rw [quaternionCoordC_star_mul]
    change quaternionPairingC (quaternionCoordC (quaternionHermiteCWT F n a (WithLp.ofLp b)))
      (quaternionCoordC (quaternionHermiteCWT G n a (WithLp.ofLp b))) = _
    rw [quaternionCoordC_quaternionHermiteCWT n ha f hF, quaternionCoordC_quaternionHermiteCWT n ha g hG,
      quaternionPairingC_real_smul, hs]
  simp_rw [hpt]
  rw [integral_smul, ← integral_sesq_fourier_fourier _ _ quaternionPairingC]
  simp only [fourier_convolution, pairing_apply_apply]

/-! ## The scale kernel -/

/-- `|x|² = |x|²` for the pure quaternion `x`. -/
theorem normSq_pureQuaternion (w : EuclideanPoint 3) : Quaternion.normSq (pureQuaternion w) = euclideanNormSq w := by
  rw [Quaternion.normSq_def', euclideanNormSq, Fin.sum_univ_three]
  simp [pureQuaternion]

/-- `|xⁿ| = |x|ⁿ` for the pure quaternion `x`, squared. -/
theorem normSq_pureQuaternion_pow (w : EuclideanPoint 3) (n : ℕ) :
    Quaternion.normSq (pureQuaternion w ^ n) = euclideanNormSq w ^ n := by
  rw [map_pow, normSq_pureQuaternion]

/-- **The kernel of the scale integral**: `a^{−3} |Φ̂_a(ξ)|² a^{−4} = (2π)³ k(a, ξ)`, `k` the kernel
`(2π)^{2n} |ξ|^{2n} a^{2n−1} e^{−4π²|ξ|²a²}` of `Spherical/CliffordHermiteReconstruction.lean`. -/
theorem quaternionHermiteWavelet_scaleKernel {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ξ : E3) :
    (a ^ 3)⁻¹ * (‖(((a ^ 3 * (2 * π) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ n *
            (Real.exp (-euclideanNormSq (WithLp.ofLp (a • (2 * π) • ξ)) / 2) : ℂ))‖ ^ 2 *
        Quaternion.normSq (pureQuaternion (WithLp.ofLp (a • (2 * π) • ξ)) ^ n)) / a ^ 4 =
      (2 * π) ^ 3 * reconstructionKernel 3 n a ξ := by
  have hX : euclideanNormSq (WithLp.ofLp (a • (2 * π) • ξ)) = (2 * π * a) ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← norm_sq_eq_euclideanNormSq_ofLp, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (by positivity)]
    ring
  rw [normSq_pureQuaternion_pow, hX, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (Real.exp_pos _), reconstructionKernel]
  have h3 : ((2 * π) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * π) ^ 3 := by
    rw [← Real.rpow_natCast ((2 * π) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have he : Real.exp (-((2 * π * a) ^ 2 * ‖ξ‖ ^ 2) / 2) ^ 2 = Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ha2 : a ^ (2 * n) = a ^ (2 * n - 1) * a := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  have key : ∀ e : ℝ, e ^ 2 = Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2) →
      (a ^ 3)⁻¹ * ((a ^ 3 * (2 * π) ^ ((3 : ℝ) / 2) * e) ^ 2 * ((2 * π * a) ^ 2 * ‖ξ‖ ^ 2) ^ n) / a ^ 4 =
        (2 * π) ^ 3 * ((2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) *
          (a ^ (2 * n - 1) * Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2))) := by
    intro e he'
    have hk : ((2 * π * a) ^ 2 * ‖ξ‖ ^ 2) ^ n = (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) * (a ^ (2 * n - 1) * a) := by
      rw [← ha2]; simp only [mul_pow, ← pow_mul]; ring
    rw [hk, mul_pow, mul_pow, h3, he']
    have hane : a ≠ 0 := ha.ne'
    field_simp
  exact key _ he

/-- For fixed `a > 0`: `a^{−4} ∫ F̄_n(a, b) G_n(a, b) db = ∫ (2π)³ k(a, ξ) \overline{F̂(ξ)} Ĝ(ξ) dξ`, in
coordinates and with mathlib's Fourier transform. -/
theorem smul_integral_quaternionCoordC_star_mul_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 0 < a) {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    (a ^ 4)⁻¹ • ∫ b, quaternionCoordC (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) =
      ∫ ξ, ((2 * π) ^ 3 * reconstructionKernel 3 n a ξ) •
        quaternionPairingC (𝓕 (quaternionSchwartzC f) ξ) (𝓕 (quaternionSchwartzC g) ξ) := by
  rw [integral_quaternionCoordC_star_mul_quaternionHermiteCWT n ha f g hF hG, smul_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_quaternionHermiteWaveletDilate, quaternionPairingC_quaternionMulC_smul, Complex.coe_smul,
    smul_smul, ← quaternionHermiteWavelet_scaleKernel hn ha ξ]
  congr 1
  ring

/-- The integrand `(2π)³ k(a, ξ) \overline{F̂(ξ)} Ĝ(ξ)` of the scale–frequency integral. -/
def quaternionHermiteScaleIntegrand (n : ℕ) (f g : 𝓢(E3, Quaternion ℝ)) (a : ℝ) (ξ : E3) : E4 :=
  ((2 * π) ^ 3 * reconstructionKernel 3 n a ξ) •
    quaternionPairingC (𝓕 (quaternionSchwartzC f) ξ) (𝓕 (quaternionSchwartzC g) ξ)

/-- The scale–frequency integrand is integrable on `(0, ∞) × ℝ³`. -/
theorem integrable_quaternionHermiteScaleIntegrand {n : ℕ} (hn : 1 ≤ n) (f g : 𝓢(E3, Quaternion ℝ)) :
    Integrable (Function.uncurry (quaternionHermiteScaleIntegrand n f g))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  set φ : E3 → E4 := fun ξ => quaternionPairingC (𝓕 (quaternionSchwartzC f) ξ) (𝓕 (quaternionSchwartzC g) ξ)
  set c : ℝ := (2 * π) ^ 3
  have hφc : Continuous φ :=
    (quaternionPairingC.continuous.comp (𝓕 (quaternionSchwartzC f)).continuous).clm_apply
      (𝓕 (quaternionSchwartzC g)).continuous
  have hK : Continuous fun p : ℝ × E3 => reconstructionKernel 3 n p.1 p.2 := by
    unfold reconstructionKernel; fun_prop
  have hmeas : AEStronglyMeasurable (Function.uncurry (quaternionHermiteScaleIntegrand n f g))
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
    ((continuous_const.mul hK).smul (hφc.comp continuous_snd)).aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [(volume : Measure E3).ae_ne 0] with ξ hξ
    exact ((integrableOn_reconstructionKernel n hξ).const_mul c).smul_const (φ ξ)
  · have hb : ∀ᵐ ξ : E3 ∂volume, ∫ a in Set.Ioi (0 : ℝ),
        ‖Function.uncurry (quaternionHermiteScaleIntegrand n f g) (a, ξ)‖ = ‖φ ξ‖ * (c * (Real.Gamma n / 2)) := by
      filter_upwards [(volume : Measure E3).ae_ne 0] with ξ hξ
      rw [← integral_reconstructionKernel hn hξ, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      simp only [Function.uncurry_apply_pair, quaternionHermiteScaleIntegrand, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity [reconstructionKernel_nonneg n ha ξ] :
        (0 : ℝ) ≤ (2 * π) ^ 3 * reconstructionKernel 3 n a ξ)]
      ring
    refine Integrable.congr ?_ (hb.mono fun ξ h => h.symm)
    refine Integrable.mul_const ?_ _
    set C := ‖(quaternionPairingC : E4 →L⋆[ℂ] E4 →L[ℂ] E4)‖ * SchwartzMap.seminorm ℝ 0 0 (𝓕 (quaternionSchwartzC f))
    refine ((𝓕 (quaternionSchwartzC g)).integrable.norm.const_mul C).mono' hφc.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_norm]
    refine (quaternionPairingC.le_opNorm₂ _ _).trans ?_
    simp only [C]
    gcongr
    exact SchwartzMap.norm_le_seminorm ℝ _ ξ

/-- `∫₀^∞ (2π)³ k(a, ξ) da \overline{F̂(ξ)} Ĝ(ξ) = C_n \overline{F̂(ξ)} Ĝ(ξ)` for `ξ ≠ 0`. -/
theorem integral_quaternionHermiteScaleIntegrand {n : ℕ} (hn : 1 ≤ n) (f g : 𝓢(E3, Quaternion ℝ)) {ξ : E3}
    (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), quaternionHermiteScaleIntegrand n f g a ξ =
      cliffordHermiteAdmissibility 3 n •
        quaternionPairingC (𝓕 (quaternionSchwartzC f) ξ) (𝓕 (quaternionSchwartzC g) ξ) := by
  simp only [quaternionHermiteScaleIntegrand]
  rw [integral_smul_const, integral_const_mul, integral_reconstructionKernel hn hξ,
    cliffordHermiteAdmissibility_eq (by norm_num) hn]
  congr 1
  have hG' : Real.Gamma n = (n - 1).factorial := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; ring, Real.Gamma_nat_eq_factorial]
  rw [hG']
  ring

/-- `∫ \overline{F̂} Ĝ = ∫ F̄ G` in coordinates, mathlib's Fourier transform. -/
theorem integral_quaternionPairingC_fourier {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    ∫ ξ, quaternionPairingC (𝓕 (quaternionSchwartzC f) ξ) (𝓕 (quaternionSchwartzC g) ξ) =
      quaternionCoordC (∫ x, star (F x) * G x) := by
  rw [integral_sesq_fourier_fourier, ← integral_euclideanSpaceEquiv, quaternionCoordC_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [quaternionCoordC_star_mul, hF, hG, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The `a`-integrand `a^{−4} ∫ F̄_n(a, b) G_n(a, b) db` is integrable on `(0, ∞)`. -/
theorem integrableOn_smul_integral_star_mul_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n)
    {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    IntegrableOn (fun a : ℝ => (a ^ 4)⁻¹ •
      ∫ b, star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) (Set.Ioi 0) := by
  have h := (integrable_quaternionHermiteScaleIntegrand hn f g).integral_prod_left
  have hc : IntegrableOn (fun a : ℝ => quaternionCoordC ((a ^ 4)⁻¹ •
      ∫ b, star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b)) (Set.Ioi 0) := by
    refine h.congr ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_)
    dsimp only
    rw [map_smul, quaternionCoordC_integral, smul_integral_quaternionCoordC_star_mul_quaternionHermiteCWT hn ha f g
      hF hG]
    rfl
  have h2 := quaternionReCLM.integrable_comp hc
  simp only [quaternionReCLM_quaternionCoordC] at h2
  exact h2

/-- **The Parseval formula of the `ℍ`-Hermite continuous wavelet transform** [BDeSSqh, §5.3]: for
`ℍ`-valued Schwartz signals `F`, `G` on `ℝ³` and `n ≥ 1`,
`∫₀^∞ (∫_{ℝ³} \overline{F_n(a, b)} G_n(a, b) dV(b)) da/a⁴ = C_n ∫ F̄ G`,
`C_n = (2π)³ (n − 1)!/2` the admissibility constant. -/
theorem integral_quaternionHermiteCWT_star_mul {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ • ∫ b, star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b =
      cliffordHermiteAdmissibility 3 n • ∫ x, star (F x) * G x := by
  have h1 : ∀ a ∈ Set.Ioi (0 : ℝ), quaternionCoordC ((a ^ 4)⁻¹ •
      ∫ b, star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) =
        ∫ ξ, quaternionHermiteScaleIntegrand n f g a ξ := by
    intro a ha
    rw [map_smul, quaternionCoordC_integral, smul_integral_quaternionCoordC_star_mul_quaternionHermiteCWT hn ha f g
      hF hG]
    rfl
  apply quaternionCoordC_injective
  rw [quaternionCoordC_integral, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_integral_swap (integrable_quaternionHermiteScaleIntegrand hn f g),
    integral_congr_ae (((volume : Measure E3).ae_ne 0).mono fun ξ hξ =>
      integral_quaternionHermiteScaleIntegrand hn f g hξ),
    integral_smul, integral_quaternionPairingC_fourier f g hF hG, map_smul]

/-! ## Integrals of complex-quaternion-valued functions and Plancherel -/

theorem quaternionSchwartzC_apply_eq {F : EuclideanPoint 3 → Quaternion ℝ} {f : 𝓢(E3, Quaternion ℝ)}
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (x : E3) :
    quaternionSchwartzC f x = quaternionCoordC (F (WithLp.ofLp x)) := by
  rw [hF]; rfl

/-- **Plancherel's formula with the source's Fourier transform** [BDeSSqh, §5.3]:
`(2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩`, `⟨F, G⟩ = ∫ F̄ G`, for `ℍ`-valued Schwartz `F`, `G`. -/
theorem quaternionIntegralC_conjC_quaternionFourier_mul {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
        (fun u => quaternionConjC (quaternionFourier F u) * quaternionFourier G u) =
      quaternionToComplex (∫ x, star (F x) * G x) := by
  have hpt : ∀ u, quaternionToCoordC (quaternionConjC (quaternionFourier F u) * quaternionFourier G u) =
      quaternionPairingC (quaternionToCoordC (quaternionFourier F u)) (quaternionToCoordC (quaternionFourier G u)) :=
    fun u => by rw [quaternionPairingC_apply, quaternionOfCoordC_quaternionToCoordC,
      quaternionOfCoordC_quaternionToCoordC]
  rw [quaternionIntegralC]
  simp_rw [hpt]
  rw [integral_eq_pow_smul_integral_comp_smul volume _ (by positivity : (0 : ℝ) < 2 * π),
    finrank_euclideanSpace_fin]
  simp_rw [← fourier_eq_quaternionFourier (quaternionSchwartzC_apply_eq hF),
    ← fourier_eq_quaternionFourier (quaternionSchwartzC_apply_eq hG)]
  rw [integral_sesq_fourier_fourier, ← integral_euclideanSpaceEquiv]
  have h3 : ∀ x : E3, quaternionPairingC (quaternionSchwartzC f x) (quaternionSchwartzC g x) =
      quaternionCoordC (star (F (euclideanSpaceEquiv 3 x)) * G (euclideanSpaceEquiv 3 x)) := fun x => by
    rw [quaternionCoordC_star_mul, hF, hG, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  simp_rw [h3]
  rw [← quaternionCoordC_integral, ← Complex.coe_smul, map_smul, quaternionOfCoordC_quaternionCoordC, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_smul]

/-! ## The transform in terms of the Fourier transform -/

/-- **The source's Fourier transform of a complex-quaternion-valued function**,
`ĥ(v) = ∫ e^{−i⟨u, v⟩} h(u) dV(u)`. -/
def quaternionFourierC (h : E3 → Quaternion ℂ) (v : E3) : Quaternion ℂ :=
  quaternionIntegralC volume fun u => Complex.exp (-(Complex.I * (⟪u, v⟫ : ℝ))) • h u

/-- `ψ̂_n` is self-conjugate: `\overline{ψ̂_n(u)} = ψ̂_n(u)`. -/
theorem quaternionConjC_quaternionFourier_quaternionHermiteWavelet (n : ℕ) (u : E3) :
    quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) u) =
      quaternionFourier (quaternionHermiteWavelet n) u := by
  rw [quaternionFourier_quaternionHermiteWavelet, quaternionConjC_smul, quaternionConjC_quaternionToComplex,
    star_pow, star_pureQuaternion, ← neg_one_smul ℝ (pureQuaternion _), smul_pow, map_smul,
    ← Complex.coe_smul, smul_smul]
  congr 1
  simp only [map_mul, map_pow, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [neg_pow Complex.I]
  push_cast
  ring

/-- `𝓕Φ_a(ξ) = a³ ψ̂_n(2πaξ)`, in the complex quaternions. -/
theorem fourier_quaternionHermiteWaveletDilate_eq (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : E3) :
    𝓕 (quaternionHermiteWaveletDilate n ha) ξ =
      quaternionToCoordC (((a ^ 3 : ℝ) : ℂ) • quaternionFourier (quaternionHermiteWavelet n) (a • (2 * π) • ξ)) := by
  rw [fourier_quaternionHermiteWaveletDilate, quaternionFourier_quaternionHermiteWavelet]
  simp only [smul_smul]
  congr 2
  push_cast
  ring

/-- **[BDeSSqh, §5.3]**, the transform in terms of the Fourier transform, second form: for an
`ℍ`-valued Schwartz signal `F`,
`F_n(a, b) = a^{3/2}/(2π)³ ∫ e^{i⟨b, u⟩} \overline{ψ̂_n}(a u) F̂(u) dV(u)`. -/
theorem quaternionToComplex_quaternionHermiteCWT_eq_exp (n : ℕ) {a : ℝ} (ha : 0 < a)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionIntegralC volume fun u =>
        Complex.exp (Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)) •
          (quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u) := by
  apply (show Function.Injective quaternionToCoordC from fun p q h => by
    rw [← quaternionOfCoordC_quaternionToCoordC p, h, quaternionOfCoordC_quaternionToCoordC])
  rw [quaternionToCoordC_quaternionToComplex, show b = WithLp.ofLp (WithLp.toLp 2 b) from rfl,
    quaternionCoordC_quaternionHermiteCWT n ha f hF, SchwartzMap.convolution]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_comp, Function.comp_apply,
    fourierInvCLM_apply]
  rw [fourierInv_coe, Real.fourierInv_eq', map_smul, quaternionIntegralC, quaternionToCoordC_quaternionOfCoordC]
  conv_rhs => rw [integral_eq_pow_smul_integral_comp_smul volume _ (by positivity : (0 : ℝ) < 2 * π),
    finrank_euclideanSpace_fin]
  rw [← integral_smul, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [fourierCLM_apply, pairing_apply_apply, quaternionMulC_apply,
    fourier_quaternionHermiteWaveletDilate_eq, fourier_eq_quaternionFourier (quaternionSchwartzC_apply_eq hF),
    quaternionOfCoordC_quaternionToCoordC, quaternionConjC_quaternionFourier_quaternionHermiteWavelet]
  simp only [smul_mul_assoc, map_smul, smul_smul, ← Complex.coe_smul]
  congr 1
  have h32 : a ^ (-(3 : ℝ) / 2) * a ^ 3 = a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]; norm_num
  have hpi : (2 * π) ^ 3 ≠ 0 := by positivity
  rw [real_inner_smul_right, real_inner_comm, mul_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul, h32,
    ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpi]
  congr 2
  push_cast
  ring

/-- **[BDeSSqh, §5.3]**, the transform in terms of the Fourier transform, first form:
`F_n(a, b) = (2π)^{−3} ∫ \overline{ψ̂_n^{a,b}}(u) F̂(u) dV(u)`. -/
theorem quaternionToComplex_quaternionHermiteCWT_eq_fourier (n : ℕ) {a : ℝ} (ha : 0 < a)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWaveletFamily n a b) u) * quaternionFourier F u := by
  rw [quaternionToComplex_quaternionHermiteCWT_eq_exp n ha f hF]
  simp_rw [quaternionFourier_quaternionHermiteWaveletFamily n ha, quaternionConjC_smul, smul_mul_assoc,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_neg, mul_smul]
  rw [quaternionIntegralC_const_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **[BDeSSqh, §5.3]**, the transform in terms of the Fourier transform, third form:
`F_n(a, b) = a^{3/2}/(2π)³ (\overline{ψ̂_n}(a ·) F̂)^(−b)`. -/
theorem quaternionToComplex_quaternionHermiteCWT_eq_quaternionFourierC (n : ℕ) {a : ℝ} (ha : 0 < a)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionFourierC (fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
          (-WithLp.toLp 2 b) := by
  rw [quaternionToComplex_quaternionHermiteCWT_eq_exp n ha f hF, quaternionFourierC]
  simp_rw [inner_neg_right, real_inner_comm, Complex.ofReal_neg, mul_neg, neg_neg]

/-! ## The admissibility condition -/

/-- The scalar `ψ̂_n(ξ) \overline{ψ̂_n(ξ)} = (2π)³ |ξ|^{2n} e^{−|ξ|²}`. -/
def quaternionHermitePowerSpectrum (n : ℕ) (ξ : E3) : ℝ :=
  (2 * π) ^ 3 * (‖ξ‖ ^ (2 * n) * Real.exp (-‖ξ‖ ^ 2))

/-- **[BDeSSqh, §5.3]**: `ψ̂_n(ξ) \overline{ψ̂_n(ξ)} = (2π)³ |ξ|^{2n} e^{−|ξ|²}` is scalar. -/
theorem quaternionFourier_mul_quaternionConjC (n : ℕ) (ξ : E3) :
    quaternionFourier (quaternionHermiteWavelet n) ξ *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ) =
      ((quaternionHermitePowerSpectrum n ξ : ℝ) : ℂ) • 1 := by
  rw [quaternionConjC_quaternionFourier_quaternionHermiteWavelet]
  nth_rewrite 1 [← quaternionConjC_quaternionFourier_quaternionHermiteWavelet n ξ]
  rw [quaternionFourier_quaternionHermiteWavelet, quaternionConjC_smul_mul_smul, normSq_pureQuaternion_pow,
    ← norm_sq_eq_euclideanNormSq_ofLp, quaternionHermitePowerSpectrum]
  congr 2
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _),
    mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((2 * π) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
    ← pow_mul]
  norm_num
  ring_nf

/-- **[BDeSSqh, §5.3]**: `ψ̂_n(ξ) \overline{ψ̂_n(ξ)}` is `SO(3)`-invariant (indeed `O(3)`-invariant). -/
theorem quaternionFourier_mul_quaternionConjC_linearIsometryEquiv (n : ℕ) (A : E3 ≃ₗᵢ[ℝ] E3) (ξ : E3) :
    quaternionFourier (quaternionHermiteWavelet n) (A ξ) *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (A ξ)) =
      quaternionFourier (quaternionHermiteWavelet n) ξ *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ) := by
  rw [quaternionFourier_mul_quaternionConjC, quaternionFourier_mul_quaternionConjC, quaternionHermitePowerSpectrum,
    quaternionHermitePowerSpectrum, A.norm_map]

/-- `∫₀^∞ ψ̂_n(a u) \overline{ψ̂_n(a u)} da/a = (2π)³ (n − 1)!/2` for `u ≠ 0`, the scalar. -/
theorem integral_inv_mul_quaternionHermitePowerSpectrum {n : ℕ} (hn : 1 ≤ n) {u : E3} (hu : u ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * quaternionHermitePowerSpectrum n (a • u) = cliffordHermiteAdmissibility 3 n := by
  have hξ : (2 * π)⁻¹ • u ≠ 0 := smul_ne_zero (by positivity) hu
  have hpt : ∀ a ∈ Set.Ioi (0 : ℝ), a⁻¹ * quaternionHermitePowerSpectrum n (a • u) =
      (2 * π) ^ 3 * reconstructionKernel 3 n a ((2 * π)⁻¹ • u) := by
    intro a ha
    have ha : 0 < a := ha
    have ha2 : a ^ (2 * n) = a ^ (2 * n - 1) * a := by
      rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
    have he : -(4 * π ^ 2 * ((2 * π)⁻¹ * ‖u‖) ^ 2) * a ^ 2 = -(a * ‖u‖) ^ 2 := by
      field_simp
      ring
    rw [quaternionHermitePowerSpectrum, reconstructionKernel, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (by positivity), he]
    have hπ : (2 * π) ^ (2 * n) * ((2 * π)⁻¹ * ‖u‖) ^ (2 * n) = ‖u‖ ^ (2 * n) := by
      rw [mul_pow (2 * π)⁻¹ ‖u‖, ← mul_assoc, ← mul_pow (2 * π) (2 * π)⁻¹, mul_inv_cancel₀ (by positivity),
        one_pow, one_mul]
    rw [hπ, mul_pow a ‖u‖, ha2]
    have hane : a ≠ 0 := ha.ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, integral_reconstructionKernel hn hξ,
    cliffordHermiteAdmissibility_eq (by norm_num) hn]
  have hG : Real.Gamma n = (n - 1).factorial := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; ring, Real.Gamma_nat_eq_factorial]
  rw [hG]
  ring

/-- **The admissibility condition** [BDeSSqh, §5.3]: for every `u ≠ 0`,
`∫₀^∞ ψ̂_n(a u) \overline{ψ̂_n(a u)} da/a = C_n`, `C_n = (2π)³ (n − 1)!/2`. -/
theorem quaternionIntegralC_inv_smul_quaternionFourier_mul_quaternionConjC {n : ℕ} (hn : 1 ≤ n) {u : E3}
    (hu : u ≠ 0) :
    quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (a • u) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)))) =
      ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • 1 := by
  simp_rw [quaternionFourier_mul_quaternionConjC, smul_smul, ← Complex.ofReal_mul]
  rw [quaternionIntegralC_ofReal_smul_const, integral_inv_mul_quaternionHermitePowerSpectrum hn hu]

/-- **[BDeSSqh, §5.3]**, the admissibility constant, first line: for `ω ∈ S²`,
`C_n = ∫₀^∞ ψ̂_n(r ω) \overline{ψ̂_n(r ω)} dr/r`. -/
theorem quaternionHermiteAdmissibility_eq_integral_Ioi {n : ℕ} (hn : 1 ≤ n) {ω : E3} (hω : ‖ω‖ = 1) :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (r • ω) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (r • ω)))) :=
  (quaternionIntegralC_inv_smul_quaternionFourier_mul_quaternionConjC hn
    (norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero))).symm

/-- `|ψ̂_n|²` of the Clifford library is the power spectrum. -/
theorem norm_cliffordHermiteWaveletFourier_sq_three (n : ℕ) (ξ : E3) :
    ‖cliffordHermiteWaveletFourier 3 n ξ‖ ^ 2 = quaternionHermitePowerSpectrum n ξ := by
  have h3 : ((2 * π) ^ (((3 : ℕ) : ℝ) / 2)) ^ 2 = (2 * π) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [norm_cliffordHermiteWaveletFourier (by norm_num), quaternionHermitePowerSpectrum, mul_pow, mul_pow, h3,
    ← Real.exp_nat_mul, ← pow_mul]
  push_cast
  ring_nf

/-- **[BDeSSqh, §5.3]**, the admissibility constant, second line:
`C_n = A_2^{−1} ∫ ψ̂_n(ξ) \overline{ψ̂_n(ξ)}/|ξ|³ dV(ξ)`, `A_2` the area of `S²`. -/
theorem quaternionHermiteAdmissibility_eq_integral {n : ℕ} :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      ((((sphereMeasure 3).real Set.univ)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume (fun ξ : E3 =>
        (((‖ξ‖ ^ 3)⁻¹ : ℝ) : ℂ) • (quaternionFourier (quaternionHermiteWavelet n) ξ *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ))) := by
  simp_rw [quaternionFourier_mul_quaternionConjC, smul_smul, ← Complex.ofReal_mul]
  rw [quaternionIntegralC_ofReal_smul_const, smul_smul, ← Complex.ofReal_mul, cliffordHermiteAdmissibility]
  simp_rw [norm_cliffordHermiteWaveletFourier_sq_three, div_eq_inv_mul]

/-- **[BDeSSqh, §5.3]**, the admissibility constant, third line:
`C_n = (2π)³/A_2 ∫ |ξ|^{2n−3} e^{−|ξ|²} dV(ξ)`. -/
theorem quaternionHermiteAdmissibility_eq_integral_zpow {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 3 n =
      (2 * π) ^ 3 / (sphereMeasure 3).real Set.univ *
        ∫ ξ : E3, ‖ξ‖ ^ ((2 * n : ℤ) - 3) * Real.exp (-‖ξ‖ ^ 2) := by
  have hpt : ∀ ξ : E3, ‖cliffordHermiteWaveletFourier 3 n ξ‖ ^ 2 / ‖ξ‖ ^ 3 =
      (2 * π) ^ 3 * (‖ξ‖ ^ ((2 * n : ℤ) - 3) * Real.exp (-‖ξ‖ ^ 2)) := fun ξ => by
    rw [norm_cliffordHermiteWaveletFourier_sq_three, quaternionHermitePowerSpectrum]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have h2n : (2 * n : ℤ) - 3 ≠ 0 := by omega
      simp [norm_zero, zero_zpow _ h2n, zero_pow (by omega : 2 * n ≠ 0)]
    · have hξ' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
      rw [show (2 * n : ℤ) - 3 = ((2 * n : ℕ) : ℤ) - ((3 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hξ',
        zpow_natCast, zpow_natCast]
      ring
  rw [cliffordHermiteAdmissibility]
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

/-! ## The weighted `L²` space -/

theorem continuous_quaternionHermiteWavelet (n : ℕ) : Continuous (quaternionHermiteWavelet n) := by
  rw [quaternionHermiteWavelet_eq_schwartz]
  exact (quaternionHermiteWaveletSchwartz n).continuous.comp (euclideanSpaceEquiv 3).symm.continuous

/-- The transform is jointly measurable in `(a, b)`, for a continuous signal. -/
theorem stronglyMeasurable_quaternionHermiteCWT (n : ℕ) {F : EuclideanPoint 3 → Quaternion ℝ}
    (hF : Continuous F) :
    StronglyMeasurable fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2 := by
  borelize (Quaternion ℝ)
  have hψ := (continuous_quaternionHermiteWavelet n).measurable
  have hm : Measurable fun q : (ℝ × EuclideanPoint 3) × EuclideanPoint 3 =>
      star (quaternionHermiteWaveletFamily n q.1.1 q.1.2 q.2) * F q.2 := by
    simp only [quaternionHermiteWaveletFamily]
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

/-- For `a > 0`: `b ↦ |F_n(a, b)|²` is integrable. -/
theorem integrable_norm_sq_quaternionHermiteCWT (n : ℕ) {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(E3, Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    Integrable fun b => ‖quaternionHermiteCWT F n a b‖ ^ 2 := by
  set c := SchwartzMap.convolution quaternionMulC (quaternionHermiteWaveletDilate n ha) (quaternionSchwartzC f)
  have hpt : (fun b => ‖quaternionHermiteCWT F n a b‖ ^ 2) =
      (fun y : E3 => (a ^ 3)⁻¹ * ‖c y‖ ^ 2) ∘ (euclideanSpaceEquiv 3).symm := by
    funext b
    have hb : b = WithLp.ofLp ((euclideanSpaceEquiv 3).symm b) := rfl
    have hs : (a ^ (-(3 : ℝ) / 2)) ^ 2 = (a ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le, show -(3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by
        norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
    rw [Function.comp_apply]
    conv_lhs => rw [hb, ← norm_quaternionCoordC, quaternionCoordC_quaternionHermiteCWT n ha f hF, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hs]
  rw [hpt]
  exact measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_of_integrable
    (((c.memLp 2).integrable_norm_pow two_ne_zero).const_mul _)

/-- `a ↦ a^{−4} ∫ |F_n(a, b)|² db` is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_mul_integral_norm_sq_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    IntegrableOn (fun a : ℝ => (a ^ 4)⁻¹ * ∫ b, ‖quaternionHermiteCWT F n a b‖ ^ 2) (Set.Ioi 0) := by
  have h := integrableOn_smul_integral_star_mul_quaternionHermiteCWT hn f f hF hF
  simp_rw [quaternion_star_mul_self_eq_norm_sq_smul_one, integral_smul_const, smul_smul] at h
  exact (integrable_smul_const one_ne_zero).1 h

/-- **The transform maps into `L²((0, ∞) × ℝ³, C_n^{−1} a^{−4})`** [BDeSSqh, §5.3]: for an `ℍ`-valued
Schwartz signal `F` and `n ≥ 1`, `(a, b) ↦ a^{−4} |F_n(a, b)|²` is integrable. -/
theorem integrable_inv_mul_norm_sq_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(E3, Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    Integrable (fun p : ℝ × EuclideanPoint 3 => (p.1 ^ 4)⁻¹ * ‖quaternionHermiteCWT F n p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hFc : Continuous F := by
    have : F = f ∘ (euclideanSpaceEquiv 3).symm := funext hF
    rw [this]
    exact f.continuous.comp (euclideanSpaceEquiv 3).symm.continuous
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanPoint 3 =>
      (p.1 ^ 4)⁻¹ * ‖quaternionHermiteCWT F n p.1 p.2‖ ^ 2) ((volume.restrict (Set.Ioi 0)).prod volume) :=
    ((measurable_fst.pow_const 4).inv.mul
      ((stronglyMeasurable_quaternionHermiteCWT n hFc).norm.measurable.pow_const 2)).aestronglyMeasurable
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_
    dsimp only
    exact (integrable_norm_sq_quaternionHermiteCWT n ha f hF).const_mul _
  · refine (integrableOn_inv_mul_integral_norm_sq_quaternionHermiteCWT hn f hF).congr_fun (fun a ha => ?_)
      measurableSet_Ioi
    have ha : 0 < a := ha
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- **[BDeSSqh, §5.3]**, the isometry: `C_n^{−1} ∫₀^∞ ∫ |F_n(a, b)|² dV(b) da/a⁴ = ∫ |F|²`. -/
theorem integral_inv_mul_integral_norm_sq_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ *
        ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ * ∫ b, ‖quaternionHermiteCWT F n a b‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 := by
  have h := integral_quaternionHermiteCWT_star_mul hn f f hF hF
  simp_rw [quaternion_star_mul_self_eq_norm_sq_smul_one, integral_smul_const, smul_smul, integral_smul_const] at h
  have h' := congrArg (fun q : Quaternion ℝ => q.re) h
  simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one, smul_eq_mul, mul_one] at h'
  rw [h', ← mul_assoc, inv_mul_cancel₀ (by rw [cliffordHermiteAdmissibility_eq (by norm_num) hn]; positivity),
    one_mul]

/-- `(a, b) ↦ a^{−4} F̄_n(a, b) G_n(a, b)` is integrable on `(0, ∞) × ℝ³`. -/
theorem integrable_smul_star_mul_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    Integrable (fun p : ℝ × EuclideanPoint 3 =>
        (p.1 ^ 4)⁻¹ • (star (quaternionHermiteCWT F n p.1 p.2) * quaternionHermiteCWT G n p.1 p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hc : ∀ {H : EuclideanPoint 3 → Quaternion ℝ} (h : 𝓢(E3, Quaternion ℝ)),
      (∀ x, H x = h ((euclideanSpaceEquiv 3).symm x)) → Continuous H := fun h hH => by
    have : _ = h ∘ (euclideanSpaceEquiv 3).symm := funext hH
    rw [this]
    exact h.continuous.comp (euclideanSpaceEquiv 3).symm.continuous
  have hmF := stronglyMeasurable_quaternionHermiteCWT n (hc f hF)
  have hmG := stronglyMeasurable_quaternionHermiteCWT n (hc g hG)
  refine (((integrable_inv_mul_norm_sq_quaternionHermiteCWT hn f hF).add
    (integrable_inv_mul_norm_sq_quaternionHermiteCWT hn g hG)).div_const 2).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · exact (((measurable_fst.pow_const 4).inv.stronglyMeasurable).smul
      (hmF.star.mul hmG)).aestronglyMeasurable
  · rw [norm_smul, norm_mul, norm_star, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by positivity))]
    have h2 := two_mul_le_add_sq ‖quaternionHermiteCWT F n p.1 p.2‖ ‖quaternionHermiteCWT G n p.1 p.2‖
    have h0 : 0 ≤ (p.1 ^ 4)⁻¹ := inv_nonneg.2 (by positivity)
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left h2 h0]

/-- **The Parseval formula of the `ℍ`-Hermite continuous wavelet transform** [BDeSSqh, §5.3], with
the integrals in the source's order:
`∫_{ℝ³} ∫₀^∞ \overline{F_n(a, b)} G_n(a, b) da/a⁴ dV(b) = C_n ∫ F̄ G`. -/
theorem integral_integral_quaternionHermiteCWT_star_mul {n : ℕ} (hn : 1 ≤ n)
    {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ • (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) =
      cliffordHermiteAdmissibility 3 n • ∫ x, star (F x) * G x := by
  rw [← integral_quaternionHermiteCWT_star_mul hn f g hF hG,
    ← integral_integral_swap (integrable_smul_star_mul_quaternionHermiteCWT hn f g hF hG)]
  simp only [integral_smul]

/-- **The inner product** `[Φ, Ψ] = C_n^{−1} ∫_{ℝ³} ∫₀^∞ \overline{Φ(a, b)} Ψ(a, b) da/a⁴ dV(b)` of
[BDeSSqh, §5.3], on `ℍ`-valued functions of `(a, b) ∈ (0, ∞) × ℝ³`. -/
def quaternionScaleInner (n : ℕ) (Φ Ψ : ℝ → EuclideanPoint 3 → Quaternion ℝ) : Quaternion ℝ :=
  (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ • (star (Φ a b) * Ψ a b)

/-- **The inner product** `[F_n, G_n] = C_n^{−1} ∫_{ℝ³} ∫₀^∞ \overline{F_n(a, b)} G_n(a, b) da/a⁴ dV(b)` of
[BDeSSqh, §5.3]. -/
def quaternionHermiteCWTInner (F G : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) : Quaternion ℝ :=
  quaternionScaleInner n (quaternionHermiteCWT F n) (quaternionHermiteCWT G n)

theorem cliffordHermiteAdmissibility_three_ne_zero {n : ℕ} (hn : 1 ≤ n) : cliffordHermiteAdmissibility 3 n ≠ 0 := by
  rw [cliffordHermiteAdmissibility_eq (by norm_num) hn]; positivity

/-- **The Parseval formula** `⟨F, G⟩ = [F_n, G_n]` of [BDeSSqh, §5.3], `⟨F, G⟩ = ∫ F̄ G`, for
`ℍ`-valued Schwartz signals. -/
theorem quaternionHermiteCWTInner_eq {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x := by
  rw [quaternionHermiteCWTInner, quaternionScaleInner, integral_integral_quaternionHermiteCWT_star_mul hn f g hF hG,
    smul_smul,
    inv_mul_cancel₀ (cliffordHermiteAdmissibility_three_ne_zero hn), one_smul]

/-- **[BDeSSqh, §5.3]**: `[F_n, G_n] = (2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩`. -/
theorem quaternionToComplex_quaternionHermiteCWTInner {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
        ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
          (fun u => quaternionConjC (quaternionFourier F u) * quaternionFourier G u) ∧
      quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x :=
  ⟨by rw [quaternionHermiteCWTInner_eq hn f g hF hG, quaternionIntegralC_conjC_quaternionFourier_mul f g hF hG],
    quaternionHermiteCWTInner_eq hn f g hF hG⟩

/-- **[BDeSSqh, §5.3]**, the isometry in the source's order:
`C_n^{−1} ∫_{ℝ³} ∫₀^∞ |F_n(a, b)|² da/a⁴ dV(b) = ∫ |F|²`. -/
theorem integral_integral_inv_mul_norm_sq_quaternionHermiteCWT {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanPoint 3 → Quaternion ℝ} (f : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ *
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ * ‖quaternionHermiteCWT F n a b‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 := by
  rw [← integral_inv_mul_integral_norm_sq_quaternionHermiteCWT hn f hF,
    ← integral_integral_swap (integrable_inv_mul_norm_sq_quaternionHermiteCWT hn f hF)]
  simp only [integral_const_mul]

/-! ## The chain of the Parseval formula and the reconstruction -/

/-- **[BDeSSqh, §5.3]**, the first line of the chain:
`[F_n, G_n] = C_n^{−1}/(2π)⁶ ∫_{ℝ³} ∫₀^∞ \overline{(\overline{ψ̂_n}(a ·) F̂)^(−b)} (\overline{ψ̂_n}(a ·) Ĝ)^(−b)
da/a dV(b)`. -/
theorem quaternionToComplex_quaternionHermiteCWTInner_eq_fourierC (n : ℕ) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
      (((cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 6 : ℝ) : ℂ) • quaternionIntegralC volume fun b =>
        quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
          (quaternionConjC (quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
              (-WithLp.toLp 2 b)) *
            quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u)
              (-WithLp.toLp 2 b)) := by
  rw [quaternionHermiteCWTInner, quaternionScaleInner, map_smul, ← Complex.coe_smul, quaternionToComplex_integral]
  simp_rw [quaternionToComplex_integral]
  have hpt : ∀ b : EuclideanPoint 3, (quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ =>
      quaternionToComplex ((a ^ 4)⁻¹ • (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b))) =
      ((((2 * π) ^ 6)⁻¹ : ℝ) : ℂ) • quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ =>
        ((a⁻¹ : ℝ) : ℂ) • (quaternionConjC (quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
              (-WithLp.toLp 2 b)) *
            quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u)
              (-WithLp.toLp 2 b)) := fun b => by
    rw [← quaternionIntegralC_const_smul]
    refine quaternionIntegralC_congr_Ioi fun a ha => ?_
    have ha : 0 < a := ha
    rw [map_smul, map_mul, ← quaternionConjC_quaternionToComplex,
      quaternionToComplex_quaternionHermiteCWT_eq_quaternionFourierC n ha f hF,
      quaternionToComplex_quaternionHermiteCWT_eq_quaternionFourierC n ha g hG]
    simp only [quaternionConjC_smul, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.coe_smul, ← Complex.ofReal_mul]
    congr 2
    have h32 : (a ^ ((3 : ℝ) / 2)) * a ^ ((3 : ℝ) / 2) = a ^ 3 := by
      rw [← Real.rpow_add ha]; norm_num
    rw [div_mul_div_comm, h32]
    field_simp
  simp_rw [hpt, quaternionIntegralC_const_smul, smul_smul, ← Complex.ofReal_mul]
  congr 2

/-- **[BDeSSqh, §5.3]**, the second line of the chain:
`[F_n, G_n] = C_n^{−1}/(2π)³ ∫_{ℝ³} ∫₀^∞ \overline{F̂(u)} ψ̂_n(a u) \overline{ψ̂_n}(a u) Ĝ(u) da/a dV(u)`. -/
theorem quaternionToComplex_quaternionHermiteCWTInner_eq_integral_fourier {n : ℕ} (hn : 1 ≤ n)
    {F G : EuclideanPoint 3 → Quaternion ℝ} (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
      (((cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 3 : ℝ) : ℂ) • quaternionIntegralC volume fun u : E3 =>
        quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
          (quaternionConjC (quaternionFourier F u) * quaternionFourier (quaternionHermiteWavelet n) (a • u) *
            quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u) := by
  have hin : ∀ᵐ u : E3 ∂volume, (quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ =>
      ((a⁻¹ : ℝ) : ℂ) • (quaternionConjC (quaternionFourier F u) *
        quaternionFourier (quaternionHermiteWavelet n) (a • u) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u)) =
      ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) •
        (quaternionConjC (quaternionFourier F u) * quaternionFourier G u) := by
    filter_upwards [(volume : Measure E3).ae_ne 0] with u hu
    simp_rw [mul_assoc (quaternionConjC (quaternionFourier F u)), quaternionFourier_mul_quaternionConjC,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← Complex.ofReal_mul]
    rw [quaternionIntegralC_ofReal_smul_const, integral_inv_mul_quaternionHermitePowerSpectrum hn hu]
  rw [quaternionIntegralC_congr_ae hin, quaternionIntegralC_const_smul, smul_smul, ← Complex.ofReal_mul,
    show (cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 3 * cliffordHermiteAdmissibility 3 n =
      ((2 * π) ^ 3)⁻¹ by field_simp [cliffordHermiteAdmissibility_three_ne_zero hn],
    quaternionIntegralC_conjC_quaternionFourier_mul f g hF hG, quaternionHermiteCWTInner_eq hn f g hF hG]

/-- `\overline{G_n(a, b)} = ∫ Ḡ ψ_n^{a,b}`. -/
theorem star_quaternionHermiteCWT (G : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    star (quaternionHermiteCWT G n a b) = ∫ x, star (G x) * quaternionHermiteWaveletFamily n a b x := by
  let S : Quaternion ℝ ≃L[ℝ] Quaternion ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := star, invFun := star, map_add' := star_add, map_smul' := fun r q => Quaternion.star_smul r q,
      left_inv := star_star, right_inv := star_star }
  have h := S.integral_comp_comm (μ := volume) (fun x => star (quaternionHermiteWaveletFamily n a b x) * G x)
  change ∫ x, star (star (quaternionHermiteWaveletFamily n a b x) * G x) = star (quaternionHermiteCWT G n a b) at h
  rw [← h]
  simp only [star_mul, star_star]

/-- **The reconstruction formula (8)** of [BDeSSqh, §5.3], weak form: for `ℍ`-valued Schwartz signals
`F`, `G` and `n ≥ 1`,
`C_n^{−1} ∫_{ℝ³} ∫₀^∞ ⟨G, ψ_n^{a,b}⟩ F_n(a, b) da/a⁴ dV(b) = ⟨G, F⟩`, the pairing with `G` of
`F = C_n^{−1} ∫∫ ψ_n^{a,b} F_n(a, b) da/a⁴ dV(b)`. -/
theorem quaternionHermiteCWT_reconstruction {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(E3, Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        ((∫ x, star (G x) * quaternionHermiteWaveletFamily n a b x) * quaternionHermiteCWT F n a b) =
      ∫ x, star (G x) * F x := by
  simp_rw [← star_quaternionHermiteCWT]
  exact quaternionHermiteCWTInner_eq hn g f hG hF

/-- **[BDeSSqh, (8)]**, the second line: `C_n^{−1} ∫∫ ψ_n^{a,b}(x) F_n(a, b) da/a⁴ dV(b) =
[\overline{ψ_n^{a,b}(x)}, F_n(a, b)]`. -/
theorem quaternionScaleInner_star_quaternionHermiteWaveletFamily (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (x : EuclideanPoint 3) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        (quaternionHermiteWaveletFamily n a b x * quaternionHermiteCWT F n a b) =
      quaternionScaleInner n (fun a b => star (quaternionHermiteWaveletFamily n a b x)) (quaternionHermiteCWT F n) := by
  simp only [quaternionScaleInner, star_star]

/-! ## The transform is not onto the weighted `L²` space -/

/-- The transform of a continuous integrable signal is continuous on `(0, ∞) × ℝ³`. -/
theorem continuousOn_quaternionHermiteCWT (n : ℕ) {F : EuclideanPoint 3 → Quaternion ℝ} (hFc : Continuous F)
    (hFi : Integrable F) :
    ContinuousOn (fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanPoint 3))) := isOpen_Ioi.prod isOpen_univ
  refine hopen.continuousOn_iff.2 fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  set M := SchwartzMap.seminorm ℝ 0 0 (quaternionHermiteWaveletSchwartz n)
  have hψb : ∀ y, ‖quaternionHermiteWavelet n y‖ ≤ M := fun y => by
    rw [quaternionHermiteWavelet_eq_schwartz]; exact SchwartzMap.norm_le_seminorm ℝ _ _
  have hψc := continuous_quaternionHermiteWavelet n
  refine continuousAt_of_dominated (bound := fun x => (p.1 / 2) ^ (-(3 : ℝ) / 2) * M * ‖F x‖) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun q => Continuous.aestronglyMeasurable ?_
    simp only [quaternionHermiteWaveletFamily]
    fun_prop
  · have hev : ∀ᶠ q in nhds p, p.1 / 2 < q.1 :=
      (continuous_fst.tendsto p).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev] with q hq
    refine Filter.Eventually.of_forall fun x => ?_
    have hq0 : 0 < q.1 := by linarith
    rw [norm_mul, norm_star, quaternionHermiteWaveletFamily, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hq.le (by norm_num : -(3 : ℝ) / 2 ≤ 0)
    gcongr
    exact hψb _
  · exact hFi.norm.const_mul _
  · refine Filter.Eventually.of_forall fun x => ?_
    have h1 : ContinuousAt (fun q : ℝ × EuclideanPoint 3 => q.1 ^ (-(3 : ℝ) / 2)) p :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hp1.ne')).comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × EuclideanPoint 3 => q.1⁻¹) p :=
      (continuousAt_inv₀ hp1.ne').comp continuous_fst.continuousAt
    have h3 : ContinuousAt (fun q : ℝ × EuclideanPoint 3 => quaternionHermiteWavelet n (q.1⁻¹ • (x - q.2))) p :=
      hψc.continuousAt.comp (h2.smul (continuousAt_const.sub continuous_snd.continuousAt))
    exact ((h1.smul h3).star).mul continuousAt_const

/-- **[BDeSSqh, §5.3]**: the transform "is by no means a surjection" onto
`L²((0, ∞) × ℝ³, C_n^{−1} a^{−4})`: the indicator of `[1, 2] × B̄(0, 1)` is in this space and is not
a.e. equal to the transform of any `ℍ`-valued Schwartz signal (every transform is continuous). -/
theorem exists_not_ae_eq_quaternionHermiteCWT (n : ℕ) :
    ∃ h : ℝ × EuclideanPoint 3 → Quaternion ℝ,
      Integrable (fun p => (p.1 ^ 4)⁻¹ * ‖h p‖ ^ 2) ((volume.restrict (Set.Ioi 0)).prod volume) ∧
      ∀ (F : EuclideanPoint 3 → Quaternion ℝ) (f : 𝓢(E3, Quaternion ℝ)),
        (∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) →
        ¬ (fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2) =ᵐ[(volume.restrict (Set.Ioi 0)).prod
          volume] h := by
  set S : Set (ℝ × EuclideanPoint 3) := Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 1
  set μ : Measure (ℝ × EuclideanPoint 3) := (volume.restrict (Set.Ioi 0)).prod volume
  have hμ : μ = (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨S.indicator fun _ => 1, ?_, ?_⟩
  · have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hpt : (fun p : ℝ × EuclideanPoint 3 => (p.1 ^ 4)⁻¹ * ‖S.indicator (fun _ => (1 : Quaternion ℝ)) p‖ ^ 2) =
        S.indicator fun p => (p.1 ^ 4)⁻¹ := by
      funext p
      by_cases hp : p ∈ S <;> simp [hp]
    rw [hpt, integrable_indicator_iff (hS.isClosed.measurableSet)]
    have hc : ContinuousOn (fun p : ℝ × EuclideanPoint 3 => (p.1 ^ 4)⁻¹) S := by
      refine ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_
      have : 1 ≤ p.1 := hp.1.1
      positivity
    refine (hc.integrableOn_compact (μ := volume.prod volume) hS).mono_measure ?_
    rw [hμ]
    exact Measure.restrict_le_self
  · intro F f hF hae
    have hFc : Continuous F := by
      have : F = f ∘ (euclideanSpaceEquiv 3).symm := funext hF
      rw [this]
      exact f.continuous.comp (euclideanSpaceEquiv 3).symm.continuous
    have hFi : Integrable F := by
      have : F = f ∘ (euclideanSpaceEquiv 3).symm := funext hF
      rw [this]
      exact measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_of_integrable f.integrable
    have hcont := continuousOn_quaternionHermiteCWT n hFc hFi
    set T := fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2
    set U1 : Set (ℝ × EuclideanPoint 3) := Set.Ioo 1 2 ×ˢ Metric.ball 0 1
    set U0 : Set (ℝ × EuclideanPoint 3) := Set.Ioi 2 ×ˢ Set.univ
    have hU1o : IsOpen U1 := isOpen_Ioo.prod Metric.isOpen_ball
    have hU0o : IsOpen U0 := isOpen_Ioi.prod isOpen_univ
    have hU1 : U1 ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp => by
      have : 1 < p.1 := hp.1.1
      exact ⟨show (0 : ℝ) < p.1 by linarith, Set.mem_univ _⟩
    have hU0 : U0 ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp => by
      have : 2 < p.1 := hp.1
      exact ⟨show (0 : ℝ) < p.1 by linarith, Set.mem_univ _⟩
    have hres : ∀ U, U ⊆ Set.Ioi 0 ×ˢ Set.univ → (volume.prod volume).restrict U ≤ μ :=
      fun U hsub => by
        rw [hμ]
        exact Measure.restrict_mono hsub le_rfl
    have h1 : Set.EqOn T (fun _ => (1 : Quaternion ℝ)) U1 := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume.prod volume) ?_ hU1o (hcont.mono hU1) continuousOn_const
      have h := ae_mono (hres U1 hU1) hae
      filter_upwards [h, ae_restrict_mem hU1o.measurableSet] with p hp hpU
      rw [hp, Set.indicator_of_mem (Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall hpU)]
    have h0 : Set.EqOn T (fun _ => (0 : Quaternion ℝ)) U0 := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume.prod volume) ?_ hU0o (hcont.mono hU0) continuousOn_const
      have h := ae_mono (hres U0 hU0) hae
      filter_upwards [h, ae_restrict_mem hU0o.measurableSet] with p hp hpU
      rw [hp, Set.indicator_of_notMem]
      intro hpS
      have := hpS.1.2
      have := hpU.1
      simp only [Set.mem_Ioi] at this
      linarith
    set p0 : ℝ × EuclideanPoint 3 := (2, 0)
    have hp0 : p0 ∈ Set.Ioi 0 ×ˢ Set.univ := ⟨by norm_num [p0], Set.mem_univ _⟩
    have hca : ContinuousAt T p0 :=
      hcont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp0)
    have hcl1 : p0 ∈ closure U1 := by
      rw [closure_prod_eq, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
      exact ⟨⟨by norm_num, le_rfl⟩, subset_closure (Metric.mem_ball_self one_pos)⟩
    have hcl0 : p0 ∈ closure U0 := by
      rw [closure_prod_eq, closure_Ioi, closure_univ]
      exact ⟨le_rfl, Set.mem_univ _⟩
    have e1 : T p0 ∈ closure (T '' U1) := hca.continuousWithinAt.mem_closure_image hcl1
    have e0 : T p0 ∈ closure (T '' U0) := hca.continuousWithinAt.mem_closure_image hcl0
    have s1 : T '' U1 ⊆ {1} := by rintro _ ⟨p, hp, rfl⟩; exact h1 hp
    have s0 : T '' U0 ⊆ {0} := by rintro _ ⟨p, hp, rfl⟩; exact h0 hp
    have e1' := closure_mono s1 e1
    have e0' := closure_mono s0 e0
    rw [closure_singleton] at e1' e0'
    exact one_ne_zero (e1'.symm.trans e0')

end CliffordAnalysis
