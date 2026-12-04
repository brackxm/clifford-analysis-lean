/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerFourier
public import ClassicalAnalysis.SpecialFunctions.GegenbauerExponentialIntegral
public import ClassicalAnalysis.Grid.GridFourier

/-!
# Fourier transform, Stokes and Funk–Hecke: the toolbox of [BDeSS06d, §2.3]

[BDeSS06d, §2.3 "Some useful results"] (preprint, pp. 11–13), with the paper's Fourier transform
`𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)`, written `(2π)^{−m/2} f̂(ξ)` with the library's
`f̂ = cliffordHat f`, and the inner product `⟨f, g⟩ = ∫ f†(x) g(x) dV(x)` (`cliffordPairingC`).

* **Theorem 2.1** (`integral_cliffordPairingC_eq_normalizedCliffordHat`,
  `integral_norm_sq_eq_normalizedCliffordHat`): `⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩` and `‖f‖₂ = ‖𝓕[f]‖₂`, read
  for `f, g ∈ L¹ ∩ L²`, where the integral defining `𝓕` exists; from the Parseval identity of the
  inverse Fourier integral (`integral_cliffordPairingC_integral_cexp_smul`) and `ξ ↦ −ξ`.
* **Proposition 2.1** (i) (`normalizedCliffordHat_cliffordVecCL_mul`):
  `𝓕[x f(x)](ξ) = i∂_ξ 𝓕[f](ξ)` for `f` and `|x| |f|` integrable, by differentiation under the
  integral sign (`hasFDerivAt_cliffordHat`, `cliffordHat_cliffordVecCL_mul`); (ii)
  (`normalizedCliffordHat_diracC`): `𝓕[∂_x f](ξ) = iξ 𝓕[f](ξ)`, from
  `cliffordHat_diracC_of_integrable`.
* **Theorem 2.2** (`CliffordAnalysis.ballFluxMul_eq_integral`, `ballFluxMul_one_eq_integral_stokes`):
  Stokes's theorem `∫_{∂C} f dσ_x g = ∫_C [(f∂_x)g + f(∂_x g)] dV` and its case `f ≡ 1`, read on a
  ball `C ⊆ Ω` of `ℝᵐ`, `m = n + 1`, for `ℝ_{0,m}`-valued `C¹` functions (`ballFluxMul_eq_integral`).
* **Theorem 2.3** (`integral_sphere_comp_inner_mul_solidHarmonic`): the Funk–Hecke theorem
  `∫_{S^{m−1}} f(⟨ω, η⟩) S_k(ω) dS(ω) = A_{m−1} S_k(η) ∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_k(t) dt`,
  `m ≥ 2`, `f` continuous on `[−1, 1]`, `P_k = legendreSpace m k`.
* **Proposition 2.2** (`integral_sphere_cexp_neg_inner_mul_solidHarmonic`), for every `k` and
  `m ≥ 2`: `∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−i)ᵏ (2π)^{m/2} S_k(η) (ρr)^{1−m/2}
  J_{k+m/2−1}(ρr)`, with the steps of its proof: Funk–Hecke for `exp(−irρt)`
  (`integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_legendre`), display (5)
  (`integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow`), the Bessel integral
  `∫_{−1}^{1} exp(irρt)(1 − t²)^{(m−3)/2} P_k(t) dt = iᵏ 2^{m/2−1} √π Γ((m − 1)/2) (ρr)^{1−m/2}
  J_{k+m/2−1}(ρr)` (`integral_cexp_mul_legendreSpace`) and the evaluated form of (5)
  (`integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_sphereArea`).  The Bessel integral is
  Gegenbauer's integral (`ClassicalAnalysis/SpecialFunctions/GegenbauerExponentialIntegral.lean`) in
  the normalization `P_k = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}` (`legendreSpace_eval`), which is
  printed for `m ≥ 3` only; for `m = 2`, `P_k = T_k` (Chebyshev) and the same display holds
  (`integral_cexp_mul_chebyshev_T`).  Every printed constant of §2.3 checks.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter Polynomial
open scoped RealInnerProductSpace Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## Theorem 2.1: Parseval -/

/-- `f̂(ξ) = ∫ e^{i⟨−ξ, y⟩} f(y) dy`. -/
theorem cliffordHat_eq_integral_cexp_neg (f : E → V) (ξ : E) :
    cliffordHat f ξ = ∫ y, Complex.exp (Complex.I * ⟪-ξ, y⟫) • f y := by
  rw [cliffordHat]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_neg_left, real_inner_comm ξ y]
  push_cast
  ring_nf

/-- `(2π)^{−m/2} (2π)^{−m/2} (2π)ᵐ = 1`. -/
theorem two_pi_rpow_neg_mul_self_mul_pow :
    (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ m = 1 := by
  rw [← rpow_add (by positivity), ← rpow_natCast, ← rpow_add (by positivity)]
  ring_nf
  exact rpow_zero _

/-- **Theorem 2.1 [Parseval]** [BDeSS06d, Theorem 2.1] (preprint, p. 11): with
`𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)` and `⟨f, g⟩ = ∫ f†(x) g(x) dV(x)`,
`⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩`.  Read for `f, g ∈ L¹ ∩ L²`, where the integral defining `𝓕` exists
(the `L²` extension is `Lp.fourierTransformₗᵢ`). -/
theorem integral_cliffordPairingC_eq_normalizedCliffordHat {f g : E → V} (hfm : Measurable f)
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hgm : Measurable g) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, cliffordPairingC m (f x) (g x) =
      ∫ ξ, cliffordPairingC m ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ)
        ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat g ξ) := by
  simp_rw [cliffordPairingC_real_smul, cliffordHat_eq_integral_cexp_neg]
  rw [integral_smul, integral_neg_eq_self (fun b : E => cliffordPairingC m
      (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • f y) (∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • g y)),
    integral_cliffordPairingC_integral_cexp_smul hfm hf1 hf2 hgm hg1 hg2, smul_smul,
    show ((2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) * ((2 * π) ^ m : ℝ)) = 1 from
      two_pi_rpow_neg_mul_self_mul_pow, one_smul]

/-- **Theorem 2.1, the norms** [BDeSS06d, Theorem 2.1] (preprint, p. 11):
`‖f‖₂² = ‖𝓕[f]‖₂²`, i.e. `∫ |f|² = ∫ |𝓕[f]|²`, for `f ∈ L¹ ∩ L²`. -/
theorem integral_norm_sq_eq_normalizedCliffordHat {f : E → V} (hfm : Measurable f)
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = ∫ ξ, ‖(2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ‖ ^ 2 := by
  simp_rw [norm_smul, mul_pow, cliffordHat_eq_integral_cexp_neg]
  rw [integral_const_mul, integral_neg_eq_self (fun b : E =>
      ‖∫ y, Complex.exp (Complex.I * ⟪b, y⟫) • f y‖ ^ 2), (memLp_integral_cexp_smul hfm hf1 hf2).2,
    ← mul_assoc, Real.norm_eq_abs, abs_of_pos (by positivity), sq,
    two_pi_rpow_neg_mul_self_mul_pow, one_mul]

/-! ## Proposition 2.1: the multiplication and differentiation rules -/

/-- **Proposition 2.1 (ii) [the differentiation rule]** [BDeSS06d, Proposition 2.1] (preprint,
p. 11): `𝓕[∂_x f](ξ) = iξ 𝓕[f](ξ)`, with `𝓕 = (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩}`, for `f` differentiable off
the origin with `f`, `∂ⱼf` integrable and `|x|⁻¹|f|` integrable on the unit ball, `m ≥ 1`
(`cliffordHat_diracC_of_integrable`). -/
theorem normalizedCliffordHat_diracC (hm : 0 < m) {f : E → V}
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hint : Integrable f)
    (hint' : ∀ j : Fin m, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
    (h0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (Metric.ball 0 1)) (ξ : E) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (diracC m f) ξ =
      Complex.I • cliffordCoordMul (cliffordVecCL m ξ)
        ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) := by
  rw [cliffordHat_diracC_of_integrable hm hdiff hint hint' h0, ← Complex.coe_smul,
    ← Complex.coe_smul, cliffordCoordMul_smul_right, smul_comm]

/-- The derivative of `ξ ↦ e^{−i⟨x, ξ⟩} v`: `h ↦ ⟨x, h⟩ (−i e^{−i⟨x, ξ⟩}) v`. -/
theorem hasFDerivAt_cexp_neg_inner_smul (x : E) (v : V) (ξ : E) :
    HasFDerivAt (fun ξ : E => Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • v)
      ((innerSL ℝ x).smulRight ((-Complex.I * Complex.exp (-(Complex.I * ⟪x, ξ⟫))) • v)) ξ := by
  have h1 : HasFDerivAt (fun ξ : E => ((⟪x, ξ⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ x)) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp ξ (innerSL ℝ x).hasFDerivAt
  have h2 := ((h1.const_mul Complex.I).neg.cexp).smul_const v
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
    ← Complex.coe_smul, Pi.neg_apply]
  congr 1
  simp
  ring

/-- **The derivative of the Fourier integral**: for `f` and `|x| |f|` integrable,
`∂_h f̂(ξ) = ∫ ⟨x, h⟩ (−i e^{−i⟨x, ξ⟩}) f(x) dx`. -/
theorem hasFDerivAt_cliffordHat {f : E → V} (hf : Integrable f)
    (hxf : Integrable fun x => ‖x‖ * ‖f x‖) (ξ : E) :
    HasFDerivAt (cliffordHat f)
      (∫ x, (innerSL ℝ x).smulRight ((-Complex.I * Complex.exp (-(Complex.I * ⟪x, ξ⟫))) • f x)) ξ := by
  have hcexp : ∀ ξ' : E, Continuous fun x : E => Complex.exp (-(Complex.I * ⟪x, ξ'⟫)) :=
    fun ξ' => by fun_prop
  have hnorm : ∀ (x ξ' : E), ‖Complex.exp (-(Complex.I * ⟪x, ξ'⟫))‖ = 1 := fun x ξ' => by
    rw [Complex.norm_exp]; simp
  have hF'meas : ∀ ξ' : E, AEStronglyMeasurable (fun x : E => (innerSL ℝ x).smulRight
      ((-Complex.I * Complex.exp (-(Complex.I * ⟪x, ξ'⟫))) • f x)) volume := fun ξ' =>
    (ContinuousLinearMap.smulRightL ℝ E V).continuous₂.comp_aestronglyMeasurable₂
      (innerSL ℝ).continuous.aestronglyMeasurable
      ((continuous_const.mul (hcexp ξ')).aestronglyMeasurable.smul hf.1)
  have hbound : ∀ (ξ' x : E), ‖(innerSL ℝ x).smulRight
      ((-Complex.I * Complex.exp (-(Complex.I * ⟪x, ξ'⟫))) • f x)‖ ≤ ‖x‖ * ‖f x‖ := fun ξ' x => by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul, norm_mul,
      norm_neg, Complex.norm_I, hnorm, one_mul, one_mul]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun x => ‖x‖ * ‖f x‖)
    Filter.univ_mem (Eventually.of_forall fun ξ' =>
      (hcexp ξ').aestronglyMeasurable.smul hf.1) ?_ (hF'meas ξ)
    (Eventually.of_forall fun x ξ' _ => hbound ξ' x) hxf
    (Eventually.of_forall fun x ξ' _ => hasFDerivAt_cexp_neg_inner_smul x (f x) ξ')
  refine hf.norm.mono' ((hcexp ξ).aestronglyMeasurable.smul hf.1)
    (Eventually.of_forall fun x => ?_)
  show ‖Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x‖ ≤ ‖f x‖
  rw [norm_smul, hnorm, one_mul]

/-- **Proposition 2.1 (i) [the multiplication rule], unnormalized**: for `f` and `|x| |f|`
integrable, `(x f)^(ξ) = i ∂_ξ f̂(ξ)`, `x f(x)` the Clifford product of the vector `x` with `f(x)`. -/
theorem cliffordHat_cliffordVecCL_mul {f : E → V} (hf : Integrable f)
    (hxf : Integrable fun x => ‖x‖ * ‖f x‖) (ξ : E) :
    cliffordHat (fun x => cliffordCoordMul (cliffordVecCL m x) (f x)) ξ =
      Complex.I • diracC m (cliffordHat f) ξ := by
  set c : E → ℂ := fun x => Complex.exp (-(Complex.I * ⟪x, ξ⟫)) with hc
  have hcexp : Continuous c := by simp only [hc]; fun_prop
  have hnorm : ∀ x : E, ‖c x‖ = 1 := fun x => by
    simp only [hc]; rw [Complex.norm_exp]; simp
  set g : Fin m → E → V := fun j x => ((x j : ℂ) * c x) • f x with hg
  have hgi : ∀ j, Integrable (g j) := fun j => by
    refine hxf.mono' ((Complex.continuous_ofReal.comp (continuous_apply j |>.comp
      (PiLp.continuous_ofLp 2 _))).mul hcexp |>.aestronglyMeasurable.smul hf.1)
      (Eventually.of_forall fun x => ?_)
    rw [hg]
    simp only
    rw [norm_smul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  -- the left side
  have hL : cliffordHat (fun x => cliffordCoordMul (cliffordVecCL m x) (f x)) ξ =
      ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j) (∫ x, g j x) := by
    rw [cliffordHat]
    have hpt : ∀ x : E, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) •
        cliffordCoordMul (cliffordVecCL m x) (f x) =
        ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j) (g j x) := fun x => by
      rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left, hg]
      simp only [map_smul, smul_smul, hc]
      ring_nf
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ => (cliffordMulC _).integrable_comp (hgi j)]
    exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.integral_comp_comm _ (hgi j)
  -- the right side
  have hD := hasFDerivAt_cliffordHat hf hxf ξ
  have hF'int : Integrable fun x : E => (innerSL ℝ x).smulRight
      ((-Complex.I * Complex.exp (-(Complex.I * ⟪x, ξ⟫))) • f x) := by
    refine hxf.mono' ((ContinuousLinearMap.smulRightL ℝ E V).continuous₂.comp_aestronglyMeasurable₂
      (innerSL ℝ).continuous.aestronglyMeasurable
      ((continuous_const.mul hcexp).aestronglyMeasurable.smul hf.1))
      (Eventually.of_forall fun x => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul, norm_mul,
      norm_neg, Complex.norm_I, one_mul]
    exact le_of_eq (by rw [show Complex.exp (-(Complex.I * ⟪x, ξ⟫)) = c x from rfl, hnorm, one_mul])
  have hR : Complex.I • diracC m (cliffordHat f) ξ =
      ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j) (∫ x, g j x) := by
    rw [diracC, hD.fderiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ContinuousLinearMap.integral_apply hF'int, ← integral_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, hg, hc, ← Complex.coe_smul, smul_smul]
    congr 1
    simp only [one_mul, conj_trivial]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hL, hR]

/-- **Proposition 2.1 (i) [the multiplication rule]** [BDeSS06d, Proposition 2.1] (preprint,
p. 11): `𝓕[x f(x)](ξ) = i ∂_ξ 𝓕[f(x)](ξ)`, with `𝓕 = (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩}`, for `f` and
`|x| |f|` integrable. -/
theorem normalizedCliffordHat_cliffordVecCL_mul {f : E → V} (hf : Integrable f)
    (hxf : Integrable fun x => ‖x‖ * ‖f x‖) (ξ : E) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (fun x => cliffordCoordMul (cliffordVecCL m x) (f x)) ξ =
      Complex.I • diracC m (fun ξ => (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) ξ := by
  rw [cliffordHat_cliffordVecCL_mul hf hxf]
  have hd := (hasFDerivAt_cliffordHat hf hxf ξ).differentiableAt
  rw [diracC, diracC, fderiv_fun_const_smul hd, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, smul_comm]

/-! ## Theorem 2.2: Stokes's theorem -/

section Stokes

variable {n : ℕ}

/-- **Theorem 2.2 for `f ≡ 1`** [BDeSS06d, Theorem 2.2] (preprint, p. 12), on a ball `C ⊆ Ω`:
`∫_{∂C} dσ_x g(x) = ∫_C (∂_x g) dV(x)`. -/
theorem ballFluxMul_one_eq_integral_stokes {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hC : euclideanClosedBall c R ⊆ Ω)
    (hg : CliffordContDiffOn 1 g Ω) :
    ballFluxMul c R (fun _ => 1) g = ∫ x in euclideanBall c R,
      cliffordCoordinates (smoothDirac g) x := by
  rw [ballFluxMul_eq_integral hR hΩ hC ((cliffordSmoothOn_const 1 Ω).cliffordContDiffOn 1) hg]
  congr 1
  funext x
  simp [smoothRightDirac, smoothPartial_const]

end Stokes

/-! ## Theorem 2.3: the Funk–Hecke theorem -/

/-- **Theorem 2.3 [the Funk–Hecke theorem]** [BDeSS06d, Theorem 2.3] (preprint, p. 12): for a solid
spherical harmonic `S_k` of degree `k` (a homogeneous harmonic polynomial `p`), `f` continuous on
`[−1, 1]`, `η ∈ S^{m−1}` and `m ≥ 2`,
`∫_{S^{m−1}} f(⟨ω, η⟩) S_k(ω) dS(ω) = A_{m−1} S_k(η) ∫_{−1}^{1} f(t) (1 − t²)^{(m−3)/2} P_k(t) dt`,
`A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` and `P_k = P_{k,m}` the Legendre polynomial of degree `k` in
`ℝᵐ` (`legendreSpace`). -/
theorem integral_sphere_comp_inner_mul_solidHarmonic (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m) :
    ∫ ω : unitSphere m, f ⟪(ω : E), (η : E)⟫ * MvPolynomial.eval (WithLp.ofLp (ω : E)) p
        ∂sphereMeasure m =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) p *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t := by
  have hFH := integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hf
    (Submodule.mem_map_of_mem (f := scalarSphereRestrict m) hp) η
  change ∫ ω, f ⟪(ω : E), (η : E)⟫ * MvPolynomial.eval (WithLp.ofLp (ω : E)) p ∂sphereMeasure m =
    funkHeckeCoefficient m k f * MvPolynomial.eval (WithLp.ofLp (η : E)) p at hFH
  rw [hFH, funkHeckeCoefficient_eq_legendreSpace hm hf]
  ring

/-! ## Proposition 2.2 -/

/-- The weight `(1 − t²)^{(m−3)/2} P_{k,m}(t)` is integrable on `[−1, 1]` for `m ≥ 2`. -/
theorem intervalIntegrable_legendreSpaceWeight (hm : 2 ≤ m) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t)
      volume (-1) 1 := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn
    (Polynomial.continuous _).continuousOn

/-- **The first display of the proof of Proposition 2.2** [BDeSS06d, Proposition 2.2]
(preprint, p. 13), Funk–Hecke applied to `t ↦ e^{−irρt}` (its real and imaginary parts): for a solid
spherical harmonic `S_k` of degree `k`, `m ≥ 2` and real `r, ρ`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω)
  = A_{m−1} S_k(η) ∫_{−1}^{1} exp(−irρt) (1 − t²)^{(m−3)/2} P_k(t) dt`. -/
theorem integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_legendre (hm : 2 ≤ m) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m)
    (r ρ : ℝ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : E)) p : ℂ) ∂sphereMeasure m =
      ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (-(Complex.I * (r * ρ * t))) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) := by
  set S : unitSphere m → ℝ := fun ω => MvPolynomial.eval (WithLp.ofLp (ω : E)) p with hS
  have hSc : Continuous S :=
    continuous_of_mem_sphericalHarmonicSubmodule
      (Submodule.mem_map_of_mem (f := scalarSphereRestrict m) hp)
  have hcos := integral_sphere_comp_inner_mul_solidHarmonic hm
    (f := fun t => Real.cos (r * ρ * t)) (by fun_prop) hp η
  have hsin := integral_sphere_comp_inner_mul_solidHarmonic hm
    (f := fun t => Real.sin (r * ρ * t)) (by fun_prop) hp η
  have hinner : Continuous fun ω : unitSphere m => ⟪(ω : E), (η : E)⟫ :=
    continuous_subtype_val.inner continuous_const
  have hic : Integrable (fun ω : unitSphere m => ((Real.cos (r * ρ * ⟪(ω : E), (η : E)⟫) * S ω : ℝ) : ℂ))
      (sphereMeasure m) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_cos.comp
      (continuous_const.mul hinner)).mul hSc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have his : Integrable (fun ω : unitSphere m =>
      Complex.I * ((Real.sin (r * ρ * ⟪(ω : E), (η : E)⟫) * S ω : ℝ) : ℂ)) (sphereMeasure m) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
      (continuous_const.mul hinner)).mul hSc))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hW := intervalIntegrable_legendreSpaceWeight hm k
  have hofR : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (-1) 1 →
      IntervalIntegrable (fun t => (g t : ℂ)) volume (-1) 1 := fun h => ⟨h.1.ofReal, h.2.ofReal⟩
  have hjc : IntervalIntegrable (fun t : ℝ => ((Real.cos (r * ρ * t) *
      ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) : ℝ) : ℂ)) volume (-1) 1 :=
    hofR (hW.continuousOn_mul (by fun_prop))
  have hjs : IntervalIntegrable (fun t : ℝ => Complex.I * ((Real.sin (r * ρ * t) *
      ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) : ℝ) : ℂ)) volume (-1) 1 :=
    (hofR (hW.continuousOn_mul (by fun_prop))).const_mul _
  have e1 : ∀ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
      (S ω : ℂ) = ((Real.cos (r * ρ * ⟪(ω : E), (η : E)⟫) * S ω : ℝ) : ℂ) -
        Complex.I * ((Real.sin (r * ρ * ⟪(ω : E), (η : E)⟫) * S ω : ℝ) : ℂ) := fun ω => by
    rw [show (r : ℂ) * ρ * (⟪(ω : E), (η : E)⟫ : ℝ) = ((r * ρ * ⟪(ω : E), (η : E)⟫ : ℝ) : ℂ) by
      push_cast; ring, ClassicalAnalysis.exp_neg_I_mul_ofReal]
    push_cast
    ring
  have e2 : ∀ t : ℝ, Complex.exp (-(Complex.I * (r * ρ * t))) *
      (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) =
      ((Real.cos (r * ρ * t) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) : ℝ) : ℂ) -
      Complex.I * ((Real.sin (r * ρ * t) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) : ℝ) : ℂ) := fun t => by
    rw [show (r : ℂ) * ρ * t = ((r * ρ * t : ℝ) : ℂ) by push_cast; ring, ClassicalAnalysis.exp_neg_I_mul_ofReal]
    push_cast
    ring
  change ∫ ω, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) * (S ω : ℂ)
    ∂sphereMeasure m = _
  simp_rw [e1, e2]
  rw [integral_sub hic his, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    intervalIntegral.integral_sub hjc hjs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  change ((∫ ω, Real.cos (r * ρ * ⟪(ω : E), (η : E)⟫) *
      MvPolynomial.eval (WithLp.ofLp (ω : E)) p ∂sphereMeasure m : ℝ) : ℂ) -
    Complex.I * ((∫ ω, Real.sin (r * ρ * ⟪(ω : E), (η : E)⟫) *
      MvPolynomial.eval (WithLp.ofLp (ω : E)) p ∂sphereMeasure m : ℝ) : ℂ) = _
  rw [hcos, hsin]
  have ec : ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * t) *
      ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) =
      ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * t) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        (legendreSpace m k).eval t :=
    intervalIntegral.integral_congr fun t _ => by ring
  have es : ∫ t in (-1 : ℝ)..1, Real.sin (r * ρ * t) *
      ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) =
      ∫ t in (-1 : ℝ)..1, Real.sin (r * ρ * t) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        (legendreSpace m k).eval t :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [ec, es]
  push_cast
  ring

/-- **Display (5)** [BDeSS06d, Proposition 2.2, (5)] (preprint, p. 13), by `t ↦ −t` and the parity
`P_k(−t) = (−1)ᵏ P_k(t)` (`C_k^λ(−x) = (−1)ᵏ C_k^λ(x)`, `T_k` for `m = 2`): for `m ≥ 2` and real
`r, ρ`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω)
  = (−1)ᵏ A_{m−1} S_k(η) ∫_{−1}^{1} exp(irρt) (1 − t²)^{(m−3)/2} P_k(t) dt`. -/
theorem integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow (hm : 2 ≤ m) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m)
    (r ρ : ℝ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : E)) p : ℂ) ∂sphereMeasure m =
      (-1) ^ k * ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) := by
  rw [integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_legendre hm hp η r ρ]
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t : ℝ =>
    Complex.exp (-(Complex.I * (r * ρ * t))) *
      (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ)
  simp only [neg_neg] at h
  rw [← h]
  have e : ∀ t : ℝ, Complex.exp (-(Complex.I * (r * ρ * ((-t : ℝ) : ℂ)))) *
      (((1 - (-t) ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval (-t) : ℝ) : ℂ) =
      (-1) ^ k * (Complex.exp (Complex.I * (r * ρ * t)) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ)) := by
    intro t
    rw [legendreSpace_eval_neg, neg_sq]
    push_cast
    ring_nf
  simp only [e, intervalIntegral.integral_const_mul]
  ring

/-- **The Bessel integral of the proof of Proposition 2.2** [BDeSS06d, Proposition 2.2]
(preprint, p. 13), cited there from [18]: for `m ≥ 2` and `r, ρ > 0`,
`∫_{−1}^{1} exp(irρt) (1 − t²)^{(m−3)/2} P_k(t) dt
  = iᵏ 2^{m/2−1} √π Γ((m − 1)/2) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`.
For `m ≥ 3` it is Gegenbauer's integral (`integral_cexp_mul_gegenbauer`, `λ = (m − 2)/2`) with
`P_k = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}` (`legendreSpace_eval`) and the duplication formula;
for `m = 2`, `P_k = T_k` and it is `integral_cexp_mul_chebyshev_T`. -/
theorem integral_cexp_mul_legendreSpace (hm : 2 ≤ m) (k : ℕ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) =
      Complex.I ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) := by
  have ha : 0 < ρ * r := mul_pos hρ hr
  have hc : ∀ t : ℝ, Complex.I * (r * ρ * t) = Complex.I * ((ρ * r : ℝ) : ℂ) * t := fun t => by
    push_cast; ring
  simp_rw [hc]
  rcases hm.eq_or_lt with rfl | hm3
  · -- `m = 2`: Chebyshev
    have h := integral_cexp_mul_chebyshev_T k ha
    have e : ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ρ * r : ℝ) : ℂ) * t) *
        (((1 - t ^ 2) ^ ((((2 : ℕ) : ℝ) - 3) / 2) * (legendreSpace 2 k).eval t : ℝ) : ℂ) =
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ρ * r : ℝ) : ℂ) * t) *
          (((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * (Chebyshev.T ℝ k).eval t : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [legendreSpace, ↓reduceIte]
      norm_num
    rw [e, h, show (((2 : ℕ) : ℝ) / 2 - 1) = 0 by norm_num, show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by
      norm_num, show (1 - ((2 : ℕ) : ℝ) / 2) = 0 by norm_num, Real.Gamma_one_half_eq, rpow_zero,
      rpow_zero, show (k : ℝ) + ((2 : ℕ) : ℝ) / 2 - 1 = k by norm_num]
    rw [mul_comm (Complex.I ^ k)]
    congr 2
    rw [one_mul, mul_one, Real.mul_self_sqrt pi_pos.le]
  · -- `m ≥ 3`: Gegenbauer with `λ = (m − 2)/2`
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    set μ : ℝ := ((m : ℝ) - 2) / 2 with hμ
    have hμ0 : 0 < μ := by rw [hμ]; linarith
    have hG := integral_cexp_mul_gegenbauer hμ0 k ha
    have hw : ((m : ℝ) - 3) / 2 = μ - 1 / 2 := by rw [hμ]; ring
    have e : ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ρ * r : ℝ) : ℂ) * t) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) =
        ((((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ρ * r : ℝ) : ℂ) * t) *
          (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [legendreSpace_eval (by omega), hw]
      push_cast
      ring
    rw [e, hG]
    -- the constants
    have hΓk : Gamma (k + 2 * μ) = ((k + m - 3) ! : ℝ) := by
      rw [show (k : ℝ) + 2 * μ = ((k + m - 3 : ℕ) : ℝ) + 1 by
        rw [hμ, Nat.cast_sub (by omega)]; push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hΓ2 : Gamma (2 * μ) = ((m - 3) ! : ℝ) := by
      rw [show 2 * μ = ((m - 3 : ℕ) : ℝ) + 1 by
        rw [hμ, Nat.cast_sub (by omega)]; push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hdup := Real.Gamma_mul_Gamma_add_half μ
    rw [hΓ2] at hdup
    have hΓμ : 0 < Gamma μ := Gamma_pos_of_pos hμ0
    have hG' : Gamma (μ + 1 / 2) = ((m - 3) ! : ℝ) * 2 ^ (1 - 2 * μ) * √π / Gamma μ := by
      rw [eq_div_iff hΓμ.ne', mul_comm]; exact hdup
    have e1 : ((m : ℝ) - 1) / 2 = μ + 1 / 2 := by rw [hμ]; ring
    have e2 : (m : ℝ) / 2 - 1 = μ := by rw [hμ]; ring
    have e3 : 1 - (m : ℝ) / 2 = -μ := by rw [hμ]; ring
    have e4 : (k : ℝ) + (m : ℝ) / 2 - 1 = k + μ := by rw [hμ]; ring
    have h2a : (2 : ℝ) ^ (1 - μ) = 2 ^ μ * 2 ^ (1 - 2 * μ) := by
      rw [← rpow_add (by norm_num)]; ring_nf
    have key : (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (π * 2 ^ (1 - μ) * Gamma (k + 2 * μ) / ((k ! : ℝ) * Gamma μ) * (ρ * r) ^ (-μ) *
          besselJ (k + μ) (ρ * r)) =
        2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) * (ρ * r) ^ (1 - (m : ℝ) / 2) *
          besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) := by
      rw [e1, e2, e3, e4, hΓk, hG', h2a]
      have hf1 : ((k + m - 3) ! : ℝ) ≠ 0 := by positivity
      have hf2 : (k ! : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      rw [Real.sq_sqrt pi_pos.le]
      ring
    rw [← key]
    push_cast
    ring

/-- **Equation (5) evaluated** [BDeSS06d, Proposition 2.2] (preprint, p. 13): for `m ≥ 2` and
`r, ρ > 0`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω)
  = (−i)ᵏ 2^{m/2−1} √π Γ((m − 1)/2) A_{m−1} S_k(η) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`. -/
theorem integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_sphereArea (hm : 2 ≤ m) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : E)) p : ℂ) ∂sphereMeasure m =
      (-Complex.I) ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
        (2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) p * (ρ * r) ^ (1 - (m : ℝ) / 2) *
        besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) := by
  rw [integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow hm hp η r ρ,
    integral_cexp_mul_legendreSpace hm k hr hρ, neg_pow]
  push_cast
  ring

/-- **Proposition 2.2** [BDeSS06d, Proposition 2.2] (preprint, p. 12): for a solid spherical
harmonic `S_k` of degree `k` (a homogeneous harmonic polynomial `p`), `m ≥ 2`, `r, ρ > 0` and
`η ∈ S^{m−1}`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−i)ᵏ (2π)^{m/2} S_k(η) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`.
The cases `k = 0, 1` are `integral_sphere_cexp_neg_inner` and `integral_sphere_cexp_neg_inner_smul`. -/
theorem integral_sphere_cexp_neg_inner_mul_solidHarmonic (hm : 2 ≤ m) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : E)) p : ℂ) ∂sphereMeasure m =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * MvPolynomial.eval (WithLp.ofLp (η : E)) p *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) := by
  rw [integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_sphereArea hm hp η hr hρ]
  congr 3
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hΓ : 0 < Gamma (((m : ℝ) - 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hA : 2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
      (2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) = (2 * π) ^ ((m : ℝ) / 2) := by
    rw [mul_rpow (by norm_num) pi_pos.le, Real.sqrt_eq_rpow]
    have h1 : (2 : ℝ) ^ ((m : ℝ) / 2 - 1) * 2 = 2 ^ ((m : ℝ) / 2) := by
      rw [← rpow_add_one (by norm_num)]; ring_nf
    have h2 : π ^ (1 / 2 : ℝ) * π ^ (((m : ℝ) - 1) / 2) = π ^ ((m : ℝ) / 2) := by
      rw [← rpow_add pi_pos]; ring_nf
    field_simp
    rw [← h1, ← h2]
    ring_nf
  rw [hA]

end CliffordAnalysis
