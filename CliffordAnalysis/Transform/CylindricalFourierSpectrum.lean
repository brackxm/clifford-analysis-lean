/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourier
public import CliffordAnalysis.Transform.FourierBesselSpectrum
public import CliffordAnalysis.Spherical.FunkHeckeSpace
public import ClassicalAnalysis.Fourier.CylindricalSpectrumSeries

/-!
# The cylindrical Fourier spectrum of the Clifford–Hermite functions `φ_{0,k,j}`, `φ_{1,k,j}`

[BDeSS10b, §4.3, pp. 7–10].  With `P` a left solid inner spherical monogenic of degree `k`
(`P ∈ homogeneousMonogenicSubmodule m k`), `e^{−|x|²/2} P(x)` (`gaussMonogenic`) and
`e^{−|x|²/2} x P(x)` (`gaussVecMonogenic`):

`𝓕_cyl[e^{−|x|²/2} P(x)](ξ) = ₁F₁(1 − m/2; (k + 1)/2; |ξ|²/2) e^{−|ξ|²/2} P(ξ)` (`k` even),
`= −₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} P(ξ)` (`k` odd),
`𝓕_cyl[e^{−|x|²/2} x P(x)](ξ)
  = (k + m − 1)/(k + 1) ₁F₁(1 − m/2; (k + 3)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P(ξ)`
(`k` even), `= ₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P(ξ)` (`k` odd),

with the intermediate displays of the paper: the kernel decomposition (2), the Funk–Hecke forms,
(3), and the series of p. 9.

The proof follows the paper for `m ≥ 3`:

* `integral_cylKernelR_gaussMonogenic` — with `x ∧ ξ = −⟨x, ξ⟩ − ξx` the integrand splits into a
  `cos` piece against `P`, a `sinc` piece against `⟨x, η⟩ P` and a `sinc` piece against `x P`
  (harmonic of degree `k + 1`); each is a Funk–Hecke integral
  (`integral_gaussian_profile_smul_realize`), and parity in `t` kills the `sinc` pieces for even
  `k` and the `cos` piece for odd `k`; these steps hold under any radial factor `u(|x|)` of
  temperate growth (`integral_cylKernelR_radial_smul_gaussMonogenic`,
  `cylFourier_radial_smul_gaussMonogenic_even_funkHecke`, `_odd_funkHecke`), `u = 1` here;
* the `cos` and `sinc` series are integrated term by term
  (`ClassicalAnalysis/Fourier/CylindricalSpectrumSeries.lean`), the angular integrals are (4) in its even
  form and vanish below `k`, and the coefficients collapse to those of
  `₁F₁((k + m − 1)/2; (k + 1)/2; −ρ²/2)`, resp. `₁F₁((k + m)/2; (k + 2)/2; −ρ²/2)`
  (`cylFourier_gaussMonogenic_even_kummer`, `cylFourier_gaussMonogenic_odd_kummer`); Kummer's
  transformation gives the paper's form;
* for `x P`, `e^{−|x|²/2} x P = −∂(e^{−|x|²/2} P)` and Proposition 2
  (`cylFourier_gaussVecMonogenic_eq`) reduce to the scalar case plus
  `(m − 2)(2π)^{−m/2} ξ ∫ sinc|x ∧ ξ| e^{−|x|²/2} P`, which vanishes for odd `k` and is again a
  series for even `k` (`integral_sinc_smul_gaussMonogenic_even`).

In dimension two the cylindrical transform is the Fourier–Bessel transform
(`cylFourier_two_eq_fourierBessel`), whose eigenvalues on `φ_{0,P}` are `±1`
(`cylFourier_two_gaussMonogenic`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `x ↦ e^{−|x|²/2} P(x)`. -/
def gaussMonogenic (P : CliffordPolynomial m) (x : E) : CliffordCoordVec m :=
  Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))

/-- `x ↦ e^{−|x|²/2} x P(x)`. -/
def gaussVecMonogenic (P : CliffordPolynomial m) (x : E) : CliffordCoordVec m :=
  Real.exp (-‖x‖ ^ 2 / 2) •
    cliffordC m (euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x))

/-- The area `A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` of `S^{m−2}`. -/
def cylSphereArea (m : ℕ) : ℝ := 2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)

/-- **[BDeSS10b, p. 7]**: `φ_{0,k,j}` is, up to constants, `P_k(x) e^{−|x|²/2}`:
`φ_{0,P}(x) = 2^{k/2} e^{−|x|²/2} P(x)`. -/
theorem cliffordHermiteFunction_zero_eq_gaussMonogenic {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : E) :
    cliffordHermiteFunction m 0 P x = ((√2 ^ k : ℝ) : ℂ) • gaussMonogenic P x := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hx : (fun j => √2 * x j) = √2 • WithLp.ofLp x := funext fun j => rfl
  rw [cliffordHermiteFunction_zero_apply, sqrtTwoRealizeC, gaussMonogenic, hx,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, map_smul, Complex.coe_smul,
    smul_comm]

/-- **[BDeSS10b, p. 10]**: `φ_{1,k,j}` is, up to constants, `e^{−|x|²/2} x P_k(x)`:
`φ_{1,P}(x) = 2^{(k+1)/2} e^{−|x|²/2} x P(x)`. -/
theorem cliffordHermiteFunction_one_eq_gaussVecMonogenic {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : E) :
    cliffordHermiteFunction m 1 P x = ((√2 ^ (k + 1) : ℝ) : ℂ) • gaussVecMonogenic P x := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hx : (fun j => √2 * x j) = √2 • WithLp.ofLp x := funext fun j => rfl
  have h1 : cliffordHermite 1 P = polynomialPosition P := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cliffordHermite_succ, cliffordHermite_zero,
      show polynomialDirac P = 0 from hPm, sub_zero]
  rw [cliffordHermiteFunction_apply, h1, hx,
    cliffordPolynomialRealize_smul_of_mem_homogeneous (polynomialPosition_mem_homogeneous hPh),
    cliffordPolynomialRealize_polynomialPosition, gaussVecMonogenic, map_smul, Complex.coe_smul,
    smul_comm]
  rfl

/-! ## The kernel in polar form -/

/-- `x ∧ ξ = −⟨x, ξ⟩ − ξ x`. -/
theorem euclideanWedge_eq_neg_inner_sub (x ξ : E) :
    euclideanWedge x ξ = -algebraMap ℝ _ ⟪x, ξ⟫ - euclideanVec ξ * euclideanVec x := by
  have h := euclideanVec_mul_add_mul x ξ
  rw [euclideanWedge_eq, eq_sub_of_add_eq h, show -2 * ⟪x, ξ⟫ = -⟪x, ξ⟫ + -⟪x, ξ⟫ by ring,
    map_add, map_neg]
  abel

/-- `|x| (⟨x, η⟩/|x|) = ⟨x, η⟩`, also at `x = 0`. -/
theorem norm_mul_inner_div_norm (x η : E) : ‖x‖ * (⟪x, η⟫ / ‖x‖) = ⟪x, η⟫ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx)

/-- `⟨x, ρη⟩ = |x| ρ (⟨x, η⟩/|x|)`. -/
theorem inner_smul_eq_norm_mul (x η : E) (ρ : ℝ) :
    ⟪x, ρ • η⟫ = ‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) := by
  rw [real_inner_smul_right, mul_comm ‖x‖, mul_assoc, norm_mul_inner_div_norm]

/-- `|x ∧ ρη| = |x| ρ √(1 − (⟨x, η⟩/|x|)²)` for `ρ ≥ 0`, `|η| = 1`. -/
theorem wedgeNorm_smul_unit (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    wedgeNorm x (ρ • η) = ‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [wedgeNorm, wedgeNormSq]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [wedgeNorm, ← Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ * ρ), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [wedgeNormSq_smul_right, wedgeNormSq, hη]
  field_simp

/-- **The kernel against a Clifford number**, `ξ = ρη`, `t = ⟨x, η⟩/|x|`, `s = |x|ρ√(1 − t²)`:
`e^{x ∧ ξ} a = cos s a − |x|ρ t sinc s a − sinc s ξ (x a)`. -/
theorem cylKernelR_smul_mul (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : EuclideanCliffordAlgebra m) :
    cylKernelR x (ρ • η) * a =
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) • a -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) • a -
        Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) •
          (euclideanVec (ρ • η) * (euclideanVec x * a)) := by
  rw [cylKernelR_eq_cos_sinc, wedgeNorm_smul_unit x hη hρ, euclideanWedge_eq_neg_inner_sub,
    inner_smul_eq_norm_mul, Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_assoc, smul_sub, smul_neg,
    smul_smul]
  module

/-- **(2)**: with `x = rω`, `ξ = ρη`, `t = ⟨ω, η⟩`,
`e^{x ∧ ξ} = cos(rρ√(1 − t²)) − rρ t sinc(rρ√(1 − t²)) − rρ η ω sinc(rρ√(1 − t²))`. -/
theorem cylKernelR_smul_unit_eq {x : E} (hx : x ≠ 0) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylKernelR x (ρ • η) =
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) • (1 : EuclideanCliffordAlgebra m) -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) • 1 -
        (‖x‖ * ρ * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
          (euclideanVec η * euclideanVec (‖x‖⁻¹ • x)) := by
  have h := cylKernelR_smul_mul x hη hρ (1 : EuclideanCliffordAlgebra m)
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [mul_one, mul_one] at h
  rw [h, euclideanVec_smul, euclideanVec_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul]
  congr 2
  field_simp

@[deprecated (since := "2026-11-18")] alias equation_2_decomposition := cylKernelR_smul_unit_eq

/-! ## The Funk–Hecke theorem against the Gaussian -/

/-- `x ↦ P(x)` has temperate growth. -/
theorem hasTemperateGrowth_realizeC (P : CliffordPolynomial m) :
    (fun x : E =>
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))).HasTemperateGrowth := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    have h : (fun x : E => cliffordC m (cliffordPolynomialRealize m (a ⊗ₜ p) (WithLp.ofLp x))) =
        fun x => MvPolynomial.eval (WithLp.ofLp x) p • cliffordC m a := funext fun x => by
      rw [← map_smul]; rfl
    rw [h]
    have hp : (fun x : E => MvPolynomial.eval (WithLp.ofLp x) p).HasTemperateGrowth := by
      convert hasTemperateGrowth_eval_comp_real E (fun j => (EuclideanSpace.proj j : E →L[ℝ] ℝ))
        p using 1
      funext x; congr 1
    exact hp.smul (Function.HasTemperateGrowth.const _)
  | add P Q hP hQ =>
    have h : (fun x : E => cliffordC m (cliffordPolynomialRealize m (P + Q) (WithLp.ofLp x))) =
        fun x => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) +
          cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)) :=
      funext fun x => by simp [map_add]
    rw [h]
    exact hP.add hQ

/-- `x ↦ |x ∧ ξ|` is continuous. -/
theorem continuous_wedgeNorm_left (ξ : E) : Continuous fun x : E => wedgeNorm x ξ := by
  refine Real.continuous_sqrt.comp ?_
  unfold wedgeNormSq; fun_prop

/-- `x ↦ φ(x) e^{−|x|²/2} Y(x)` is integrable for `φ` bounded by `1` and measurable and `Y` of
temperate growth. -/
theorem integrable_bdd_smul_gaussian_smul {φ : E → ℝ} (hφ : AEStronglyMeasurable φ)
    (hφ1 : ∀ x, |φ x| ≤ 1) {Y : E → CliffordCoordVec m} (hY : Y.HasTemperateGrowth) :
    Integrable fun x => φ x • (Real.exp (-‖x‖ ^ 2 / 2) • Y x) :=
  (integrable_gaussian_smul hY).bdd_smul 1 hφ (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hφ1 x)

/-- `∫ (G r t) w P dt` with a factor `c` pulled out: `∫ (c G) w P = c ∫ G w P`. -/
theorem intervalIntegral_const_mul_mul_mul (c : ℝ) (G w P : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, c * G t * w t * P t = c * ∫ t in (-1 : ℝ)..1, G t * w t * P t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **The Funk–Hecke theorem in space against the Gaussian**: for `Q` homogeneous of degree `j`
and harmonic, `G` continuous, `|η| = 1`, `m ≥ 2`,
`∫ e^{−|x|²/2} G(|x|, ⟨x, η⟩/|x|) Q(x) dx
  = (A_{m−1} ∫₀^∞ e^{−r²/2} r^{m−1+j} ∫_{−1}^{1} G(r, t)(1 − t²)^{(m−3)/2} P_{j,m}(t) dt dr) Q(η)`,
whenever the left integrand is integrable. -/
theorem integral_gaussian_profile_smul_realize (hm : 2 ≤ m) {j : ℕ} {Q : CliffordPolynomial m}
    (hQh : Q ∈ homogeneousCliffordSubmodule m j) (hQΔ : PolynomialHarmonic Q)
    {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) {η : E} (hη : ‖η‖ = 1)
    (hint : Integrable (fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * G ‖x‖ (⟪x, η⟫ / ‖x‖)) •
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)))) :
    ∫ x : E, (Real.exp (-‖x‖ ^ 2 / 2) * G ‖x‖ (⟪x, η⟫ / ‖x‖)) •
        cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)) =
      (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + j) *
        ∫ t in (-1 : ℝ)..1, G r t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (legendreSpace m j).eval t) •
        cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp η)) := by
  have hc : ∀ r, ContinuousOn (fun t => Real.exp (-r ^ 2 / 2) * G r t) (Icc (-1) 1) :=
    fun r => (continuous_const.mul (hG.comp (Continuous.prodMk continuous_const
      continuous_id))).continuousOn
  rw [integral_profile_smul_realize (by omega) hQh hQΔ
    (F := fun r t => Real.exp (-r ^ 2 / 2) * G r t) (fun r _ => hc r) hη hint]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [funkHeckeCoefficient_eq_legendreSpace hm (hc r), intervalIntegral_const_mul_mul_mul]
  rw [cylSphereArea]
  ring

/-! ## The transform of `e^{−|x|²/2} P(x)` in polar form -/

/-- **The three pieces of the integrand** `e^{x ∧ ρη} e^{−|x|²/2} P(x)`, `t = ⟨x, η⟩/|x|`,
`s = |x|ρ√(1 − t²)`: `e^{−|x|²/2} (cos s P(x) − ρ |x| t sinc s P(x) − sinc s ξ (x P(x)))`. -/
theorem cliffordMulC_cylKernelR_gaussMonogenic (P : CliffordPolynomial m) (x : E) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cliffordMulC (cylKernelR x (ρ • η)) (gaussMonogenic P x) =
      (Real.exp (-‖x‖ ^ 2 / 2) * Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) -
        ρ • ((Real.exp (-‖x‖ ^ 2 / 2) * (‖x‖ * (⟪x, η⟫ / ‖x‖) *
          Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) -
        cliffordMulC (euclideanVec (ρ • η))
          ((Real.exp (-‖x‖ ^ 2 / 2) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) := by
  rw [gaussMonogenic, ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC,
    cylKernelR_smul_mul x hη hρ, map_sub, map_sub, map_smul, map_smul, map_smul,
    ← cliffordMulC_cliffordC (euclideanVec (ρ • η)), cliffordPolynomialRealize_polynomialPosition,
    ContinuousLinearMap.map_smul_of_tower]
  change _ = _ - _ - _ • cliffordMulC (euclideanVec (ρ • η))
    (cliffordC m (euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x)))
  simp only [smul_sub, smul_smul]
  module

/-- `x ↦ e^{−|x|²/2} u(|x|) g(|x|ρ√(1 − (⟨x, η⟩/|x|)²)) Y(x)` is integrable for `x ↦ u(|x|)` and
`Y` of temperate growth and `g` continuous with `|g| ≤ 1`, `|η| = 1`, `ρ ≥ 0`: `g` of `|x ∧ ρη|`. -/
theorem integrable_exp_radial_mul_wedgeNorm_smul {u : ℝ → ℝ}
    (hut : (fun x : E => u ‖x‖).HasTemperateGrowth) {g : ℝ → ℝ} (hg : Continuous g)
    (hg1 : ∀ s, |g s| ≤ 1) {Y : E → CliffordCoordVec m} (hY : Y.HasTemperateGrowth) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * (u ‖x‖ *
      g (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) • Y x :=
  (integrable_bdd_smul_gaussian_smul (hg.comp (continuous_wedgeNorm_left (ρ • η))
    ).aestronglyMeasurable (fun x => hg1 _) (hut.smul hY)).congr
    (Eventually.of_forall fun x => by
      simp only [Function.comp_apply, Pi.smul_apply', smul_smul, wedgeNorm_smul_unit x hη hρ]
      congr 1
      ring)

/-- **The Funk–Hecke form of `∫ e^{x ∧ ρη} u(|x|) e^{−|x|²/2} P(x) dx`** for a continuous radial
factor `u` with `x ↦ u(|x|)` of temperate growth, `P` homogeneous monogenic of degree `k`,
`|η| = 1`, `ρ ≥ 0`, `m ≥ 2`: the `cos` piece against `P_{k,m}`, the two `sinc` pieces against
`t P_{k,m}` and `P_{k+1,m}` (the latter from `x P(x)`, harmonic of degree `k + 1`, and
`η η P(η) = −P(η)`). -/
theorem integral_cylKernelR_radial_smul_gaussMonogenic (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {u : ℝ → ℝ}
    (hu : Continuous u) (hut : (fun x : E => u ‖x‖).HasTemperateGrowth) {η : E} (hη : ‖η‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x, cliffordMulC (cylKernelR x (ρ • η)) (u ‖x‖ • gaussMonogenic P x) =
      (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, u r * Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) -
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, u r * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) +
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
          ∫ t in (-1 : ℝ)..1, u r * Real.sinc (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hQΔ := polynomialHarmonic_polynomialPosition hP
  have hI := @integrable_exp_radial_mul_wedgeNorm_smul m u hut
  have h1 := hI Real.continuous_cos Real.abs_cos_le_one (hasTemperateGrowth_realizeC P) hη hρ
  have h2 : Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * (u ‖x‖ *
      (‖x‖ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
    refine (hI Real.continuous_sinc Real.abs_sinc_le_one
      ((Function.hasTemperateGrowth_inner_left η).smul (hasTemperateGrowth_realizeC P)) hη
      hρ).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply']
    rw [smul_smul, norm_mul_inner_div_norm]
    congr 1
    ring
  have h3 := hI Real.continuous_sinc Real.abs_sinc_le_one
    (hasTemperateGrowth_realizeC (polynomialPosition P)) hη hρ
  have e1 := integral_gaussian_profile_smul_realize hm hPh hPΔ
    (G := fun r t => u r * Real.cos (r * ρ * √(1 - t ^ 2))) (by fun_prop) hη h1
  have e2 := integral_gaussian_profile_smul_realize hm hPh hPΔ
    (G := fun r t => u r * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2)))) (by fun_prop) hη h2
  have e3 := integral_gaussian_profile_smul_realize hm hQh hQΔ
    (G := fun r t => u r * Real.sinc (r * ρ * √(1 - t ^ 2))) (by fun_prop) hη h3
  beta_reduce at e1 e2 e3
  set f1 : E → CliffordCoordVec m := fun x =>
    (Real.exp (-‖x‖ ^ 2 / 2) * (u ‖x‖ * Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) with hf1
  set f2 : E → CliffordCoordVec m := fun x => (Real.exp (-‖x‖ ^ 2 / 2) * (u ‖x‖ *
      (‖x‖ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) with hf2
  set f3 : E → CliffordCoordVec m := fun x =>
    (Real.exp (-‖x‖ ^ 2 / 2) * (u ‖x‖ * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) •
      cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) with hf3
  have hsplit : ∀ x, cliffordMulC (cylKernelR x (ρ • η)) (u ‖x‖ • gaussMonogenic P x) =
      f1 x - ρ • f2 x - cliffordMulC (euclideanVec (ρ • η)) (f3 x) := fun x => by
    rw [ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cylKernelR_gaussMonogenic P x hη hρ]
    simp only [hf1, hf2, hf3, ContinuousLinearMap.map_smul_of_tower]
    module
  simp only [hsplit]
  have h12 : Integrable fun x => f1 x - ρ • f2 x := h1.sub (h2.smul ρ)
  have h3' : Integrable fun x => cliffordMulC (euclideanVec (ρ • η)) (f3 x) :=
    (cliffordMulC _).integrable_comp h3
  have h2' : Integrable fun x => ρ • f2 x := h2.smul ρ
  rw [integral_sub h12 h3', integral_sub h1 h2', integral_smul,
    (cliffordMulC _).integral_comp_comm h3, e1, e2, e3, ContinuousLinearMap.map_smul_of_tower,
    cliffordPolynomialRealize_polynomialPosition]
  change _ = _
  rw [show smoothPosition (cliffordPolynomialRealize m P) (WithLp.ofLp η) =
    euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η) from rfl,
    cliffordMulC_cliffordC, euclideanVec_smul, smul_mul_assoc, ← mul_assoc, euclideanVec_mul_self,
    hη, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, smul_smul,
    smul_smul]
  module

/-- **The Funk–Hecke form of `∫ e^{x ∧ ρη} e^{−|x|²/2} P(x) dx`**, `P` homogeneous monogenic of
degree `k`, `|η| = 1`, `ρ ≥ 0`, `m ≥ 2`: the `cos` piece against `P_{k,m}`, the two `sinc` pieces
against `t P_{k,m}` and `P_{k+1,m}` (the latter from `x P(x)`, harmonic of degree `k + 1`, and
`η η P(η) = −P(η)`). -/
theorem integral_cylKernelR_gaussMonogenic (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x, cliffordMulC (cylKernelR x (ρ • η)) (gaussMonogenic P x) =
      (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) -
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, r * t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) +
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
          ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have h := integral_cylKernelR_radial_smul_gaussMonogenic hm hP continuous_const
    (Function.HasTemperateGrowth.const (1 : ℝ)) hη hρ
  simpa only [one_smul, one_mul] using h

/-- An odd function integrates to `0` over `[−1, 1]`. -/
theorem intervalIntegral_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∫ t in (-1 : ℝ)..1, f t = 0 := by
  have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) f
  simp only [hf, intervalIntegral.integral_neg, neg_neg] at this
  linarith

/-- The weight `(1 − t²)^{(m−3)/2}` times a polynomial is integrable on `[−1, 1]`, `m ≥ 2`. -/
theorem intervalIntegrable_weight_mul_eval (hm : 2 ≤ m) (p : Polynomial ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * p.eval t) volume
      (-1) 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn
    p.continuous.continuousOn

/-- **A) `k` even**, the Funk–Hecke step for a radial factor `u` as in
`integral_cylKernelR_radial_smul_gaussMonogenic`:
`𝓕_cyl[u(|x|) e^{−|x|²/2} P_k](ρη) = A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m−1} u(r)
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr`, `m ≥ 2`. -/
theorem cylFourier_radial_smul_gaussMonogenic_even_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {u : ℝ → ℝ}
    (hu : Continuous u) (hut : (fun x : E => u ‖x‖).HasTemperateGrowth) {η : E} (hη : ‖η‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (fun x => u ‖x‖ • gaussMonogenic P x) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m - 1) * u r * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have z2 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, u r * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.neg_one_pow, neg_sq]; ring
  have z3 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, u r * Real.sinc (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, (hk.add_one).neg_one_pow, neg_sq]; ring
  rw [cylFourier_eq, integral_cylKernelR_radial_smul_gaussMonogenic hm hP hu hut hη hρ]
  simp only [z2, z3, mul_zero, integral_zero, zero_smul, sub_zero, add_zero, smul_smul,
    intervalIntegral_const_mul_mul_mul]
  rw [show m - 1 + k = k + m - 1 by omega]
  congr 1
  simp only [mul_assoc]
  ring

/-- **[BDeSS10b, p. 8], A) `k` even**, the Funk–Hecke step:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m−1}
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussMonogenic_even_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m - 1) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have h := cylFourier_radial_smul_gaussMonogenic_even_funkHecke hm hk hP continuous_const
    (Function.HasTemperateGrowth.const (1 : ℝ)) hη hρ
  simpa only [one_smul, mul_one] using h

/-! ## The power series -/

/-- **The `cos` series**: `∫₀^∞ e^{−r²/2} r^N ∫ cos(rρ√(1 − t²)) F(t) dt dr = ∑ₗ (−1)^ℓ/(2ℓ)! ρ^{2ℓ}
(∫₀^∞ e^{−r²/2} r^{2ℓ+N} dr) ∫ (1 − t²)^ℓ F(t) dt`. -/
theorem hasSum_integral_cos_series {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1)
    (N : ℕ) (ρ : ℝ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + N)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N *
        ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) * F t) :=
  hasSum_integral_Ioi_profile_series (c := fun l => (-1) ^ l / ((2 * l).factorial : ℝ))
    (fun l => by rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast])
    (fun s => (Real.hasSum_cos s).congr_fun fun l => by ring) hF N ρ

/-- **The `sinc` series**: `∫₀^∞ e^{−r²/2} r^N ∫ sinc(rρ√(1 − t²)) F(t) dt dr = ∑ₗ (−1)^ℓ/(2ℓ + 1)!
ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+N} dr) ∫ (1 − t²)^ℓ F(t) dt`. -/
theorem hasSum_integral_sinc_series {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1)
    (N : ℕ) (ρ : ℝ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + N)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) * F t) :=
  hasSum_integral_Ioi_profile_series (c := fun l => (-1) ^ l / ((2 * l + 1).factorial : ℝ))
    (fun l => by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ _)))
    (fun s => (hasSum_sinc s).congr_fun fun l => by ring) hF N ρ

/-- `(1 − t²)^ℓ (1 − t²)^β = (1 − t²)^{β + ℓ}` on `[−1, 1]`, `β > −1`. -/
theorem one_sub_sq_pow_mul_rpow {t : ℝ} (ht : t ∈ Set.uIcc (-1 : ℝ) 1) {β : ℝ} (hβ : -1 < β)
    (l : ℕ) : (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ β = (1 - t ^ 2) ^ (β + l) := by
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [mul_comm, rpow_mul_pow_eq_rpow_add_of_nonneg h0 hβ]

/-- **`P_{k,m}` in Gegenbauer form under the radial–angular integral**, `m ≥ 3`: by
`P_{k,m} = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}`,
`∫₀^∞ F(r) ∫_{−1}^{1} g(r, t) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr
  = k!(m − 3)!/(k + m − 3)! ∫₀^∞ F(r) ∫_{−1}^{1} g(r, t) (1 − t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt dr`.
-/
theorem integral_mul_weight_legendreSpace (hm : 3 ≤ m) (k : ℕ) (F : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), F r * ∫ t in (-1 : ℝ)..1, g r t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        (legendreSpace m k).eval t =
      ((k.factorial * (m - 3).factorial : ℕ) : ℝ) / ((k + m - 3).factorial : ℝ) *
        ∫ r in Ioi (0 : ℝ), F r * ∫ t in (-1 : ℝ)..1, g r t * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [legendreSpace_eval hm]
  ring

/-- **(3)**, `k` even, `m ≥ 3`: `𝓕_cyl[e^{−|x|²/2} P_k](ρη) = k!(m − 3)!/(k + m − 3)!
A_{m−1}/(2π)^{m/2} P_k(η) ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m−1} dr)
(∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} C_k^{(m−2)/2}(t) dt)`. -/
theorem cylFourier_gaussMonogenic_even_gegenbauer (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t)
      (∑' l : ℕ, (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      ((k.factorial * (m - 3).factorial : ℕ) / ((k + m - 3).factorial : ℝ) * cylSphereArea m *
        fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
          (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t with hC
  have hS := hasSum_integral_cos_series
    (intervalIntegrable_weight_mul_eval (m := m) (by omega)
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k)) (k + m - 1) ρ
  have hS' : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) * C t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) *
        ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t)) := by
    convert hS using 1
    funext l
    rw [show 2 * l + k + m - 1 = 2 * l + (k + m - 1) by omega]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith)]
    congr 2
    ring
  refine ⟨hS'.summable.hasSum, ?_⟩
  rw [cylFourier_gaussMonogenic_even_funkHecke (by omega) hk hP hη hρ, hS'.tsum_eq,
    integral_mul_weight_legendreSpace hm]
  congr 1
  ring

@[deprecated (since := "2026-11-18")] alias equation_3 := cylFourier_gaussMonogenic_even_gegenbauer

/-- Every `ξ ∈ ℝᵐ`, `m ≥ 1`, is `ρη` with `ρ ≥ 0`, `|η| = 1`. -/
theorem exists_eq_smul_unit (hm : 0 < m) (ξ : E) :
    ∃ (ρ : ℝ) (η : E), 0 ≤ ρ ∧ ‖η‖ = 1 ∧ ξ = ρ • η := by
  by_cases hξ : ξ = 0
  · exact ⟨0, EuclideanSpace.single ⟨0, hm⟩ 1, le_rfl, by simp, by simp [hξ]⟩
  · exact ⟨‖ξ‖, ‖ξ‖⁻¹ • ξ, norm_nonneg _, norm_smul_inv_norm hξ, by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ), one_smul]⟩

/-- `P(ρη) = ρᵏ P(η)` for `P` homogeneous of degree `k`. -/
theorem cliffordC_realize_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (ρ : ℝ) (η : E) :
    cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ρ • η))) =
      ρ ^ k • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul]

/-- `∫₀^∞ e^{−r²/2} r^N dr = 2^{(N+1)/2 − 1} Γ((N + 1)/2)`. -/
theorem integral_exp_mul_pow (N : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N =
      2 ^ (((N : ℝ) + 1) / 2 - 1) * Gamma (((N : ℝ) + 1) / 2) := by
  rw [← integral_Ioi_pow_mul_exp_neg_sq_div_two N]
  congr 1; funext r; ring

/-- **The angular integrals of the even series vanish below `k`**: for `2ℓ < k = 2j`,
`∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} C_k^{(m−2)/2}(t) dt = 0`. -/
theorem integral_even_angular_eq_zero (hm : 3 ≤ m) {j l : ℕ} (hl : l < j) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t = 0 := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [integral_one_sub_sq_rpow_mul_gegenbauer_even (by
      have := l.cast_nonneg (α := ℝ); linarith) _ j,
    show (2 * (l : ℝ) + m - 3) / 2 - ((m : ℝ) - 2) / 2 + 3 / 2 - j = -((j - 1 - l : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    ascPochhammer_eval_neg_natCast_of_lt (by omega)]
  simp

/-- **The terms of the even series**: for `k = 2j`, `m ≥ 3`, `ℓ = n + j`,
`k!(m − 3)!/(k + m − 3)! A_{m−1} (2π)^{−m/2} (−1)^ℓ/(2ℓ)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m−1} dr)
(∫ (1 − t²)^{(2ℓ+m−3)/2} C_k^{(m−2)/2}) = ρᵏ ((k + m − 1)/2)_n/(((k + 1)/2)_n n!) (−ρ²/2)ⁿ`. -/
theorem cylSpectrum_even_term (hm : 3 ≤ m) (j n : ℕ) (ρ : ℝ) :
    ((((2 * j).factorial * (m - 3).factorial : ℕ) : ℝ) / ((2 * j + m - 3).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m *
      ((-1) ^ (n + j) / ((2 * (n + j)).factorial : ℝ) * ρ ^ (2 * (n + j)) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * (n + j) + 2 * j + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * ((n + j : ℕ) : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t) =
      ρ ^ (2 * j) * ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n.factorial : ℝ)) * (-ρ ^ 2 / 2) ^ n) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := cylSpectrum_even_coeff hm j n
  have hN : (((2 * (j + n) + 2 * j + m - 1 : ℕ) : ℝ) + 1) / 2 =
      ((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [add_comm n j, integral_exp_mul_pow, hN, integral_one_sub_sq_rpow_mul_gegenbauer_even (by
      have := (j + n).cast_nonneg (α := ℝ); linarith) _ j, cylSphereArea, fourierBesselConst,
    show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  linear_combination (ρ ^ (2 * j) * ρ ^ (2 * n)) * hc

/-- **The even series in Kummer form**, `k = 2j`, `m ≥ 3`:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = ρᵏ ₁F₁((k + m − 1)/2; (k + 1)/2; −ρ²/2) P_k(η)`. -/
theorem cylFourier_gaussMonogenic_even_kummer (hm : 3 ≤ m) {j : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (2 * j)) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (ρ ^ (2 * j) * kummerM (((m : ℝ) - 1) / 2 + j) (1 / 2 + (j : ℝ)) (-ρ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨hS, hF⟩ := cylFourier_gaussMonogenic_even_gegenbauer hm (even_two_mul j) hP hη hρ
  rw [hF]
  congr 1
  set T : ℕ → ℝ := fun l => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + 2 * j + m - 1)) *
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t with hT
  set K : ℝ := ((((2 * j).factorial * (m - 3).factorial : ℕ) : ℝ) /
    ((2 * j + m - 3).factorial : ℝ)) * cylSphereArea m * fourierBesselConst m with hK
  have hS3 := (hasSum_nat_add_iff (f := fun l => K * T l) j).2 (by
    rw [Finset.sum_eq_zero fun l hl => by
      simp only [hT, integral_even_angular_eq_zero hm (Finset.mem_range.1 hl), mul_zero],
      add_zero]
    exact hS.mul_left K)
  simp only [hT, hK, cylSpectrum_even_term hm] at hS3
  have hM' := (hasSum_kummerM (((m : ℝ) - 1) / 2 + j) (by positivity : (0 : ℝ) < 1 / 2 + j)
    (-ρ ^ 2 / 2)).mul_left (ρ ^ (2 * j))
  rw [← hS3.unique hM', ← hS.tsum_eq, hK]

/-! ## Dimension two -/

/-- `𝓕_cyl[c f] = c 𝓕_cyl[f]`. -/
theorem cylFourier_smul_left (c : ℂ) (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => c • f x) ξ = c • cylFourier m f ξ := by
  rw [cylFourier_eq, cylFourier_eq]
  simp only [ContinuousLinearMap.map_smul]
  rw [integral_smul, smul_comm]

/-- **In dimension two the cylindrical and the Fourier–Bessel transforms agree**:
`ν = −1/2` and `1/(m − 1) = 1`. -/
theorem cylFourier_two_eq_fourierBessel (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) : cylFourier 2 f ξ = fourierBessel 2 f ξ := by
  have hK : ∀ p, cylKernel 2 p = fourierBesselKernel 2 p := fun p => by
    rw [cylKernel, fourierBesselKernel, cylKernelR, fourierBesselKernelR, fourierBesselIndex]
    norm_num
  simp only [cylFourier, fourierBessel, hK]

/-- `μ_k = 1` in dimension two for even `k`. -/
theorem fourierBesselEigenBase_two_of_even {k : ℕ} (hk : Even k) :
    fourierBesselEigenBase 2 k = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  rw [fourierBesselEigenBase_even, show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, add_comm,
    Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2),
    factorial_two_mul_eq]
  have h1 := (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `μ_k = −1` in dimension two for odd `k`. -/
theorem fourierBesselEigenBase_two_of_odd {k : ℕ} (hk : Odd k) :
    fourierBesselEigenBase 2 k = -1 := by
  obtain ⟨n, rfl⟩ := hk
  rw [fourierBesselEigenBase_odd, show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    Real.Gamma_add_one (by positivity), add_comm (n : ℝ),
    Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2),
    Nat.factorial_succ, Nat.cast_mul, factorial_two_mul_eq]
  have h1 := (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (1 / 2 + n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **The transform of `e^{−|x|²/2} P(x)` in dimension two**: `μ_k e^{−|ξ|²/2} P(ξ)`, from the
Fourier–Bessel spectrum. -/
theorem cylFourier_two_gaussMonogenic {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ homogeneousMonogenicSubmodule 2 k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    cylFourier 2 (gaussMonogenic P) ξ = fourierBesselEigenBase 2 k • gaussMonogenic P ξ := by
  have hs : ((√2 ^ k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (Real.sqrt_pos.2 two_pos).ne'
  have hfun : gaussMonogenic P = fun x =>
      ((√2 ^ k : ℝ) : ℂ)⁻¹ • cliffordHermiteFunction 2 0 P x := funext fun x => by
    rw [cliffordHermiteFunction_zero_eq_gaussMonogenic hP, smul_smul, inv_mul_cancel₀ hs,
      one_smul]
  rw [hfun, cylFourier_smul_left, cylFourier_two_eq_fourierBessel,
    ← fourierBesselC_apply le_rfl, fourierBesselC_cliffordHermiteFunction_zero le_rfl hP,
    cliffordSmoothFun.smul_apply, toSmoothC_apply, smul_comm, Complex.coe_smul]

/-- **[BDeSS10b, p. 9]**, `k` even, `m ≥ 3`, the series after (4):
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = 2^{k/2}√π/(Γ((1 − k)/2) Γ((k + m − 1)/2)) P_k(ξ)
∑_{ℓ ≥ k/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)! Γ((2ℓ + 2 − k)/2)) |ξ|^{2ℓ−k}`, the sum written
over `ℓ = k/2 + n`. -/
theorem cylFourier_gaussMonogenic_even_series (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      (2 ^ ((k : ℝ) / 2) * √π / (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2)) *
        ∑' n : ℕ, (-1) ^ (k / 2 + n) * 2 ^ (k / 2 + n) * ((k / 2 + n).factorial : ℝ) *
          Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + m - 1) / 2) /
          (((2 * (k / 2 + n)).factorial : ℝ) * Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + 2 - k) / 2)) *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [cylFourier_gaussMonogenic_even_kummer hm hP hη hρ, cliffordC_realize_smul hPh, smul_smul,
    norm_smul, Real.norm_of_nonneg hρ, hη, mul_one, show 2 * j / 2 = j by omega]
  congr 1
  rw [kummerM, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
  congr 1
  funext n
  have hc := cylSpectrum_even_series_coeff hm j n
  rw [show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  linear_combination (ρ ^ (2 * j) * ρ ^ (2 * n)) * hc.symm

/-- **[BDeSS10b, p. 9], A) `k` even**:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = ₁F₁(1 − m/2; (k + 1)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`, `m ≥ 2`. -/
theorem cylFourier_gaussMonogenic_even (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rcases hm.eq_or_lt with rfl | hm3
  · rw [cylFourier_two_gaussMonogenic hP, fourierBesselEigenBase_two_of_even hk, one_smul,
      show (1 : ℝ) - ((2 : ℕ) : ℝ) / 2 = 0 by norm_num, kummerM_zero_left, one_mul]
    rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [cylFourier_gaussMonogenic_even_kummer hm3 hP hη hρ, cliffordC_realize_smul hPh, smul_smul,
    norm_smul, Real.norm_of_nonneg hρ, hη, mul_one]
  congr 1
  have hb : (0 : ℝ) < (((2 * j : ℕ) : ℝ) + 1) / 2 := by positivity
  have h := exp_neg_mul_kummerM (1 - (m : ℝ) / 2) hb (ρ ^ 2 / 2)
  rw [show (((2 * j : ℕ) : ℝ) + 1) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) - 1) / 2 + j by
    push_cast; ring] at h
  rw [show (((2 * j : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (j : ℝ) by push_cast; ring] at h ⊢
  rw [neg_div, ← h]
  ring

/-- **The two `sinc` pieces combine**, `m ≥ 2`, for a radial factor `u` keeping the radial
integrals of bounded continuous profiles finite: `∫₀^∞ e^{−r²/2} rᴺ u(r) ∫_{−1}^{1}
sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{j',m}(t) − t P_{j,m}(t)) dt dr` is the `sinc` integral
against `P_{j',m}` minus the `t sinc` integral against `P_{j,m}`. -/
theorem integral_exp_pow_radial_mul_sinc_legendre_sub (hm : 2 ≤ m) (j j' N : ℕ) {u : ℝ → ℝ}
    (hu : ∀ {v : ℝ → ℝ → ℝ}, Continuous (Function.uncurry v) →
      (∀ r t, t ∈ Icc (-1 : ℝ) 1 → |v r t| ≤ 1) → ∀ {H : ℝ → ℝ},
        IntervalIntegrable H volume (-1) 1 → IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) *
          r ^ N * u r * ∫ t in (-1 : ℝ)..1, v r t * H t) (Ioi 0))
    (ρ : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * u r *
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m j').eval t - t * (legendreSpace m j).eval t) =
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * u r * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m j').eval t)) -
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * u r * ∫ t in (-1 : ℝ)..1,
        t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m j).eval t) := by
  have hts1 : ∀ r t : ℝ, t ∈ Icc (-1 : ℝ) 1 → |t * Real.sinc (r * ρ * √(1 - t ^ 2))| ≤ 1 :=
    fun r t ht => by
      rw [abs_mul]
      calc |t| * |Real.sinc (r * ρ * √(1 - t ^ 2))| ≤ 1 * 1 :=
            mul_le_mul (abs_le.2 ⟨ht.1, ht.2⟩) (Real.abs_sinc_le_one _) (abs_nonneg _)
              zero_le_one
        _ = 1 := one_mul 1
  have i3 := hu (v := fun r t => Real.sinc (r * ρ * √(1 - t ^ 2))) (by fun_prop)
    (fun r t _ => Real.abs_sinc_le_one _)
    (intervalIntegrable_weight_mul_eval hm (legendreSpace m j'))
  have i2 := hu (v := fun r t => t * Real.sinc (r * ρ * √(1 - t ^ 2))) (by fun_prop) hts1
    (intervalIntegrable_weight_mul_eval hm (legendreSpace m j))
  rw [← integral_sub i3 i2]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← mul_sub, ← intervalIntegral.integral_sub]
  · congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  · exact (intervalIntegrable_weight_mul_eval hm _).continuousOn_mul (by fun_prop)
  · exact (intervalIntegrable_weight_mul_eval hm _).continuousOn_mul (by fun_prop)

/-- **B) `k` odd**, the Funk–Hecke step for a radial factor `u` as in
`integral_cylKernelR_radial_smul_gaussMonogenic` and
`integral_exp_pow_radial_mul_sinc_legendre_sub`:
`𝓕_cyl[u(|x|) e^{−|x|²/2} P_k](ρη) = ρ A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m} u(r)
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`, `m ≥ 2`. -/
theorem cylFourier_radial_smul_gaussMonogenic_odd_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {u : ℝ → ℝ}
    (hu : Continuous u) (hut : (fun x : E => u ‖x‖).HasTemperateGrowth)
    (hui : ∀ {v : ℝ → ℝ → ℝ}, Continuous (Function.uncurry v) →
      (∀ r t, t ∈ Icc (-1 : ℝ) 1 → |v r t| ≤ 1) → ∀ {H : ℝ → ℝ},
        IntervalIntegrable H volume (-1) 1 → IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) *
          r ^ (k + m) * u r * ∫ t in (-1 : ℝ)..1, v r t * H t) (Ioi 0))
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (fun x => u ‖x‖ • gaussMonogenic P x) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * u r * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have z1 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, u r * Real.cos (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.neg_one_pow, neg_sq]; ring
  have e2 : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
      ∫ t in (-1 : ℝ)..1, u r * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t =
      Real.exp (-r ^ 2 / 2) * r ^ (k + m) * u r * ∫ t in (-1 : ℝ)..1,
        t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) := fun r => by
    have h := intervalIntegral.integral_const_mul (μ := volume) (a := -1) (b := 1)
      (u r * r) (fun t => t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t))
    simp only [← mul_assoc] at h
    rw [show (fun t => u r * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) =
      fun t => u r * r * t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t from
      funext fun t => by ring, h, show k + m = m - 1 + k + 1 by omega, pow_succ]
    ring_nf
  have e3 : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
      ∫ t in (-1 : ℝ)..1, u r * Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t =
      Real.exp (-r ^ 2 / 2) * r ^ (k + m) * u r * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t) := fun r => by
    rw [intervalIntegral_const_mul_mul_mul, show m - 1 + (k + 1) = k + m by omega]
    simp only [mul_assoc]
  rw [cylFourier_eq, integral_cylKernelR_radial_smul_gaussMonogenic hm hP hu hut hη hρ]
  simp only [z1, mul_zero, integral_zero, zero_smul, zero_sub, e2, e3]
  rw [integral_exp_pow_radial_mul_sinc_legendre_sub hm k (k + 1) (k + m) hui ρ]
  simp only [smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

/-- **[BDeSS10b, p. 9], B) `k` odd**, the Funk–Hecke step:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = ρ A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m}
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussMonogenic_odd_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have h := cylFourier_radial_smul_gaussMonogenic_odd_funkHecke hm hk hP continuous_const
    (Function.HasTemperateGrowth.const (1 : ℝ)) (fun hv hv1 _ hH => by
      simpa only [mul_one] using integrableOn_exp_mul_pow_mul_intervalIntegral hv hv1 hH _) hη hρ
  simpa only [one_smul, mul_one] using h

/-- **[BDeSS10b, p. 9]**: `P_{k+1,m}(t) − t P_{k,m}(t) = −k!(m − 2)!/(k + m − 2)! (1 − t²)
C_{k−1}^{m/2}(t)`, `m ≥ 3`, `k ≥ 1`. -/
theorem legendreSpace_succ_sub_mul (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t =
      -(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        (1 - t ^ 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hr := gegenbauerPolynomial_eval_recurrence_one_sub_sq ((((m' + 3 : ℕ) : ℝ) - 2) / 2) k' t
  rw [show (((m' + 3 : ℕ) : ℝ) - 2) / 2 + 1 = ((m' + 3 : ℕ) : ℝ) / 2 by ring] at hr
  rw [legendreSpace_eval hm, legendreSpace_eval hm, show k' + 1 + 1 = k' + 2 by ring,
    show k' + 2 + (m' + 3) - 3 = k' + m' + 2 by omega,
    show k' + 1 + (m' + 3) - 3 = k' + m' + 1 by omega,
    show m' + 3 - 3 = m' by omega, show m' + 3 - 2 = m' + 1 by omega,
    show k' + 1 + (m' + 3) - 2 = k' + m' + 2 by omega, show k' + 1 - 1 = k' by omega,
    Nat.factorial_succ (k' + 1), Nat.factorial_succ (k' + m' + 1), Nat.factorial_succ m']
  push_cast at hr ⊢
  have h1 : ((k' + m' + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k' : ℝ) + m' + 1 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -hr

/-- **`P_{k+1,m} − t P_{k,m}` in Gegenbauer form under the radial–angular integral**, `m ≥ 3`,
`k ≥ 1`: by `legendreSpace_succ_sub_mul`,
`∫₀^∞ F(r) ∫_{−1}^{1} g(r, t) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr
  = −k!(m − 2)!/(k + m − 2)! ∫₀^∞ F(r) ∫_{−1}^{1} g(r, t) (1 − t²)^{(m−1)/2} C_{k−1}^{m/2}(t)
    dt dr`. -/
theorem integral_mul_weight_legendreSpace_succ_sub (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (F : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), F r * ∫ t in (-1 : ℝ)..1, g r t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t) =
      -(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        ∫ r in Ioi (0 : ℝ), F r * ∫ t in (-1 : ℝ)..1, g r t * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hw := rpow_mul_pow_eq_rpow_add_of_nonneg h0 (α := ((m : ℝ) - 3) / 2) (by linarith) 1
  rw [show ((m : ℝ) - 3) / 2 + ((1 : ℕ) : ℝ) = ((m : ℝ) - 1) / 2 by push_cast; ring,
    pow_one] at hw
  rw [legendreSpace_succ_sub_mul hm hk, ← hw]
  ring

/-- **[BDeSS10b, p. 10]**, `k` odd, `m ≥ 3`:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = −k!(m − 2)!/(k + m − 2)! A_{m−1}/(2π)^{m/2} ρ P_k(η)
∫₀^∞ e^{−r²/2} r^{k+m} ∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−1)/2} C_{k−1}^{m/2}(t) dt dr`. -/
theorem cylFourier_gaussMonogenic_odd_gegenbauer (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m * ρ * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hk1 : 1 ≤ k := by obtain ⟨j, rfl⟩ := hk; omega
  rw [cylFourier_gaussMonogenic_odd_funkHecke (by omega) hk hP hη hρ,
    integral_mul_weight_legendreSpace_succ_sub hm hk1]
  congr 1
  simp only [mul_assoc]
  ring

/-- **The angular integrals of the odd series**, `m ≥ 3`, by [GR, 7.311.3]:
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{(m−1)/2} C_{2j}^{m/2}(t) dt
  = √π Γ((m − 1)/2 + ℓ + 1) (m/2)_j (−1)ʲ ((m − 1)/2 + ℓ − m/2 + 3/2 − j)_j
    / (j! Γ((m − 1)/2 + ℓ + 3/2 + j))`. -/
theorem integral_odd_angular_eq (hm : 3 ≤ m) (j l : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
      (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t) =
      √π * Gamma (((m : ℝ) - 1) / 2 + (l : ℝ) + 1) *
        (ascPochhammer ℝ j).eval ((m : ℝ) / 2) * (-1) ^ j *
        (ascPochhammer ℝ j).eval (((m : ℝ) - 1) / 2 + (l : ℝ) - (m : ℝ) / 2 + 3 / 2 - j) /
        ((j.factorial : ℝ) * Gamma (((m : ℝ) - 1) / 2 + (l : ℝ) + 3 / 2 + j)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← integral_one_sub_sq_rpow_mul_gegenbauer_even (by
    have := l.cast_nonneg (α := ℝ); linarith) _ j]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith)]

/-- **The angular integrals of the odd series vanish below `k − 1`**: for `ℓ < j`,
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{(m−1)/2} C_{2j}^{m/2}(t) dt = 0`. -/
theorem integral_odd_angular_eq_zero (hm : 3 ≤ m) {j l : ℕ} (hl : l < j) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
      (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t) = 0 := by
  rw [integral_odd_angular_eq hm, show ((m : ℝ) - 1) / 2 + (l : ℝ) - (m : ℝ) / 2 + 3 / 2 - j =
      -((j - 1 - l : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    ascPochhammer_eval_neg_natCast_of_lt (by omega)]
  simp

/-- **The terms of the odd series**: for `k = 2j + 1`, `m ≥ 3`, `ℓ = n + j`,
`k!(m − 2)!/(k + m − 2)! A_{m−1} (2π)^{−m/2} (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ}
(∫₀^∞ e^{−r²/2} r^{2ℓ+k+m} dr) (∫ (1 − t²)^ℓ (1 − t²)^{(m−1)/2} C_{k−1}^{m/2})
= ρ^{k−1} ((k + m)/2)_n/(((k + 2)/2)_n n!) (−ρ²/2)ⁿ`. -/
theorem cylSpectrum_odd_term (hm : 3 ≤ m) (j n : ℕ) (ρ : ℝ) :
    ((((2 * j + 1).factorial * (m - 2).factorial : ℕ) : ℝ) / ((2 * j + 1 + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m *
      ((-1) ^ (n + j) / ((2 * (n + j) + 1).factorial : ℝ) * ρ ^ (2 * (n + j)) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * (n + j) + (2 * j + 1 + m))) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + j) * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t)) =
      ρ ^ (2 * j) * ((ascPochhammer ℝ n).eval (((m : ℝ) + 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (3 / 2 + (j : ℝ)) * (n.factorial : ℝ)) * (-ρ ^ 2 / 2) ^ n) := by
  have hc := cylSpectrum_odd_coeff hm j n
  have hN : (((2 * (j + n) + (2 * j + 1 + m) : ℕ) : ℝ) + 1) / 2 =
      ((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 := by
    push_cast; ring
  rw [add_comm n j, integral_odd_angular_eq hm, integral_exp_mul_pow, hN, cylSphereArea,
    fourierBesselConst,
    show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  linear_combination (ρ ^ (2 * j) * ρ ^ (2 * n)) * hc

/-- **The odd series in Kummer form**, `k = 2j + 1`, `m ≥ 3`:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = −ρᵏ ₁F₁((k + m)/2; (k + 2)/2; −ρ²/2) P_k(η)`. -/
theorem cylFourier_gaussMonogenic_odd_kummer (hm : 3 ≤ m) {j : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (2 * j + 1)) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(ρ ^ (2 * j + 1) * kummerM (((m : ℝ) + 1) / 2 + j) (3 / 2 + (j : ℝ)) (-ρ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [cylFourier_gaussMonogenic_odd_gegenbauer hm (odd_two_mul_add_one j) hP hη hρ,
    show 2 * j + 1 - 1 = 2 * j by omega]
  congr 1
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t with hC
  have hF : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) volume
      (-1) 1 :=
    (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn
      (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).continuous.continuousOn
  have hS := hasSum_integral_sinc_series hF (2 * j + 1 + m) ρ
  set T : ℕ → ℝ := fun l => (-1) ^ l / ((2 * l + 1).factorial : ℝ) * ρ ^ (2 * l) *
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1 + m))) *
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) with hT
  set K : ℝ := ((((2 * j + 1).factorial * (m - 2).factorial : ℕ) : ℝ) /
    ((2 * j + 1 + m - 2).factorial : ℝ)) * cylSphereArea m * fourierBesselConst m with hK
  have hS2 := hS.mul_left K
  have hS3 := (hasSum_nat_add_iff (f := fun l => K * T l) j).2 (by
    rw [Finset.sum_eq_zero fun l hl => by
      simp only [hT, hC, integral_odd_angular_eq_zero hm (Finset.mem_range.1 hl), mul_zero],
      add_zero]
    exact hS2)
  simp only [hT, hK, hC, cylSpectrum_odd_term hm] at hS3
  have hM' := (hasSum_kummerM (((m : ℝ) + 1) / 2 + j) (by positivity : (0 : ℝ) < 3 / 2 + j)
    (-ρ ^ 2 / 2)).mul_left (ρ ^ (2 * j))
  have hI := hS3.unique hM'
  have hint : (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + 1 + m) *
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t)) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + 1 + m) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t := by
    congr 1; funext r; congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hC]; ring
  have hI' : K * ∑' l, T l = ρ ^ (2 * j) * kummerM (((m : ℝ) + 1) / 2 + j) (3 / 2 + (j : ℝ))
      (-ρ ^ 2 / 2) := by rw [hS.tsum_eq]; exact hI
  rw [← hint, ← hS.tsum_eq, pow_succ, mul_comm (ρ ^ (2 * j)) ρ, mul_assoc ρ, ← hI', hK]
  ring

/-- **[BDeSS10b, p. 10], B) `k` odd**:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`, `m ≥ 2`. -/
theorem cylFourier_gaussMonogenic_odd (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      (-(kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rcases hm.eq_or_lt with rfl | hm3
  · rw [cylFourier_two_gaussMonogenic hP, fourierBesselEigenBase_two_of_odd hk,
      show (1 : ℝ) - ((2 : ℕ) : ℝ) / 2 = 0 by norm_num, kummerM_zero_left, one_mul, neg_smul,
      one_smul, neg_smul]
    rfl
  obtain ⟨j, rfl⟩ := hk
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [cylFourier_gaussMonogenic_odd_kummer hm3 hP hη hρ, cliffordC_realize_smul hPh, smul_smul,
    norm_smul, Real.norm_of_nonneg hρ, hη, mul_one]
  congr 1
  have hb : (0 : ℝ) < (((2 * j + 1 : ℕ) : ℝ) + 2) / 2 := by positivity
  have h := exp_neg_mul_kummerM (1 - (m : ℝ) / 2) hb (ρ ^ 2 / 2)
  rw [show (((2 * j + 1 : ℕ) : ℝ) + 2) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) + 1) / 2 + j by
    push_cast; ring] at h
  rw [show (((2 * j + 1 : ℕ) : ℝ) + 2) / 2 = 3 / 2 + (j : ℝ) by push_cast; ring] at h ⊢
  rw [neg_div, ← h]
  ring

/-- **The `sinc` integral of the even case**, `k = 2j`, `m ≥ 3`: `∫ sinc|x ∧ ρη| e^{−|x|²/2} P(x) dx
= S P(η)` with
`(m − 2)(2π)^{−m/2} S = ρᵏ ∑ₙ (m − 2)/(k + 2n + 1) ((k + m − 1)/2)_n/(((k + 1)/2)_n n!)
(−ρ²/2)ⁿ`. -/
theorem integral_sinc_smul_gaussMonogenic_even (hm : 3 ≤ m) {j : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (2 * j)) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∃ S : ℝ, ∫ x, Real.sinc (wedgeNorm x (ρ • η)) • gaussMonogenic P x =
        S • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) ∧
      HasSum (fun n : ℕ => ρ ^ (2 * j) * (((m : ℝ) - 2) / (2 * ((j + n : ℕ) : ℝ) + 1) *
        ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
          ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n.factorial : ℝ)) * (-ρ ^ 2 / 2) ^ n)))
        (((m : ℝ) - 2) * fourierBesselConst m * S) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hW := continuous_wedgeNorm_left (ρ • η)
  have hpt : ∀ x : E, Real.sinc (wedgeNorm x (ρ • η)) • gaussMonogenic P x =
      (Real.exp (-‖x‖ ^ 2 / 2) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := fun x => by
    rw [gaussMonogenic, wedgeNorm_smul_unit x hη hρ, smul_smul, mul_comm]
  have hint : Integrable fun x : E =>
      (Real.exp (-‖x‖ ^ 2 / 2) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) :=
    (integrable_bdd_smul_gaussian_smul (φ := fun x => Real.sinc (wedgeNorm x (ρ • η)))
      (Real.continuous_sinc.comp hW).aestronglyMeasurable (fun x => Real.abs_sinc_le_one _)
      (hasTemperateGrowth_realizeC P)).congr (Eventually.of_forall fun x => by
        simp only; rw [← hpt, gaussMonogenic])
  have e := integral_gaussian_profile_smul_realize (by omega) hPh hPΔ
    (G := fun r t => Real.sinc (r * ρ * √(1 - t ^ 2))) (by fun_prop) hη hint
  beta_reduce at e
  refine ⟨_, by simp only [hpt]; exact e, ?_⟩
  set κ : ℝ := (((2 * j).factorial * (m - 3).factorial : ℕ) : ℝ) /
    ((2 * j + m - 3).factorial : ℝ) with hκ
  have hS := hasSum_integral_sinc_series
    (intervalIntegrable_weight_mul_eval (m := m) (by omega)
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j))) (2 * j + m - 1) ρ
  have hI : ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + 2 * j) *
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (2 * j)).eval t =
      κ * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + m - 1) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hin : ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (2 * j)).eval t =
        κ * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [legendreSpace_eval hm, hκ]
      ring
    simp only [hin, show m - 1 + 2 * j = 2 * j + m - 1 by omega]
    ring
  rw [hI]
  set Tc : ℕ → ℝ := fun l => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + 2 * j + m - 1)) *
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t with hTc
  set K : ℝ := κ * cylSphereArea m * fourierBesselConst m with hK
  have hrel : ∀ l : ℕ, ((m : ℝ) - 2) * fourierBesselConst m * (cylSphereArea m * κ) *
      ((-1) ^ l / ((2 * l + 1).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + m - 1))) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t)) =
      ((m : ℝ) - 2) / (2 * (l : ℝ) + 1) * (K * Tc l) := fun l => by
    have hG : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith)]
      congr 2
      ring
    rw [hG, show 2 * l + (2 * j + m - 1) = 2 * l + 2 * j + m - 1 by omega, Nat.factorial_succ]
    simp only [hTc, hK]
    push_cast
    field_simp
  have hS2 := hS.mul_left (((m : ℝ) - 2) * fourierBesselConst m * (cylSphereArea m * κ))
  simp only [hrel] at hS2
  have hS3 := (hasSum_nat_add_iff (f := fun l => ((m : ℝ) - 2) / (2 * (l : ℝ) + 1) * (K * Tc l))
    j).2 (by
    rw [Finset.sum_eq_zero fun l hl => by
      simp only [hTc, integral_even_angular_eq_zero hm (Finset.mem_range.1 hl), mul_zero],
      add_zero]
    exact hS2)
  simp only [hTc, hK, hκ, cylSpectrum_even_term hm] at hS3
  rw [show ((m : ℝ) - 2) * fourierBesselConst m * (cylSphereArea m * (κ *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + m - 1) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t))) =
      ((m : ℝ) - 2) * fourierBesselConst m * (cylSphereArea m * κ) *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + m - 1) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t) by ring]
  refine hS3.congr_fun fun n => ?_
  rw [add_comm j n]
  push_cast
  ring

/-! ## The transform of `e^{−|x|²/2} x P(x)` -/

/-- **`e^{−|x|²/2} x P(x) = −∂(e^{−|x|²/2} P(x))` and Proposition 2**:
`𝓕_cyl[e^{−|x|²/2} x P](ξ) = ξ 𝓕_cyl[e^{−|x|²/2} P](−ξ)
  + (m − 2)(2π)^{−m/2} ξ ∫ sinc|x ∧ ξ| e^{−|x|²/2} P(x) dx`. -/
theorem cylFourier_gaussVecMonogenic_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussVecMonogenic P) ξ =
      cliffordMulC (euclideanVec ξ) (cylFourier m (gaussMonogenic P) (-ξ)) +
        (((m : ℝ) - 2) * fourierBesselConst m) •
          cliffordMulC (euclideanVec ξ) (∫ x, Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x) := by
  have hPm := ((mem_homogeneousMonogenicSubmodule P).1 hP).2
  set φ := cliffordHermiteFunction m 0 P with hφdef
  set s : ℂ := ((√2 ^ k : ℝ) : ℂ) with hsdef
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_pos.2 two_pos).ne')
  have hφ : ∀ x, φ x = s • gaussMonogenic P x := cliffordHermiteFunction_zero_eq_gaussMonogenic hP
  have h0 := dirac_add_pos_cliffordHermiteFunction_zero hPm
  rw [LinearMap.add_apply] at h0
  have hd := eq_neg_of_add_eq_zero_left h0
  have hpos : ∀ x, (schwartzDiracWeyl m).pos φ x = cliffordMulC (euclideanVec x) (φ x) :=
      fun x => by
    rw [← toSmoothC_apply, toSmoothC_pos, smoothDiracWeylC_pos_apply_eq]; rfl
  have hvec : gaussVecMonogenic P = fun x => (-s⁻¹) • (schwartzDiracWeyl m).dirac φ x := by
    funext x
    rw [hd, neg_apply, hpos, hφ, ContinuousLinearMap.map_smul, smul_neg, neg_smul,
      neg_neg, smul_smul, inv_mul_cancel₀ hs, one_smul, gaussMonogenic,
      ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC]
    rfl
  have hF : cylFourier m φ (-ξ) = s • cylFourier m (gaussMonogenic P) (-ξ) := by
    rw [← cylFourier_smul_left]; congr 1; funext x; exact hφ x
  have hI : ∫ x, Real.sinc (wedgeNorm x ξ) • φ x =
      s • ∫ x, Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x := by
    rw [← integral_smul]; congr 1; funext x; rw [hφ, smul_comm]
  rw [hvec, cylFourier_smul_left, cylFourier_dirac, hF, hI, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_add,
    smul_neg, smul_smul, smul_smul]
  rw [show -s⁻¹ * s = -1 by rw [neg_mul, inv_mul_cancel₀ hs],
    show -s⁻¹ * (((((2 : ℝ) - m) * fourierBesselConst m : ℝ) : ℂ) * s) =
      ((((m : ℝ) - 2) * fourierBesselConst m : ℝ) : ℂ) by
      field_simp; push_cast; ring, neg_one_smul, neg_neg]

/-- **`∫ sinc|x ∧ ξ| e^{−|x|²/2} P(x) dx = 0`** for `P` homogeneous of odd degree: the integrand is
odd. -/
theorem integral_sinc_smul_gaussMonogenic_odd {k : ℕ} (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (ξ : E) :
    ∫ x, Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x = 0 := by
  have h := integral_neg_eq_self (fun x : E => Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x)
    (volume : Measure E)
  have hodd : ∀ x : E, Real.sinc (wedgeNorm (-x) ξ) • gaussMonogenic P (-x) =
      -(Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x) := fun x => by
    rw [wedgeNorm, wedgeNormSq_neg_left, ← wedgeNorm, gaussMonogenic, gaussMonogenic, norm_neg,
      WithLp.ofLp_neg, ← neg_one_smul ℝ (WithLp.ofLp x),
      cliffordPolynomialRealize_smul_of_mem_homogeneous hP, hk.neg_one_pow, map_smul, neg_one_smul,
      smul_neg, smul_neg]
  simp only [hodd, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x, Real.sinc (wedgeNorm x ξ) • gaussMonogenic P x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **[BDeSS10b, p. 10], A) `k` even**: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= (k + m − 1)/(k + 1) ₁F₁(1 − m/2; (k + 3)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P_k(ξ)`, `m ≥ 2`. -/
theorem cylFourier_gaussVecMonogenic_even (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 3) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hneg : ∀ ζ : E, cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (-ζ))) =
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ζ)) := fun ζ => by
    rw [← neg_one_smul ℝ ζ, cliffordC_realize_smul hPh, hk.neg_one_pow, one_smul]
  rw [cylFourier_gaussVecMonogenic_eq hP, cylFourier_gaussMonogenic_even hm hk hP, norm_neg,
    hneg, ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC]
  rcases hm.eq_or_lt with rfl | hm3
  · rw [show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num, zero_mul, zero_smul, add_zero,
      show (1 : ℝ) - ((2 : ℕ) : ℝ) / 2 = 0 by norm_num, kummerM_zero_left, kummerM_zero_left,
      show ((k : ℝ) + ((2 : ℕ) : ℝ) - 1) / ((k : ℝ) + 1) = 1 by
        rw [div_eq_one_iff_eq (by positivity)]; push_cast; ring]
    simp only [one_mul]
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  obtain ⟨S, hSI, hSsum⟩ := integral_sinc_smul_gaussMonogenic_even hm3 hP hη hρ
  have hvecP : cliffordC m (euclideanVec (ρ • η) *
      cliffordPolynomialRealize m P (WithLp.ofLp (ρ • η))) =
      (ρ * ρ ^ (2 * j)) • cliffordC m (euclideanVec η *
        cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
    rw [WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, euclideanVec_smul,
      smul_mul_smul_comm, map_smul]
  rw [hSI, hvecP, ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC, euclideanVec_smul,
    smul_mul_assoc, map_smul, smul_smul, smul_smul, smul_smul, ← add_smul, norm_smul,
    Real.norm_of_nonneg hρ, hη, mul_one, smul_smul]
  congr 1
  -- the scalar identity
  have hb : (0 : ℝ) < 1 / 2 + (j : ℝ) := by positivity
  have hK1 := (hasSum_kummerM (((m : ℝ) - 1) / 2 + j) hb (-ρ ^ 2 / 2)).mul_left (ρ ^ (2 * j))
  have hK2 := (hasSum_kummerM (((m : ℝ) - 1) / 2 + j + 1) (by positivity : (0 : ℝ) < 1 / 2 + j + 1)
    (-ρ ^ 2 / 2)).mul_left (ρ ^ (2 * j) * ((((m : ℝ) - 1) / 2 + j) / (1 / 2 + (j : ℝ))))
  have hsum := hK1.add hSsum
  have hsum' : HasSum (fun n : ℕ => ρ ^ (2 * j) * ((((m : ℝ) - 1) / 2 + j) / (1 / 2 + (j : ℝ))) *
      ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j + 1) /
        ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ) + 1) * (n.factorial : ℝ)) * (-ρ ^ 2 / 2) ^ n))
      (ρ ^ (2 * j) * kummerM (((m : ℝ) - 1) / 2 + j) (1 / 2 + (j : ℝ)) (-ρ ^ 2 / 2) +
        ((m : ℝ) - 2) * fourierBesselConst m * S) := by
    refine hsum.congr_fun fun n => ?_
    rw [mul_assoc, ← kummer_coeff_add_sinc (by omega : 2 ≤ m) j n (-ρ ^ 2 / 2)]
    ring
  have hU := hsum'.unique hK2
  have hA := exp_neg_mul_kummerM (1 - (m : ℝ) / 2) (b := (((2 * j : ℕ) : ℝ) + 1) / 2)
    (by positivity) (ρ ^ 2 / 2)
  have hB := exp_neg_mul_kummerM (1 - (m : ℝ) / 2) (b := (((2 * j : ℕ) : ℝ) + 3) / 2)
    (by positivity) (ρ ^ 2 / 2)
  rw [show (((2 * j : ℕ) : ℝ) + 1) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) - 1) / 2 + j by
    push_cast; ring, show (((2 * j : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (j : ℝ) by push_cast; ring,
    ← neg_div] at hA
  rw [show (((2 * j : ℕ) : ℝ) + 3) / 2 - (1 - (m : ℝ) / 2) = ((m : ℝ) - 1) / 2 + j + 1 by
    push_cast; ring, show (((2 * j : ℕ) : ℝ) + 3) / 2 = 1 / 2 + (j : ℝ) + 1 by push_cast; ring,
    ← neg_div] at hB
  rw [show (((2 * j : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (j : ℝ) by push_cast; ring,
    show (((2 * j : ℕ) : ℝ) + 3) / 2 = 1 / 2 + (j : ℝ) + 1 by push_cast; ring,
    show (((2 * j : ℕ) : ℝ) + m - 1) / (((2 * j : ℕ) : ℝ) + 1) =
      (((m : ℝ) - 1) / 2 + j) / (1 / 2 + (j : ℝ)) by push_cast; field_simp; ring]
  linear_combination ρ * hU + ρ * ρ ^ (2 * j) * hA -
    ρ * ρ ^ (2 * j) * ((((m : ℝ) - 1) / 2 + j) / (1 / 2 + (j : ℝ))) * hB

/-- **[BDeSS10b, p. 10], B) `k` odd**: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= ₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P_k(ξ)`, `m ≥ 2`. -/
theorem cylFourier_gaussVecMonogenic_odd (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hneg : cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (-ξ))) =
      -cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
    rw [← neg_one_smul ℝ ξ, cliffordC_realize_smul hPh, hk.neg_one_pow, neg_one_smul]
  rw [cylFourier_gaussVecMonogenic_eq hP, integral_sinc_smul_gaussMonogenic_odd hk hPh, map_zero,
    smul_zero, add_zero, cylFourier_gaussMonogenic_odd hm hk hP, norm_neg, hneg, neg_smul_neg,
    ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC]

end CliffordAnalysis
