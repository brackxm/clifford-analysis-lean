/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierSpectrum
public import ClassicalAnalysis.SpecialFunctions.HypergeometricIntegrals
public import CliffordAnalysis.GeneralizedPower.FunkHeckeIntegrable
public import CliffordAnalysis.FunctionTheory.CliffordOrthogonalPolynomials

/-!
# The cylindrical Fourier spectrum of the generalized Clifford–Hermite functions

[BDeSS08].  With `P` a left solid inner spherical monogenic of degree `k`
(`P ∈ homogeneousMonogenicSubmodule m k`) and `q` a real polynomial, `q(|x|²) e^{−|x|²/2} P(x)`
(`gaussRadialMonogenic`) and `q(|x|²) e^{−|x|²/2} x P(x)` (`gaussRadialVecMonogenic`).  The basis
elements are of this form: `φ_{2p,P}(x) = 2^{k/2} H_{2p,k}(√2 x) P(x) e^{−|x|²/2}` with
`H_{2p,k}(√2 x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²)` (`cliffordHermiteFunction_two_mul_eq`), and
`φ_{2p+1,P}(x) = 2^{(k+1)/2} 2ᵖ p! L_p^{m/2+k}(|x|²) x P(x) e^{−|x|²/2}`
(`cliffordHermiteFunction_two_mul_add_one_eq`).

The paper's computation, for every polynomial radial factor:

* the Funk–Hecke step (`cylFourier_gaussRadialMonogenic_even_funkHecke`,
  `cylFourier_gaussRadialMonogenic_odd_funkHecke`, and for `x P` with the kernel decomposed against
  `x P` and `x² P = −|x|² P`, `cylFourier_gaussRadialVecMonogenic_odd_funkHecke`,
  `cylFourier_gaussRadialVecMonogenic_even_funkHecke`);
* the series in `ρ = |ξ|`: the radial integrals `∫ e^{−r²/2} r^{2ℓ+N} q(r²) dr` are those of `q = 1`
  times `∑ᵢ qᵢ 2ⁱ ((2ℓ + N + 1)/2)ᵢ` (`integral_exp_mul_pow_mul_eval_eq`), so the coefficients are
  those of [BDeSS10b] times that factor (`hasSum_cylEvenProfile`, `hasSum_cylOddProfile`);
* for the Laguerre factor `2ᵖ p! L_p^{c−1}` the factor is `2ᵖ (c)_p ₂F₁(−p, n + c; c; 2)`
  ([MOS, p. 245]) and the spectrum is the sum
  `2ᵖ (c)_p ∑ᵤ C(p, u)(−2)ᵘ ₂F₂(c + u, a; c, b; −|ξ|²/2)`,
  the paper's (5) and B) (`cylFourier_gaussRadialMonogenic_hermiteLaguerre_even`,
  `_odd`), with the intermediate displays (`_funkHecke`, `_equation_4`, `_even_series`);
* for the odd-degree basis elements `x P_k` the `cos` piece (`k` odd) is the even profile of
  degree `k + 1`, and the two `sinc` pieces (`k` even) combine through
  `P_{k,m} − t P_{k+1,m} = −(k + m − 1)/(k + 1) (P_{k+2,m} − t P_{k+1,m})`
  (`legendreSpace_sub_mul_succ`) into the odd profile of degree `k + 1`
  (`cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_odd`, `_even`).

Remark 1 of the paper (`k = 0`): [GR, p. 427, formula 4]
(`integral_rpow_mul_one_sub_sq_rpow_mul_cos`, Clifford-free, placed here beside the Beta
integral `integral_rpow_mul_one_sub_sq_rpow` it uses), the transform of
`H_{2p,0}(√2 x) e^{−|x|²/2}` as a `₁F₂` integral (`cylFourier_hermiteLaguerre_zero`) and as the
`₂F₂` sum (`cylFourier_hermiteLaguerre_zero_closed`), and the integral formula the two give
(`integral_generalizedLaguerre_mul_hyp1F2`).  Also the orthonormality of the normalized basis
(1) (`cliffordIntegral_normalized_cliffordHermite`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The functions -/

/-- `x ↦ q(|x|²) e^{−|x|²/2} P(x)`. -/
def gaussRadialMonogenic (q : ℝ[X]) (P : CliffordPolynomial m) (x : E) : CliffordCoordVec m :=
  q.eval (‖x‖ ^ 2) • gaussMonogenic P x

/-- `x ↦ q(|x|²) e^{−|x|²/2} x P(x)`. -/
def gaussRadialVecMonogenic (q : ℝ[X]) (P : CliffordPolynomial m) (x : E) :
    CliffordCoordVec m :=
  q.eval (‖x‖ ^ 2) • gaussVecMonogenic P x

/-- `q = 1` is [BDeSS10b]'s `e^{−|x|²/2} P(x)`. -/
theorem gaussRadialMonogenic_one (P : CliffordPolynomial m) :
    gaussRadialMonogenic 1 P = gaussMonogenic P := by
  funext x; simp [gaussRadialMonogenic]

/-- `q = 1` is [BDeSS10b]'s `e^{−|x|²/2} x P(x)`. -/
theorem gaussRadialVecMonogenic_one (P : CliffordPolynomial m) :
    gaussRadialVecMonogenic 1 P = gaussVecMonogenic P := by
  funext x; simp [gaussRadialVecMonogenic]

/-- `|√2 x|²/2 = |x|²`. -/
theorem euclideanNormSq_sqrt_two_smul_ofLp (x : E) :
    euclideanNormSq (√2 • WithLp.ofLp x) / 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, euclideanNormSq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **[BDeSS08, (1)–(2)]**: `φ_{2p,P}(x) = 2^{k/2} H_{2p,k}(√2 x) P(x) e^{−|x|²/2}` with
`H_{2p,k}(√2 x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²)`. -/
theorem cliffordHermiteFunction_two_mul_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k : ℝ) : ℂ) •
      gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hx : (fun j => √2 * x j) = √2 • WithLp.ofLp x := funext fun j => rfl
  rw [cliffordHermiteFunction_apply, hx, cliffordPolynomialRealize_cliffordHermite_two_mul hP,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, euclideanNormSq_sqrt_two_smul_ofLp,
    smul_smul, map_smul, gaussRadialMonogenic, gaussMonogenic, hermiteLaguerre, eval_mul, eval_C,
    Complex.coe_smul, smul_smul, smul_smul, smul_smul,
    show (k : ℝ) + m / 2 - 1 = (m : ℝ) / 2 + k - 1 by ring]
  congr 1
  ring

/-- **[BDeSS08, (1)–(2)]**: `φ_{2p+1,P}(x) = 2^{(k+1)/2} 2ᵖ p! L_p^{m/2+k}(|x|²) x P(x)
e^{−|x|²/2}`. -/
theorem cliffordHermiteFunction_two_mul_add_one_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hx : (fun j => √2 * x j) = √2 • WithLp.ofLp x := funext fun j => rfl
  rw [cliffordHermiteFunction_apply, hx,
    cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, euclideanNormSq_sqrt_two_smul_ofLp,
    mul_smul_comm, LinearMap.map_smul (CliffordAlgebra.ι _), smul_mul_assoc, smul_smul,
    map_smul, gaussRadialVecMonogenic, gaussVecMonogenic, hermiteLaguerre, eval_mul, eval_C,
    Complex.coe_smul, smul_smul, smul_smul, smul_smul,
    show (k : ℝ) + m / 2 = (m : ℝ) / 2 + k by ring]
  unfold euclideanVec
  rw [map_smul, smul_smul]
  congr 1
  rw [pow_succ]
  ring

/-! ## Temperate growth and integrability -/

/-- `x ↦ q(|x|²)` has temperate growth. -/
theorem hasTemperateGrowth_eval_norm_sq (q : ℝ[X]) :
    (fun x : E => q.eval (‖x‖ ^ 2)).HasTemperateGrowth := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp
  | monomial n a h =>
    have h2 := h.mul (Function.hasTemperateGrowth_norm_sq E)
    convert h2 using 1
    funext x
    simp [pow_succ]
    ring

/-- `x ↦ e^{−|x|²/2} q(|x|²) g(|x|ρ√(1 − (⟨x, η⟩/|x|)²)) Y(x)` is integrable for `g` continuous
with `|g| ≤ 1` and `Y` of temperate growth, `|η| = 1`, `ρ ≥ 0`: `g` of `|x ∧ ρη|`. -/
theorem integrable_exp_eval_mul_wedgeNorm_smul {g : ℝ → ℝ} (hg : Continuous g)
    (hg1 : ∀ s, |g s| ≤ 1) (q : ℝ[X]) {Y : E → CliffordCoordVec m} (hY : Y.HasTemperateGrowth)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
      g (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) • Y x :=
  integrable_exp_radial_mul_wedgeNorm_smul (u := fun r => q.eval (r ^ 2))
    (hasTemperateGrowth_eval_norm_sq q) hg hg1 hY hη hρ

/-! ## The Funk–Hecke step -/

/-- **The Funk–Hecke form of `∫ e^{x ∧ ρη} q(|x|²) e^{−|x|²/2} P(x) dx`**, `P` homogeneous
monogenic of degree `k`, `|η| = 1`, `ρ ≥ 0`, `m ≥ 2`. -/
theorem integral_cylKernelR_gaussRadialMonogenic (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∫ x, cliffordMulC (cylKernelR x (ρ • η)) (gaussRadialMonogenic q P x) =
      (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) -
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) +
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * Real.sinc (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  integral_cylKernelR_radial_smul_gaussMonogenic hm hP (u := fun r => q.eval (r ^ 2))
    (by fun_prop)
    (hasTemperateGrowth_eval_norm_sq q) hη hρ

/-! ## The transform in polar form -/

variable (m) in
/-- **The even profile** `A_{m−1}(2π)^{−m/2} ∫₀^∞ e^{−r²/2} r^{k+m−1} q(r²)
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr`. -/
def cylEvenProfile (k : ℕ) (q : ℝ[X]) (ρ : ℝ) : ℝ :=
  cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
    r ^ (k + m - 1) * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t

variable (m) in
/-- **The odd profile** `ρ A_{m−1}(2π)^{−m/2} ∫₀^∞ e^{−r²/2} r^{k+m} q(r²)
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`. -/
def cylOddProfile (k : ℕ) (q : ℝ[X]) (ρ : ℝ) : ℝ :=
  ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
    r ^ (k + m) * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)

/-- `e^{−r²/2} rᴺ (q(r²) I) = e^{−r²/2} rᴺ q(r²) I` under the radial integral. -/
theorem integral_exp_pow_mul_eval_mul_assoc (N : ℕ) (q : ℝ[X]) (I : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * (q.eval (r ^ 2) * I r) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) * I r := by
  congr 1; funext r; ring

/-- **[BDeSS08, p. 3], A) `k` even**, the Funk–Hecke step for a polynomial radial factor `q`:
`𝓕_cyl[q(|x|²) e^{−|x|²/2} P_k](ρη) = A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m−1} q(r²)
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussRadialMonogenic_even_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialMonogenic q P) (ρ • η) =
      cylEvenProfile m k q ρ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_radial_smul_gaussMonogenic_even_funkHecke hm hk hP (u := fun r => q.eval (r ^ 2))
    (by fun_prop)
    (hasTemperateGrowth_eval_norm_sq q) hη hρ

/-- **The two `sinc` pieces combine**, `m ≥ 2`: `∫₀^∞ e^{−r²/2} rᴺ q(r²) ∫_{−1}^{1}
sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{j',m}(t) − t P_{j,m}(t)) dt dr` is the `sinc` integral
against `P_{j',m}` minus the `t sinc` integral against `P_{j,m}`. -/
theorem integral_exp_pow_eval_mul_sinc_legendre_sub (hm : 2 ≤ m) (j j' N : ℕ) (q : ℝ[X])
    (ρ : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) *
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        ((legendreSpace m j').eval t - t * (legendreSpace m j).eval t) =
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m j').eval t)) -
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1,
        t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m j).eval t) :=
  integral_exp_pow_radial_mul_sinc_legendre_sub hm j j' N
    (fun hv hv1 _ hH => integrableOn_exp_mul_pow_mul_eval_mul_intervalIntegral hv hv1 hH N q) ρ

/-- **[BDeSS08, p. 4], B) `k` odd**, the Funk–Hecke step for a polynomial radial factor `q`:
`𝓕_cyl[q(|x|²) e^{−|x|²/2} P_k](ρη) = ρ A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m} q(r²)
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussRadialMonogenic_odd_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialMonogenic q P) (ρ • η) =
      cylOddProfile m k q ρ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_radial_smul_gaussMonogenic_odd_funkHecke hm hk hP (u := fun r => q.eval (r ^ 2))
    (by fun_prop)
    (hasTemperateGrowth_eval_norm_sq q)
    (fun hv hv1 _ hH => integrableOn_exp_mul_pow_mul_eval_mul_intervalIntegral hv hv1 hH _ q) hη hρ

/-! ## The transform of `q(|x|²) e^{−|x|²/2} x P(x)` -/

/-- **The three pieces of the integrand** `e^{x ∧ ρη} q(|x|²) e^{−|x|²/2} x P(x)`, by
`x (x P) = −|x|² P`: `cos s (x P) − ρ|x| t sinc s (x P) + ρ η (|x|² sinc s P)`. -/
theorem cliffordMulC_cylKernelR_gaussRadialVecMonogenic (q : ℝ[X]) (P : CliffordPolynomial m)
    (x : E) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cliffordMulC (cylKernelR x (ρ • η)) (gaussRadialVecMonogenic q P x) =
      (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
          Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) •
          cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) -
        ρ • ((Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ * (⟪x, η⟫ / ‖x‖) *
          Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
          cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) +
        ρ • cliffordMulC (euclideanVec η)
          ((Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ ^ 2 *
            Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
  have hpos : cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x) =
      euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x) := by
    rw [cliffordPolynomialRealize_polynomialPosition]; rfl
  rw [gaussRadialVecMonogenic, gaussVecMonogenic, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC, cylKernelR_smul_mul x hη hρ,
    hpos, ← mul_assoc (euclideanVec x), euclideanVec_mul_self, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, euclideanVec_smul, mul_smul_comm, smul_mul_assoc]
  simp only [map_sub, map_smul, ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC]
  module

/-- **The Funk–Hecke form of `∫ e^{x ∧ ρη} q(|x|²) e^{−|x|²/2} x P(x) dx`**, `P` homogeneous
monogenic of degree `k`, `|η| = 1`, `ρ ≥ 0`, `m ≥ 2`: the `cos` and `t sinc` pieces against
`P_{k+1,m}` (from `x P`, harmonic of degree `k + 1`), the `r² sinc` piece against `P_{k,m}`. -/
theorem integral_cylKernelR_gaussRadialVecMonogenic (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x, cliffordMulC (cylKernelR x (ρ • η)) (gaussRadialVecMonogenic q P x) =
      (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t) •
          cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) -
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
          r ^ (m - 1 + (k + 1)) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t)) •
          cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) +
        (ρ * (cylSphereArea m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
          ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r ^ 2 * Real.sinc (r * ρ * √(1 - t ^ 2))) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t)) •
          cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hQΔ := polynomialHarmonic_polynomialPosition hP
  have h1 := integrable_exp_eval_mul_wedgeNorm_smul Real.continuous_cos Real.abs_cos_le_one q
    (hasTemperateGrowth_realizeC (polynomialPosition P)) hη hρ
  have h2 : Integrable fun x : E => (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
      (‖x‖ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) := by
    refine (integrable_exp_eval_mul_wedgeNorm_smul Real.continuous_sinc Real.abs_sinc_le_one q
      ((Function.hasTemperateGrowth_inner_left η).smul
        (hasTemperateGrowth_realizeC (polynomialPosition P))) hη hρ).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply']
    rw [smul_smul, norm_mul_inner_div_norm]
    congr 1
    ring
  have h3 : Integrable fun x : E =>
      (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ ^ 2 *
        Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
    refine (integrable_exp_eval_mul_wedgeNorm_smul Real.continuous_sinc Real.abs_sinc_le_one q
      ((Function.hasTemperateGrowth_norm_sq E).smul (hasTemperateGrowth_realizeC P)) hη
      hρ).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply']
    rw [smul_smul]
    congr 1
    ring
  have e1 := integral_gaussian_profile_smul_realize hm hQh hQΔ
    (G := fun r t => q.eval (r ^ 2) * Real.cos (r * ρ * √(1 - t ^ 2))) (by fun_prop) hη h1
  have e2 := integral_gaussian_profile_smul_realize hm hQh hQΔ
    (G := fun r t => q.eval (r ^ 2) * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))))
    (by fun_prop) hη h2
  have e3 := integral_gaussian_profile_smul_realize hm hPh hPΔ
    (G := fun r t => q.eval (r ^ 2) * (r ^ 2 * Real.sinc (r * ρ * √(1 - t ^ 2)))) (by fun_prop)
    hη h3
  beta_reduce at e1 e2 e3
  simp only [cliffordMulC_cylKernelR_gaussRadialVecMonogenic q P _ hη hρ]
  set f1 : E → CliffordCoordVec m := fun x =>
    (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)))) •
      cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) with hf1
  set f2 : E → CliffordCoordVec m := fun x => (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) *
      (‖x‖ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) with hf2
  set f3 : E → CliffordCoordVec m := fun x =>
    (Real.exp (-‖x‖ ^ 2 / 2) * (q.eval (‖x‖ ^ 2) * (‖x‖ ^ 2 *
      Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))))) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) with hf3
  change ∫ x, f1 x - ρ • f2 x + ρ • cliffordMulC (euclideanVec η) (f3 x) = _
  have h12 : Integrable fun x => f1 x - ρ • f2 x := h1.sub (h2.smul ρ)
  have h3' : Integrable fun x => ρ • cliffordMulC (euclideanVec η) (f3 x) :=
    ((cliffordMulC _).integrable_comp h3).smul ρ
  have h2' : Integrable fun x => ρ • f2 x := h2.smul ρ
  rw [integral_add h12 h3', integral_sub h1 h2', integral_smul, integral_smul,
    (cliffordMulC _).integral_comp_comm h3, e1, e2, e3,
    cliffordPolynomialRealize_polynomialPosition, ContinuousLinearMap.map_smul_of_tower,
    cliffordMulC_cliffordC]
  change _ • cliffordC m (euclideanVec η * _) - _ • _ • cliffordC m (euclideanVec η * _) + _ = _
  simp only [smul_smul]

/-- **The Funk–Hecke step for `q(|x|²) e^{−|x|²/2} x P_k`, `k` odd**: only the `cos` piece
remains, `𝓕_cyl[q(|x|²) e^{−|x|²/2} x P_k](ρη) = (even profile of degree k + 1) η P_k(η)`,
`m ≥ 2`. -/
theorem cylFourier_gaussRadialVecMonogenic_odd_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialVecMonogenic q P) (ρ • η) =
      cylEvenProfile m (k + 1) q ρ •
        cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have z2 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) *
      (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, (hk.add_one).neg_one_pow, neg_sq]; ring
  have z3 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) *
      (r ^ 2 * Real.sinc (r * ρ * √(1 - t ^ 2))) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, hk.neg_one_pow, neg_sq]; ring
  rw [cylFourier_eq, integral_cylKernelR_gaussRadialVecMonogenic hm hP q hη hρ]
  simp only [z2, z3, mul_zero, integral_zero, zero_smul, sub_zero, add_zero, smul_smul,
    intervalIntegral_const_mul_mul_mul]
  rw [integral_exp_pow_mul_eval_mul_assoc, cylEvenProfile,
    show m - 1 + (k + 1) = k + 1 + m - 1 by omega]
  congr 1
  ring

/-- **The Funk–Hecke step for `q(|x|²) e^{−|x|²/2} x P_k`, `k` even**: the two `sinc` pieces
combine, `𝓕_cyl[q(|x|²) e^{−|x|²/2} x P_k](ρη) = ρ A_{m−1}/(2π)^{m/2} η P_k(η)
∫₀^∞ e^{−r²/2} r^{k+m+1} q(r²) ∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2}
(P_{k,m}(t) − t P_{k+1,m}(t)) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussRadialVecMonogenic_even_funkHecke (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialVecMonogenic q P) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + 1 + m) * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            ((legendreSpace m k).eval t - t * (legendreSpace m (k + 1)).eval t)) •
        cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have z1 : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * Real.cos (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t = 0 := fun r =>
    intervalIntegral_eq_zero_of_odd fun t => by
      rw [legendreSpace_eval_neg, (hk.add_one).neg_one_pow, neg_sq]; ring
  have e2 : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + (k + 1)) *
      ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t =
      Real.exp (-r ^ 2 / 2) * r ^ (k + 1 + m) * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1,
        t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t) := fun r => by
    have h := intervalIntegral.integral_const_mul (μ := volume) (a := -1) (b := 1)
      (q.eval (r ^ 2) * r) (fun t => t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t))
    simp only [← mul_assoc] at h
    rw [show (fun t => q.eval (r ^ 2) * (r * t * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t) =
      fun t => q.eval (r ^ 2) * r * t * Real.sinc (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m (k + 1)).eval t from
      funext fun t => by ring, h, show k + 1 + m = m - 1 + (k + 1) + 1 by omega, pow_succ]
    ring_nf
  have e3 : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (m - 1 + k) *
      ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r ^ 2 * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t =
      Real.exp (-r ^ 2 / 2) * r ^ (k + 1 + m) * q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) := fun r => by
    have h : ∫ t in (-1 : ℝ)..1, q.eval (r ^ 2) * (r ^ 2 * Real.sinc (r * ρ * √(1 - t ^ 2))) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t =
        q.eval (r ^ 2) * r ^ 2 * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [h, show k + 1 + m = m - 1 + k + 2 by omega, pow_add]
    ring
  rw [cylFourier_eq, integral_cylKernelR_gaussRadialVecMonogenic hm hP q hη hρ]
  simp only [z1, mul_zero, integral_zero, zero_smul, zero_sub, e2, e3]
  rw [integral_exp_pow_eval_mul_sinc_legendre_sub hm (k + 1) k (k + 1 + m) q ρ]
  simp only [smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

/-! ## The Legendre polynomials of `ℝᵐ` and the vector case -/

/-- **`P_{k,m} − t P_{k+1,m} = −(k + m − 1)/(k + 1) (P_{k+2,m} − t P_{k+1,m})`**, `m ≥ 3`, from the
three-term recurrence of the Gegenbauer polynomials. -/
theorem legendreSpace_sub_mul_succ (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t - t * (legendreSpace m (k + 1)).eval t =
      -(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        ((legendreSpace m (k + 2)).eval t - t * (legendreSpace m (k + 1)).eval t) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  have hlam : (((m' + 3 : ℕ) : ℝ) - 2) / 2 = ((m' : ℝ) + 1) / 2 := by push_cast; ring
  have hr := congrArg (Polynomial.eval t) (gegenbauerPolynomial_recurrence (((m' : ℝ) + 1) / 2) k)
  simp only [eval_mul, eval_C, eval_X, eval_sub] at hr
  set C0 := (gegenbauerPolynomial (((m' : ℝ) + 1) / 2) k).eval t
  set C1 := (gegenbauerPolynomial (((m' : ℝ) + 1) / 2) (k + 1)).eval t
  set C2 := (gegenbauerPolynomial (((m' : ℝ) + 1) / 2) (k + 2)).eval t
  set A : ℝ := (k.factorial : ℝ) * (m'.factorial : ℝ) / ((k + m').factorial : ℝ)
  set u : ℝ := ((k : ℝ) + m' + 1)⁻¹
  set v : ℝ := ((k : ℝ) + m' + 2)⁻¹
  have hu : ((k : ℝ) + m' + 1) * u = 1 := mul_inv_cancel₀ (by positivity)
  have hv : ((k : ℝ) + m' + 2) * v = 1 := mul_inv_cancel₀ (by positivity)
  have e0 : (legendreSpace (m' + 3) k).eval t = A * C0 := by
    rw [legendreSpace_eval hm, hlam, show k + (m' + 3) - 3 = k + m' by omega,
      show m' + 3 - 3 = m' by omega, Nat.cast_mul]
  have e1 : (legendreSpace (m' + 3) (k + 1)).eval t = A * ((k : ℝ) + 1) * u * C1 := by
    rw [legendreSpace_eval hm, hlam, show k + 1 + (m' + 3) - 3 = k + m' + 1 by omega,
      show m' + 3 - 3 = m' by omega, Nat.factorial_succ k, Nat.factorial_succ (k + m')]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, A, u]
    field_simp
    rfl
  have e2 : (legendreSpace (m' + 3) (k + 2)).eval t =
      A * ((k : ℝ) + 1) * ((k : ℝ) + 2) * u * v * C2 := by
    rw [legendreSpace_eval hm, hlam, show k + 2 + (m' + 3) - 3 = k + m' + 2 by omega,
      show m' + 3 - 3 = m' by omega, Nat.factorial_succ (k + 1), Nat.factorial_succ k,
      Nat.factorial_succ (k + m' + 1), Nat.factorial_succ (k + m')]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, A, u, v]
    field_simp
    ring
  have key : ((k : ℝ) + 1) * (A * C0 - t * (A * ((k : ℝ) + 1) * u * C1)) +
      ((k : ℝ) + m' + 2) * (A * ((k : ℝ) + 1) * ((k : ℝ) + 2) * u * v * C2 -
        t * (A * ((k : ℝ) + 1) * u * C1)) = 0 := by
    linear_combination (A * ((k : ℝ) + 1) * u) * hr - (A * ((k : ℝ) + 1) * C0) * hu +
      (A * ((k : ℝ) + 1) * ((k : ℝ) + 2) * u * C2) * hv
  rw [e0, e1, e2, show (k : ℝ) + ((m' + 3 : ℕ) : ℝ) - 1 = (k : ℝ) + m' + 2 by push_cast; ring]
  generalize A * C0 - t * (A * ((k : ℝ) + 1) * u * C1) = X at key ⊢
  generalize A * ((k : ℝ) + 1) * ((k : ℝ) + 2) * u * v * C2 - t * (A * ((k : ℝ) + 1) * u * C1) =
    Y at key ⊢
  have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination key

/-- **The vector case, `k` even, in the odd profile of degree `k + 1`**, `m ≥ 3`:
`𝓕_cyl[q(|x|²) e^{−|x|²/2} x P_k](ρη) = −(k + m − 1)/(k + 1) (odd profile of degree k + 1)
η P_k(η)`. -/
theorem cylFourier_gaussRadialVecMonogenic_even_oddProfile (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (q : ℝ[X]) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialVecMonogenic q P) (ρ • η) =
      (-(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * cylOddProfile m (k + 1) q ρ) •
        cliffordC m (euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [cylFourier_gaussRadialVecMonogenic_even_funkHecke (by omega) hk hP q hη hρ, cylOddProfile]
  congr 1
  simp only [legendreSpace_sub_mul_succ hm k, show k + 1 + 1 = k + 2 by omega]
  have hin : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (-(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        ((legendreSpace m (k + 2)).eval t - t * (legendreSpace m (k + 1)).eval t)) =
      -(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 2)).eval t - t * (legendreSpace m (k + 1)).eval t) := fun r => by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  simp only [hin]
  have hc : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (k + 1 + m) * q.eval (r ^ 2) *
      (-(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 2)).eval t - t * (legendreSpace m (k + 1)).eval t)) =
      -(((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * (Real.exp (-r ^ 2 / 2) * r ^ (k + 1 + m) *
        q.eval (r ^ 2) * ∫ t in (-1 : ℝ)..1,
        Real.sinc (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 2)).eval t - t * (legendreSpace m (k + 1)).eval t)) :=
    fun r => by ring
  simp only [hc, integral_const_mul]
  ring

/-! ## The radial integrals -/

/-- `∫₀^∞ e^{−r²/2} r^{N+2i} dr = 2ⁱ ((N + 1)/2)ᵢ ∫₀^∞ e^{−r²/2} rᴺ dr`. -/
theorem integral_exp_mul_pow_add_two_mul (N i : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) =
      2 ^ i * (ascPochhammer ℝ i).eval (((N : ℝ) + 1) / 2) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N := by
  have hx : (0 : ℝ) < ((N : ℝ) + 1) / 2 := by positivity
  have hG := Gamma_add_nat_eq_ascPochhammer_mul hx i
  rw [integral_exp_mul_pow, integral_exp_mul_pow,
    show (((N + 2 * i : ℕ) : ℝ) + 1) / 2 = ((N : ℝ) + 1) / 2 + i by push_cast; ring, hG,
    show ((N : ℝ) + 1) / 2 + i - 1 = (((N : ℝ) + 1) / 2 - 1) + i by ring,
    Real.rpow_add two_pos, Real.rpow_natCast]
  ring

/-- **The radial integral against `q(r²)`**: `∫₀^∞ e^{−r²/2} rᴺ q(r²) dr
= [∑ᵢ qᵢ 2ⁱ ((N + 1)/2)ᵢ] ∫₀^∞ e^{−r²/2} rᴺ dr`. -/
theorem integral_exp_mul_pow_mul_eval_eq (N : ℕ) (q : ℝ[X]) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) =
      radialFactor q (((N : ℝ) + 1) / 2) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N := by
  rw [integral_exp_mul_pow_mul_eval, radialFactor, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_exp_mul_pow_add_two_mul]
  ring

/-! ## The series -/

/-- **The even profile as a series**, `k = 2j`, `m ≥ 3`: with `c = k + m/2`,
`(even profile)(ρ) = ρᵏ ∑ₙ [∑ᵢ qᵢ 2ⁱ (n + c)ᵢ] ((k + m − 1)/2)ₙ/(((k + 1)/2)ₙ n!) (−ρ²/2)ⁿ`. -/
theorem hasSum_cylEvenProfile (hm : 3 ≤ m) (j : ℕ) (q : ℝ[X]) (ρ : ℝ) :
    HasSum (fun n : ℕ => ρ ^ (2 * j) * (radialFactor q ((n : ℝ) + (2 * j + (m : ℝ) / 2)) *
        ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
          ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-ρ ^ 2 / 2) ^ n)))
      (cylEvenProfile m (2 * j) q ρ) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t with hC
  set κ : ℝ := (((2 * j).factorial * (m - 3).factorial : ℕ) : ℝ) /
    ((2 * j + m - 3).factorial : ℝ) with hκ
  have hS := hasSum_integral_Ioi_profile_series_eval
    (c := fun l => (-1) ^ l / ((2 * l)! : ℝ))
    (fun l => by rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast])
    Real.continuous_cos Real.abs_cos_le_one
    (fun s => (Real.hasSum_cos s).congr_fun fun l => by ring)
    (F := fun t => (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t)
    (intervalIntegrable_weight_mul_eval (m := m) (by omega)
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j))) (2 * j + m - 1) q ρ
  -- the profile in Gegenbauer form
  have hP : cylEvenProfile m (2 * j) q ρ = κ * cylSphereArea m * fourierBesselConst m *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + m - 1) * q.eval (r ^ 2) *
        ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t) := by
    rw [cylEvenProfile, integral_mul_weight_legendreSpace hm]
    ring
  set T : ℕ → ℝ := fun l => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + 2 * j + m - 1)) *
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t with hT
  set K : ℝ := κ * cylSphereArea m * fourierBesselConst m with hK
  have hterm : ∀ l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + m - 1)) *
        q.eval (r ^ 2)) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t) =
      radialFactor q ((l : ℝ) + j + (m : ℝ) / 2) * T l := fun l => by
    rw [integral_exp_mul_pow_mul_eval_eq,
      show (((2 * l + (2 * j + m - 1) : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + j + (m : ℝ) / 2 by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring,
      show 2 * l + (2 * j + m - 1) = 2 * l + 2 * j + m - 1 by omega]
    have hw : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) * C t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith)]
      congr 2
      ring
    rw [hw, hT]
    ring
  have hS' := hS.mul_left K
  simp only [hterm] at hS'
  have hzero : ∀ l < j, K * (radialFactor q ((l : ℝ) + j + (m : ℝ) / 2) * T l) = 0 :=
    fun l hl => by simp only [hT, integral_even_angular_eq_zero hm hl, mul_zero]
  have hS3 := (hasSum_nat_add_iff (f := fun l => K * (radialFactor q ((l : ℝ) + j +
    (m : ℝ) / 2) * T l)) j).2 (by
      rw [Finset.sum_eq_zero fun l hl => hzero l (Finset.mem_range.1 hl), add_zero]
      exact hS')
  rw [hP]
  refine hS3.congr_fun fun n => ?_
  have h := cylSpectrum_even_term hm j n ρ
  simp only [hK, hT] at h ⊢
  rw [show ((n + j : ℕ) : ℝ) + j + (m : ℝ) / 2 = (n : ℝ) + (2 * j + (m : ℝ) / 2) by
    push_cast; ring]
  linear_combination (-radialFactor q ((n : ℝ) + (2 * j + (m : ℝ) / 2))) * h

/-- **The odd profile as a series**, `k = 2j + 1`, `m ≥ 3`: with `c = k + m/2`,
`(odd profile)(ρ) = −ρᵏ ∑ₙ [∑ᵢ qᵢ 2ⁱ (n + c)ᵢ] ((k + m)/2)ₙ/(((k + 2)/2)ₙ n!) (−ρ²/2)ⁿ`. -/
theorem hasSum_cylOddProfile (hm : 3 ≤ m) (j : ℕ) (q : ℝ[X]) (ρ : ℝ) :
    HasSum (fun n : ℕ => -(ρ ^ (2 * j + 1) *
        (radialFactor q ((n : ℝ) + (2 * j + 1 + (m : ℝ) / 2)) *
        ((ascPochhammer ℝ n).eval (((m : ℝ) + 1) / 2 + j) /
          ((ascPochhammer ℝ n).eval (3 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-ρ ^ 2 / 2) ^ n))))
      (cylOddProfile m (2 * j + 1) q ρ) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t with hC
  set κ : ℝ := (((2 * j + 1).factorial * (m - 2).factorial : ℕ) : ℝ) /
    ((2 * j + 1 + m - 2).factorial : ℝ) with hκ
  have hF : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) volume
      (-1) 1 :=
    (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn
      (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).continuous.continuousOn
  have hS := hasSum_integral_Ioi_profile_series_eval
    (c := fun l => (-1) ^ l / ((2 * l + 1)! : ℝ))
    (fun l => by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ _)))
    Real.continuous_sinc Real.abs_sinc_le_one
    (fun s => (hasSum_sinc s).congr_fun fun l => by ring) hF (2 * j + 1 + m) q ρ
  -- the profile in Gegenbauer form
  have hP : cylOddProfile m (2 * j + 1) q ρ = -(ρ * (κ * cylSphereArea m * fourierBesselConst m *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + 1 + m) * q.eval (r ^ 2) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t))) := by
    rw [cylOddProfile, integral_mul_weight_legendreSpace_succ_sub hm (by omega),
      show 2 * j + 1 - 1 = 2 * j by omega]
    ring
  set T : ℕ → ℝ := fun l => (-1) ^ l / ((2 * l + 1).factorial : ℝ) * ρ ^ (2 * l) *
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1 + m))) *
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) with hT
  set K : ℝ := κ * cylSphereArea m * fourierBesselConst m with hK
  have hterm : ∀ l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1 + m)) *
        q.eval (r ^ 2)) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l *
          ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) =
      radialFactor q ((l : ℝ) + j + 1 + (m : ℝ) / 2) * T l := fun l => by
    rw [integral_exp_mul_pow_mul_eval_eq,
      show (((2 * l + (2 * j + 1 + m) : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + j + 1 + (m : ℝ) / 2 by
        push_cast; ring, hT]
    ring
  have hS' := hS.mul_left K
  simp only [hterm] at hS'
  have hzero : ∀ l < j, K * (radialFactor q ((l : ℝ) + j + 1 + (m : ℝ) / 2) * T l) = 0 :=
      fun l hl => by simp only [hT, hC, integral_odd_angular_eq_zero hm hl, mul_zero]
  have hS3 := (hasSum_nat_add_iff (f := fun l => K * (radialFactor q ((l : ℝ) + j + 1 +
    (m : ℝ) / 2) * T l)) j).2 (by
      rw [Finset.sum_eq_zero fun l hl => hzero l (Finset.mem_range.1 hl), add_zero]
      exact hS')
  rw [hP]
  refine (hS3.mul_left ρ).neg.congr_fun fun n => ?_
  rw [show ((n + j : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 = (n : ℝ) + (2 * j + 1 + (m : ℝ) / 2) by
    push_cast; ring, mul_left_comm K,
    show K * T (n + j) = _ from cylSpectrum_odd_term hm j n ρ, pow_succ]
  ring

/-! ## The spectrum of the basis -/

/-- `(c)_p ∑ᵤ C(p, u)(−2)ᵘ ₂F₂(c + u, a; c, b; z)` against the series of the profiles: the
uniqueness step shared by the four closed forms. -/
theorem profile_eq_of_hasSum_laguerre {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (p : ℕ) (a z s V : ℝ)
    (hV : HasSum (fun n : ℕ => s * (radialFactor (hermiteLaguerre (c - 1) p) ((n : ℝ) + c) *
      ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n))) V) :
    V = s * (2 ^ p * (ascPochhammer ℝ p).eval c * ∑ u ∈ range (p + 1),
      (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (c + u) a c b z) :=
  hV.unique ((hasSum_radialFactor_hermiteLaguerre_mul hc hb p a z).mul_left s)

/-- **[BDeSS08, (5)], p. 4**, `k` even, `m ≥ 3`: with `c = (2k + m)/2`,
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2ᵖ (c)_p P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (m − 1 + k)/2; c, (k + 1)/2; −|ξ|²/2)`. -/
theorem cylFourier_gaussRadialMonogenic_hermiteLaguerre_even (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((m : ℝ) - 1 + k) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 1) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * j + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ) - 1 = 2 * j + (m : ℝ) / 2 - 1 := by push_cast; ring
  rw [e1, cylFourier_gaussRadialMonogenic_even_funkHecke (by omega) (even_two_mul j) hP _ hη hρ,
    cliffordC_realize_smul hPh, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    profile_eq_of_hasSum_laguerre hc (by positivity : (0 : ℝ) < 1 / 2 + j) p _ _ _ _
      (hasSum_cylEvenProfile hm j _ ρ)]
  have e2 : (2 * ((2 * j : ℕ) : ℝ) + m) / 2 = 2 * j + (m : ℝ) / 2 := by push_cast; ring
  have e2' : ((m : ℝ) + 2 * ((2 * j : ℕ) : ℝ)) / 2 = 2 * j + (m : ℝ) / 2 := by push_cast; ring
  have e3 : (((m : ℝ) - 1 + ((2 * j : ℕ) : ℝ)) / 2) = ((m : ℝ) - 1) / 2 + j := by push_cast; ring
  have e4 : ((((2 * j : ℕ) : ℝ) + 1) / 2) = 1 / 2 + (j : ℝ) := by push_cast; ring
  simp only [e2, e2', e3, e4, show ∀ u : ℕ, (2 * ((2 * j : ℕ) : ℝ) + m + 2 * u) / 2 =
    2 * j + (m : ℝ) / 2 + u from fun u => by push_cast; ring]
  ring_nf

/-- **[BDeSS08, B)], p. 4**, `k` odd, `m ≥ 3`: with `c = (2k + m)/2`,
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = −2ᵖ (c)_p P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (k + m)/2; c, (k + 2)/2; −|ξ|²/2)`. -/
theorem cylFourier_gaussRadialMonogenic_hermiteLaguerre_odd (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (-(2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((k : ℝ) + m) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ := hk
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * j + 1 + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) - 1 = 2 * j + 1 + (m : ℝ) / 2 - 1 := by
    push_cast; ring
  have hS := (hasSum_cylOddProfile hm j
    (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ).neg
  simp only [neg_neg] at hS
  have hV := profile_eq_of_hasSum_laguerre hc (by positivity : (0 : ℝ) < 3 / 2 + j) p _ _ _ _ hS
  rw [e1, cylFourier_gaussRadialMonogenic_odd_funkHecke (by omega) (odd_two_mul_add_one j) hP _
    hη hρ, cliffordC_realize_smul hPh, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    show cylOddProfile m (2 * j + 1) (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ =
      -(-cylOddProfile m (2 * j + 1) (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ) by
      ring, hV]
  have e2 : (2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2 = 2 * j + 1 + (m : ℝ) / 2 := by push_cast; ring
  have e2' : ((m : ℝ) + 2 * ((2 * j + 1 : ℕ) : ℝ)) / 2 = 2 * j + 1 + (m : ℝ) / 2 := by
    push_cast; ring
  have e3 : ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) = ((m : ℝ) + 1) / 2 + j := by push_cast; ring
  have e4 : ((((2 * j + 1 : ℕ) : ℝ) + 2) / 2) = 3 / 2 + (j : ℝ) := by push_cast; ring
  simp only [e2, e2', e3, e4, show ∀ u : ℕ, (2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 * u) / 2 =
    2 * j + 1 + (m : ℝ) / 2 + u from fun u => by push_cast; ring]
  ring_nf

/-- **The odd-degree basis elements, `k` odd** ([BDeSS08, p. 3]: "the calculation runs along
similar lines"), `m ≥ 3`: with `c = (2k + m + 2)/2`,
`𝓕_cyl[2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}](ξ) = 2ᵖ (c)_p ξ P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (k + m)/2; c, (k + 2)/2; −|ξ|²/2)`. -/
theorem cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_odd (hm : 3 ≤ m) {k : ℕ}
    (hk : Odd k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : E) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      (2 ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
          (((k : ℝ) + m) / 2) ((2 * (k : ℝ) + m + 2) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ := hk
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) + (m : ℝ) / 2 - 1 := by
    push_cast; ring
  have hvecP : cliffordC m (euclideanVec (ρ • η) *
      cliffordPolynomialRealize m P (WithLp.ofLp (ρ • η))) =
      ρ ^ (2 * (j + 1)) • cliffordC m (euclideanVec η *
        cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
    rw [WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, euclideanVec_smul,
      smul_mul_smul_comm, map_smul, ← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
  rw [e1, cylFourier_gaussRadialVecMonogenic_odd_funkHecke (by omega) (odd_two_mul_add_one j) hP
    _ hη hρ, hvecP, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
    profile_eq_of_hasSum_laguerre hc (by positivity : (0 : ℝ) < 1 / 2 + ((j + 1 : ℕ) : ℝ)) p _ _
      _ _ (hasSum_cylEvenProfile hm (j + 1) _ ρ)]
  have e2 : (2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2) / 2 = 2 * ((j + 1 : ℕ) : ℝ) + (m : ℝ) / 2 := by
    push_cast; ring
  have e3 : ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) = ((m : ℝ) - 1) / 2 + ((j + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have e4 : ((((2 * j + 1 : ℕ) : ℝ) + 2) / 2) = 1 / 2 + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [e2, e3, e4, show ∀ u : ℕ, (2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 + 2 * u) / 2 =
    2 * ((j + 1 : ℕ) : ℝ) + (m : ℝ) / 2 + u from fun u => by push_cast; ring]
  ring_nf

/-- **The odd-degree basis elements, `k` even** ([BDeSS08, p. 3]: "the calculation runs along
similar lines"), `m ≥ 3`: with `c = (2k + m + 2)/2`,
`𝓕_cyl[2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}](ξ) = (k + m − 1)/(k + 1) 2ᵖ (c)_p ξ P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (k + m + 1)/2; c, (k + 3)/2; −|ξ|²/2)`. -/
theorem cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        (2 ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) * ∑ u ∈ range (p + 1),
          (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
            (((k : ℝ) + m + 1) / 2) ((2 * (k : ℝ) + m + 2) / 2) (((k : ℝ) + 3) / 2)
            (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * j + 1 + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ) = 2 * j + 1 + (m : ℝ) / 2 - 1 := by push_cast; ring
  have hS := (hasSum_cylOddProfile hm j (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ).neg
  simp only [neg_neg] at hS
  have hV := profile_eq_of_hasSum_laguerre hc (by positivity : (0 : ℝ) < 3 / 2 + j) p _ _ _ _ hS
  have hvecP : cliffordC m (euclideanVec (ρ • η) *
      cliffordPolynomialRealize m P (WithLp.ofLp (ρ • η))) =
      ρ ^ (2 * j + 1) • cliffordC m (euclideanVec η *
        cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
    rw [WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, euclideanVec_smul,
      smul_mul_smul_comm, map_smul, ← pow_succ']
  rw [e1, cylFourier_gaussRadialVecMonogenic_even_oddProfile hm (even_two_mul j) hP _ hη hρ,
    hvecP, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    show cylOddProfile m (2 * j + 1) (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ =
      -(-cylOddProfile m (2 * j + 1) (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ) by
      ring, hV]
  have e2 : (2 * ((2 * j : ℕ) : ℝ) + m + 2) / 2 = 2 * j + 1 + (m : ℝ) / 2 := by push_cast; ring
  have e3 : ((((2 * j : ℕ) : ℝ) + m + 1) / 2) = ((m : ℝ) + 1) / 2 + j := by push_cast; ring
  have e4 : ((((2 * j : ℕ) : ℝ) + 3) / 2) = 3 / 2 + (j : ℝ) := by push_cast; ring
  simp only [e2, e3, e4, show ∀ u : ℕ, (2 * ((2 * j : ℕ) : ℝ) + m + 2 + 2 * u) / 2 =
    2 * j + 1 + (m : ℝ) / 2 + u from fun u => by push_cast; ring]
  ring_nf

/-! ## The intermediate displays for `H_{2p,k}` -/

/-- **[BDeSS08, p. 3], A) `k` even**, the first display: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x)
e^{−|x|²/2}](ρη) = 2ᵖ p! A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ L_p^{m/2+k−1}(r²) e^{−r²/2} r^{k+m−1}
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr`, `m ≥ 2`. -/
theorem cylFourier_gaussRadialMonogenic_hermiteLaguerre_funkHecke (hm : 2 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) *
          ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [cylFourier_gaussRadialMonogenic_even_funkHecke hm hk hP _ hη hρ, cylEvenProfile]
  congr 1
  simp only [hermiteLaguerre, eval_mul, eval_C]
  have h : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) *
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2)) *
      (∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) =
      2 ^ p * (p ! : ℝ) * ((generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) *
        ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) := fun r => by ring
  simp only [h, integral_const_mul]
  ring

/-- **[BDeSS08, (4)], p. 3**, `k` even, `m ≥ 3`: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ρη)
= 2ᵖ p! A_{m−1}/(2π)^{m/2} k!(m − 3)!/(k + m − 3)! P_k(η) ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ}
(∫₀^∞ L_p^{m/2+k−1}(r²) e^{−r²/2} r^{2ℓ+k+m−1} dr) (∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2}
C_k^{(m−2)/2}(t) dt)`, the series converging. -/
theorem cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_gegenbauer (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t)
      (∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) ∧
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ((k ! * (m - 3)! : ℕ) / ((k + m - 3)! : ℝ)) * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
          ρ ^ (2 * l) *
          (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
            Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set L := generalizedLaguerre ((m : ℝ) / 2 + k - 1) p with hL
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t with hC
  set κ : ℝ := ((k ! * (m - 3)! : ℕ) : ℝ) / ((k + m - 3)! : ℝ) with hκ
  have hS := hasSum_integral_Ioi_profile_series_eval
    (c := fun l => (-1) ^ l / ((2 * l)! : ℝ))
    (fun l => by rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast])
    Real.continuous_cos Real.abs_cos_le_one
    (fun s => (Real.hasSum_cos s).congr_fun fun l => by ring)
    (F := fun t => (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t)
    (intervalIntegrable_weight_mul_eval (m := m) (by omega)
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k)) (k + m - 1) L ρ
  have hS' : HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), L.eval (r ^ 2) * Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) * C t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) * L.eval (r ^ 2) *
        ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t)) := by
    refine hS.congr_fun fun l => ?_
    have hr : ∫ r in Ioi (0 : ℝ), L.eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
        r ^ (2 * l + k + m - 1) = ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
          r ^ (2 * l + (k + m - 1)) * L.eval (r ^ 2) := by
      rw [show 2 * l + k + m - 1 = 2 * l + (k + m - 1) by omega]
      congr 1; funext r; ring
    have hw : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) * C t =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * C t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith)]
      congr 2
      ring
    rw [hr, hw]
  refine ⟨hS'.summable.hasSum, ?_⟩
  rw [cylFourier_gaussRadialMonogenic_hermiteLaguerre_funkHecke (by omega) hk hP p hη hρ,
    hS'.tsum_eq]
  congr 1
  rw [integral_mul_weight_legendreSpace hm]
  simp only [hL, hC, hκ, mul_comm, mul_assoc, mul_left_comm]

@[deprecated (since := "2026-11-18")]
alias cylFourier_gaussRadialMonogenic_hermiteLaguerre_equation_4 :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_gegenbauer

/-- **[BDeSS08, p. 3], A) `k` even**, the series after (4), `m ≥ 3`:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+k/2}√π Γ(m/2 + k + p)/(Γ((1 − k)/2)
Γ((k + m − 1)/2) Γ(m/2 + k)) P_k(ξ)
∑_{ℓ ≥ k/2} (−2)^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)! Γ((2ℓ + 2 − k)/2))
₂F₁(−p, (k + 2ℓ + m)/2; m/2 + k; 2) |ξ|^{2ℓ−k}`, the sum written over `ℓ = k/2 + n`. -/
theorem cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_series (hm : 3 ≤ m) {k : ℕ}
    (hk : Even k) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-1) ^ (k / 2 + n) * 2 ^ (k / 2 + n) * ((k / 2 + n)! : ℝ) *
          Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + m - 1) / 2) /
          (((2 * (k / 2 + n))! : ℝ) * Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + 2 - k) / 2)) *
          terminating2F1 p (((k : ℝ) + 2 * ((k / 2 + n : ℕ) : ℝ) + m) / 2) ((m : ℝ) / 2 + k) 2 *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * j + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ) - 1 = 2 * j + (m : ℝ) / 2 - 1 := by push_cast; ring
  have hS := hasSum_cylEvenProfile hm j (hermiteLaguerre (2 * j + (m : ℝ) / 2 - 1) p) ρ
  rw [e1, cylFourier_gaussRadialMonogenic_even_funkHecke (by omega) (even_two_mul j) hP _ hη hρ,
    cliffordC_realize_smul hPh, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    ← hS.tsum_eq, show 2 * j / 2 = j by omega]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_right]
  congr 1
  funext n
  have hcoef := cylSpectrum_even_series_coeff hm j n
  have hG := Gamma_add_nat_eq_ascPochhammer_mul (x := (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ))
    (by positivity) p
  have hGp := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2 +
    ((2 * j : ℕ) : ℝ))).ne'
  have h2 : (2 : ℝ) ^ ((p : ℝ) + ((2 * j : ℕ) : ℝ) / 2) =
      2 ^ p * 2 ^ (((2 * j : ℕ) : ℝ) / 2) := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast]
  rw [radialFactor_hermiteLaguerre hc, h2, hG,
    show (((2 * j : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m) / 2 = (n : ℝ) + (2 * j + (m : ℝ) / 2) by
      push_cast; ring,
    show (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ) = 2 * j + (m : ℝ) / 2 by push_cast; ring,
    show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  rw [show (m : ℝ) / 2 + ((2 * j : ℕ) : ℝ) = 2 * j + (m : ℝ) / 2 by push_cast; ring] at hGp
  set Γc := Gamma (2 * j + (m : ℝ) / 2)
  set A := (ascPochhammer ℝ p).eval (2 * j + (m : ℝ) / 2)
  set T := terminating2F1 p ((n : ℝ) + (2 * j + (m : ℝ) / 2)) (2 * j + (m : ℝ) / 2) 2
  rw [show (2 : ℝ) ^ p * 2 ^ (((2 * j : ℕ) : ℝ) / 2) * √π * (A * Γc) =
    (2 ^ p * 2 ^ (((2 * j : ℕ) : ℝ) / 2) * √π * A) * Γc by ring, mul_div_mul_right _ _ hGp]
  linear_combination (-(ρ ^ (2 * j) * 2 ^ p * A * T * ρ ^ (2 * n))) * hcoef

/-! ## Remark 1: `k = 0` -/

/-- **[GR, p. 427, formula 4 with `u = 1`]**: for `ν, μ > 0`,
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} cos(ax) dx = ½ Γ(μ) Γ(ν)/Γ(μ + ν) ₁F₂(ν; 1/2, ν + μ; −a²/4)`, the
`cos` series integrated term by term against the Beta integrals
`∫₀¹ x^{2ν+2n−1} (1 − x²)^{μ−1} dx = Γ(ν + n) Γ(μ)/(2Γ(ν + n + μ))`. -/
theorem integral_rpow_mul_one_sub_sq_rpow_mul_cos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.cos (a * x) =
      1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) * hyp1F2 ν (1 / 2) (ν + μ) (-a ^ 2 / 4) := by
  rw [show 1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) = Gamma μ * Gamma ν / (2 * Gamma (μ + ν)) by
    ring]
  set F : ℝ → ℝ := fun x => x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) with hF
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith)
  have hmeas := (intervalIntegrable_iff.1 hFi).aestronglyMeasurable
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n x => F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n)! : ℝ)))
    (f := fun x => F x * Real.cos (a * x))
    (fun n x => |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ)))
    (fun n => hmeas.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        Nat.abs_cast]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (abs_nonneg a) ?_) _) (by positivity)
      rw [abs_of_pos hx.1]; exact hx.2)
    (Eventually.of_forall fun x _ => ((Real.hasSum_cosh |a|).mul_left |F x|).summable)
    (by
      have he : (fun x => ∑' n, |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ))) =
          fun x => Real.cosh |a| * |F x| := funext fun x => by
        rw [((Real.hasSum_cosh |a|).mul_left |F x|).tsum_eq]; ring
      rw [he]
      exact hFi.abs.const_mul _)
    (Eventually.of_forall fun x _ =>
      ((Real.hasSum_cos (a * x)).mul_left (F x)).congr_fun fun n => by ring)
  have hT := (hasSum_hyp1F2 ν (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < ν + μ)
    (-a ^ 2 / 4)).mul_left (Gamma μ * Gamma ν / (2 * Gamma (μ + ν)))
  refine key.unique (hT.congr_fun fun n => ?_)
  have hmom : ∫ x in (0 : ℝ)..1, F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n)! : ℝ)) =
      (-1) ^ n * a ^ (2 * n) / ((2 * n)! : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1 + (2 * n : ℕ)) * (1 - x ^ 2) ^ (μ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.rpow_add hx.1, Real.rpow_natCast, hF]
    ring
  have hB := integral_rpow_mul_one_sub_sq_rpow (β := 2 * ν - 1 + (2 * n : ℕ)) (γ := μ - 1)
    (by have := (2 * n : ℕ).cast_nonneg (α := ℝ); linarith) (by linarith)
  rw [show (2 * ν - 1 + ((2 * n : ℕ) : ℝ) + 1) / 2 = ν + n by push_cast; ring,
    show μ - 1 + 1 = μ by ring, show ν + n + (μ - 1) + 1 = ν + μ + n by ring] at hB
  have e1 := Gamma_add_nat_eq_ascPochhammer_mul hν n
  have e2 := Gamma_add_nat_eq_ascPochhammer_mul (x := ν + μ) (by linarith) n
  have hf := factorial_two_mul_eq n
  have hp1 := (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos n (ν + μ) (by linarith)).ne'
  have hG := (Gamma_pos_of_pos (by linarith : 0 < ν + μ)).ne'
  have hl : (n ! : ℝ) ≠ 0 := by positivity
  rw [hmom, hB, e1, e2, hf, show (-a ^ 2 / 4) ^ n = (-1) ^ n * a ^ (2 * n) / 4 ^ n by
    rw [pow_mul, div_pow, neg_pow], show μ + ν = ν + μ by ring]
  field_simp

/-- `P_{0,m} = 1`. -/
theorem legendreSpace_zero_eval (m : ℕ) (t : ℝ) : (legendreSpace m 0).eval t = 1 := by
  unfold legendreSpace
  split_ifs <;> simp

/-- `A_{m−1} (2π)^{−m/2} √π Γ((m − 1)/2)/Γ(m/2) = 2^{1−m/2}/Γ(m/2)`. -/
theorem cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi (hm : 2 ≤ m) :
    cylSphereArea m * fourierBesselConst m * (√π * Gamma (((m : ℝ) - 1) / 2) /
      Gamma ((m : ℝ) / 2)) = 2 ^ (1 - (m : ℝ) / 2) / Gamma ((m : ℝ) / 2) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := pi_rpow_mul_sqrt_mul_two_pi_rpow_neg (m : ℝ)
  have hG1 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) - 1) / 2)).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < (m : ℝ) / 2)).ne'
  have h2 : (2 : ℝ) ^ (1 - (m : ℝ) / 2) * 2 ^ ((m : ℝ) / 2) = 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have h3 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
  have hX : π ^ (((m : ℝ) - 1) / 2) * √π * (2 * π) ^ (-((m : ℝ) / 2)) =
      (2 ^ ((m : ℝ) / 2))⁻¹ := eq_inv_of_mul_eq_one_left h
  have hB : (2 : ℝ) ^ (1 - (m : ℝ) / 2) = 2 * (2 ^ ((m : ℝ) / 2))⁻¹ := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv]
  rw [cylSphereArea, fourierBesselConst, hB]
  calc 2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) * (2 * π) ^ (-((m : ℝ) / 2)) *
        (√π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2))
      = 2 * (π ^ (((m : ℝ) - 1) / 2) * √π * (2 * π) ^ (-((m : ℝ) / 2))) *
          (Gamma (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) / Gamma ((m : ℝ) / 2) := by
        ring
    _ = 2 * (2 ^ ((m : ℝ) / 2))⁻¹ / Gamma ((m : ℝ) / 2) := by rw [hX, div_self hG1, mul_one]

/-- `H_{2p,0}(√2 x) e^{−|x|²/2}` as `gaussRadialMonogenic` of the constant `1`. -/
theorem gaussRadialMonogenic_ofClifford_one (q : ℝ[X]) :
    gaussRadialMonogenic q (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      fun x : E => (q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1 := by
  funext x
  rw [gaussRadialMonogenic, gaussMonogenic, cliffordPolynomialRealize_ofClifford_one, smul_smul]

/-- **[BDeSS08, Remark 1], p. 4**: by the Funk–Hecke theorem and [GR], `m ≥ 2`,
`𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p−m/2+1} p!/Γ(m/2) ∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1}
₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr`. -/
theorem cylFourier_hermiteLaguerre_zero (hm : 2 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ ((p : ℝ) - (m : ℝ) / 2 + 1) * (p ! : ℝ) / Gamma ((m : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
          hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m 1 := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [← gaussRadialMonogenic_ofClifford_one,
    show (m : ℝ) / 2 - 1 = (m : ℝ) / 2 + ((0 : ℕ) : ℝ) - 1 by simp,
    cylFourier_gaussRadialMonogenic_even_funkHecke hm (⟨0, rfl⟩ : Even 0)
      ofClifford_one_mem_homogeneousMonogenicSubmodule _ hη hρ,
    cliffordPolynomialRealize_ofClifford_one, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one]
  congr 1
  have ht : ∀ r : ℝ, ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m 0).eval t =
      √π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ρ ^ 2) / 4) := fun r => by
    simp only [legendreSpace_zero_eval, mul_one]
    rw [integral_cos_mul_sqrt_one_sub_sq_mul_rpow (by linarith),
      show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
      show ((m : ℝ) - 3) / 2 + 3 / 2 = (m : ℝ) / 2 by ring, mul_pow]
  rw [cylEvenProfile]
  simp only [ht, Nat.cast_zero, add_zero, zero_add, hermiteLaguerre, eval_mul, eval_C]
  have hC := cylSphereArea_mul_fourierBesselConst_mul_sqrt_pi hm
  have hI : ∀ r : ℝ, Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2)) *
      (√π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ρ ^ 2) / 4)) =
      (2 ^ p * (p ! : ℝ) * (√π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2))) *
        ((generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
          r ^ (m - 1) * hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2)
            (-(r ^ 2 * ρ ^ 2) / 4)) := fun r => by ring
  simp only [hI, integral_const_mul]
  have h2 : (2 : ℝ) ^ ((p : ℝ) - (m : ℝ) / 2 + 1) = 2 ^ p * 2 ^ (1 - (m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; ring_nf
  rw [h2]
  linear_combination (2 ^ p * (p ! : ℝ) * ∫ r in Ioi (0 : ℝ),
    (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
      hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ρ ^ 2) / 4)) * hC

/-- **[BDeSS08, Remark 1], p. 4**, (5) at `k = 0`, `m ≥ 3`:
`𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ) = 2ᵖ Γ(m/2 + p)/Γ(m/2)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂((m + 2u)/2, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem cylFourier_hermiteLaguerre_zero_closed (hm : 3 ≤ m) (p : ℕ) (ξ : E) :
    cylFourier m (fun x : E => ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ p * Gamma ((m : ℝ) / 2 + p) / Gamma ((m : ℝ) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (((m : ℝ) + 2 * u) / 2) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2)) • cliffordC m 1 := by
  have h := cylFourier_gaussRadialMonogenic_hermiteLaguerre_even hm (⟨0, rfl⟩ : Even 0)
    ofClifford_one_mem_homogeneousMonogenicSubmodule p ξ
  rw [gaussRadialMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one] at h
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_add] at h
  rw [h]
  congr 1
  rw [Gamma_add_nat_eq_ascPochhammer_mul (by positivity : (0 : ℝ) < (m : ℝ) / 2),
    mul_div_assoc, mul_div_cancel_right₀ _ (Gamma_pos_of_pos
      (by positivity : (0 : ℝ) < (m : ℝ) / 2)).ne']

/-- **[BDeSS08, Remark 1], p. 4**, the integral formula proved by the two expressions, `m ≥ 3`:
`∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1} ₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr
= 2^{m/2−1} Γ(m/2 + p)/p! ∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(m/2 + u, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem integral_generalizedLaguerre_mul_hyp1F2 (hm : 3 ≤ m) (p : ℕ) (ξ : E) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4) =
      2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2 + p) / (p ! : ℝ) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((m : ℝ) / 2 + u) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2) := by
  have h1 := cylFourier_hermiteLaguerre_zero (by omega) p ξ
  rw [cylFourier_hermiteLaguerre_zero_closed hm p ξ] at h1
  have hne : cliffordC m (1 : EuclideanCliffordAlgebra m) ≠ 0 := fun h => one_ne_zero
    (cliffordC_injective (h.trans (map_zero _).symm))
  have h2 := smul_left_injective ℝ hne h1
  have hG := (Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2)).ne'
  have hp : (p ! : ℝ) ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ ((p : ℝ) - (m : ℝ) / 2 + 1) * 2 ^ ((m : ℝ) / 2 - 1) = 2 ^ p := by
    rw [← Real.rpow_add two_pos, show (p : ℝ) - (m : ℝ) / 2 + 1 + ((m : ℝ) / 2 - 1) = p by ring,
      Real.rpow_natCast]
  have h4 : (0 : ℝ) < 2 ^ ((p : ℝ) - (m : ℝ) / 2 + 1) := by positivity
  simp only [show ∀ u : ℕ, ((m : ℝ) + 2 * u) / 2 = (m : ℝ) / 2 + u from fun u => by ring] at h2
  set S := ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((m : ℝ) / 2 + u)
    (((m : ℝ) - 1) / 2) ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2)
  set I := ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
    Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
    hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)
  set Γp := Gamma ((m : ℝ) / 2 + p)
  set Γ0 := Gamma ((m : ℝ) / 2)
  generalize (2 : ℝ) ^ ((p : ℝ) - (m : ℝ) / 2 + 1) = X at h2 h3 h4
  generalize (2 : ℝ) ^ ((m : ℝ) / 2 - 1) = Y at h3 ⊢
  have hX : X ≠ 0 := h4.ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj₀ hG] at h2
  rw [div_mul_eq_mul_div, eq_div_iff hp]
  apply mul_left_cancel₀ hX
  linear_combination (-1 : ℝ) * h2 - (Γp * S) * h3

/-! ## The basis and the kernel -/

/-- **[BDeSS08, (1)], p. 1**: the normalized `φ_{s,k,j} = 2^{m/4}/γ_{s,k}^{1/2} H_{s,k}(√2 x)
P(√2 x) e^{−|x|²/2}` are orthonormal: `∫ \overline{φ_{s,P}} φ_{t,Q} = δ_{st} δ_{kl}
∫_{S^{m−1}} P̄ Q dσ`. -/
theorem cliffordIntegral_normalized_cliffordHermite (hm : 0 < m) {k l : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m l)
    (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m s k)) •
        gaussPolyReal m (cliffordHermite s P) x) *
      ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m t l)) •
        gaussPolyReal m (cliffordHermite t Q) x)) =
      if s = t ∧ k = l then sphereInner (sphereRestrict m P) (sphereRestrict m Q) else 0 := by
  simp only [map_smul, smul_mul_smul_comm]
  rw [cliffordIntegral_real_smul, cliffordIntegral_cliffordConj_mul_cliffordHermite_eq hm hP hPm
    hQ hQm]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hγ := cliffordHermiteGamma_pos hm s k
    rw [smul_smul]
    convert one_smul ℝ _ using 2
    have h4 : (2 : ℝ) ^ ((m : ℝ) / 4) * 2 ^ ((m : ℝ) / 4) * 2 ^ (-(m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf; simp
    have hs := Real.mul_self_sqrt hγ.le
    have hs0 : √(cliffordHermiteGamma m s k) ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
    field_simp
    simp only [neg_div] at h4
    linear_combination (cliffordHermiteGamma m s k) * h4 - hs
  · rw [smul_zero]

/-- **[BDeSS08, p. 2]**: the basis elements are rapidly decreasing, hence integrable, and their
cylindrical Fourier images are bounded, continuous and vanish at infinity (Theorem 2 of
[BDeSS10b]), `m ≥ 2`. -/
theorem cylFourier_cliffordHermiteFunction (hm : 2 ≤ m) (s : ℕ) (P : CliffordPolynomial m) :
    Integrable (cliffordHermiteFunction m s P) ∧
      MemLp (cylFourier m (cliffordHermiteFunction m s P)) ⊤ volume ∧
      Continuous (cylFourier m (cliffordHermiteFunction m s P)) ∧
      Tendsto (cylFourier m (cliffordHermiteFunction m s P)) (cocompact _) (𝓝 0) := by
  have hi := (cliffordHermiteFunction m s P).integrable (μ := volume)
  obtain ⟨h1, h2, h3, -⟩ := cylFourier_integrable hm hi
  exact ⟨hi, h1, h2, h3⟩

/-- **[BDeSS08, p. 3]**: in the decomposition (3), the terms `A = cos(rρ√(1 − t²))` and
`C = −rρ η ω sinc(rρ√(1 − t²))` are even in `t`, `B = −rρ t sinc(rρ√(1 − t²))` is odd. -/
theorem cylKernel_pieces_parity (r ρ t : ℝ) :
    Real.cos (r * ρ * √(1 - (-t) ^ 2)) = Real.cos (r * ρ * √(1 - t ^ 2)) ∧
      -(r * ρ * (-t) * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(-(r * ρ * t * Real.sinc (r * ρ * √(1 - t ^ 2)))) ∧
      -(r * ρ * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(r * ρ * Real.sinc (r * ρ * √(1 - t ^ 2))) :=
  ⟨by rw [neg_sq], by rw [neg_sq]; ring, by rw [neg_sq]⟩

end CliffordAnalysis
