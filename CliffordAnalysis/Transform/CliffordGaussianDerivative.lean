/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteReconstruction
public import CliffordAnalysis.Spherical.HermiteFilterCliffordExpansion
public import CliffordAnalysis.Spherical.CliffordHermiteTransformExpansion
public import CliffordAnalysis.Smooth.ComplexCliffordProduct
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import CliffordAnalysis.GeneralizedPower.Integral

/-!
# Gaussian derivatives in Clifford analysis and the complex Gaussian derivative filters

The derivatives `D_n = ∂ⁿ D_0` of the Gaussian `D_0(x) = N e^{−a|x|²}` on `ℝᵐ` by the Dirac operator, as
[BDeSS06e, §4.2] introduces them:

* `cliffordGaussDeriv N a n` — `D_n`; `cliffordGaussDeriv_eq` — `D_n(x) = (−1)ⁿ N (√(2a))ⁿ H_n(√(2a) x) e^{−a|x|²}`,
  `H_n` the radial Clifford–Hermite polynomials; `cliffordGaussDeriv_neg`, `cliffordGaussDeriv_even`,
  `cliffordGaussDeriv_odd` — even or odd in `x`, scalar or vector valued;
* `integral_gauss_amplitude_euclidean`, `integral_gauss_energy_euclidean` — `N₁ = (a/π)^{m/2}`,
  `N₂ = (2a/π)^{m/4}`;
* `cliffordGaussDerivSchwartz` — `D_n` in `𝓢(ℝᵐ; ℂ_m)`, the dilated Clifford–Hermite wavelet;
  `unitaryFourier_cliffordGaussDerivSchwartz` — `F[D_n](y) = N (2a)^{−m/2} (iy)ⁿ e^{−|y|²/(4a)}`;
  `norm_unitaryFourier_cliffordGaussDerivSchwartz_sq` — `|F[D_n](y)|² = N² (2a)^{−m} e^{−|y|²/(2a)} |y|^{2n}`;
* `cliffordL2Norm` — `‖f‖₂ = (∫ |f|²)^{1/2}` in the coordinates of `ℂ_m`; `cliffordL2Norm_gaussDeriv_eq_fourier` —
  (13), by Plancherel; `cliffordL2Norm_gaussDeriv_sq` — `‖D_n‖₂² = N² A_m (2a)^{n−m/2} Γ(n + m/2)/2`;
* `integral_Ioi_pow_mul_exp_neg_mul_sq_even`, `integral_Ioi_pow_mul_exp_neg_mul_sq_odd` — the table integrals
  `∫₀^∞ x^{2k} e^{−αx²} = (2k−1)!! √π/(2^{k+1} α^{k+1/2})`, `∫₀^∞ x^{2k+1} e^{−αx²} = k!/(2α^{k+1})`;
* the closed forms of `‖D_n‖₂` for `m` even and odd, (14), the ratio `‖D_n‖₂/‖D_{n−1}‖₂ = √(n − 1 + m/2)/σ`
  and the equal-norm values `k_{L²}` of the complex Gaussian derivative filters.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set SchwartzMap
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **The Gaussian derivatives in Clifford analysis** `D_n(x) = ∂ⁿ (N e^{−a|x|²})`. -/
def cliffordGaussDeriv (N a : ℝ) (n : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  smoothDirac^[n] (fun y => (N * Real.exp (-a * euclideanNormSq y)) • (1 : EuclideanCliffordAlgebra m)) x

/-- **`D_n(x) = (−1)ⁿ N (√(2a))ⁿ H_n(√(2a) x) e^{−a|x|²}`**. -/
theorem cliffordGaussDeriv_eq {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordGaussDeriv N a n x =
      ((-1) ^ n * N * √(2 * a) ^ n * Real.exp (-a * euclideanNormSq x)) •
        cliffordHermiteRadial m 0 n (√(2 * a) • x) := by
  have hf : (fun y : EuclideanPoint m => (N * Real.exp (-a * euclideanNormSq y)) • (1 : EuclideanCliffordAlgebra m)) =
      N • fun y => (fun z : EuclideanPoint m => Real.exp (-euclideanNormSq z / 2) • (1 : EuclideanCliffordAlgebra m))
        (√(2 * a) • y) := by
    funext y
    simp only [Pi.smul_apply, smul_smul, euclideanNormSq_smul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * a)]
    congr 2; ring_nf
  rw [cliffordGaussDeriv, hf, iterate_smoothDirac_real_smul, Pi.smul_apply,
    iterate_smoothDirac_comp_smul n (fun z : EuclideanPoint m =>
      Real.exp (-euclideanNormSq z / 2) • (1 : EuclideanCliffordAlgebra m)),
    iterate_smoothDirac_gaussian, smul_smul, smul_smul, euclideanNormSq_smul,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * a)]
  congr 1
  rw [show -(2 * a * euclideanNormSq x) / 2 = -a * euclideanNormSq x by ring]
  ring

/-- `D_n(x) = N (−√(2a))ⁿ ψ_n(√(2a) x)`, `ψ_n(x) = e^{−|x|²/2} H_n(x)` the Clifford–Hermite wavelet. -/
theorem cliffordGaussDeriv_eq_wavelet {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordGaussDeriv N a n x = (N * (-√(2 * a)) ^ n) • cliffordHermiteWavelet m n (√(2 * a) • x) := by
  rw [cliffordGaussDeriv_eq ha, cliffordHermiteWavelet, smul_smul, euclideanNormSq_smul,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * a), neg_pow]
  congr 1
  rw [show -(2 * a * euclideanNormSq x) / 2 = -a * euclideanNormSq x by ring]
  ring

/-- **Parity**: `D_n(−x) = (−1)ⁿ D_n(x)`, an even function for `n` even and odd for `n` odd. -/
theorem cliffordGaussDeriv_neg {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordGaussDeriv N a n (-x) = ((-1 : ℝ) ^ n) • cliffordGaussDeriv N a n x := by
  rw [cliffordGaussDeriv_eq ha, cliffordGaussDeriv_eq ha, smul_neg, cliffordHermiteRadial_neg,
    euclideanNormSq_neg, smul_comm]

/-- `D_n` is scalar valued for `n` even. -/
theorem cliffordGaussDeriv_even {a : ℝ} (ha : 0 ≤ a) (N : ℝ) {n : ℕ} (hn : Even n) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordGaussDeriv N a n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c := by
  obtain ⟨c, hc⟩ := cliffordHermiteRadial_even_eq_algebraMap hn 0 (√(2 * a) • x)
  refine ⟨((-1) ^ n * N * √(2 * a) ^ n * Real.exp (-a * euclideanNormSq x)) * c, ?_⟩
  rw [cliffordGaussDeriv_eq ha, hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]

/-- `D_n` is vector valued for `n` odd. -/
theorem cliffordGaussDeriv_odd {a : ℝ} (ha : 0 ≤ a) (N : ℝ) {n : ℕ} (hn : Odd n) (x : EuclideanPoint m) :
    ∃ v : EuclideanPoint m, cliffordGaussDeriv N a n x = ιₘ v := by
  obtain ⟨c, hc⟩ := cliffordHermiteRadial_odd_eq_smul hn 0 (√(2 * a) • x)
  refine ⟨(((-1) ^ n * N * √(2 * a) ^ n * Real.exp (-a * euclideanNormSq x)) * c) • (√(2 * a) • x), ?_⟩
  rw [cliffordGaussDeriv_eq ha, hc, smul_smul]
  simp only [map_smul]

/-! ### Normalizations -/

/-- **Amplitude normalization**: `∫_{ℝᵐ} (a/π)^{m/2} e^{−a|x|²} dV(x) = 1`. -/
theorem integral_gauss_amplitude_euclidean {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin m), (a / π) ^ ((m : ℝ) / 2) * Real.exp (-a * ‖x‖ ^ 2) = 1 := by
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ha, finrank_euclideanSpace_fin,
    ← Real.mul_rpow (by positivity) (by positivity), show a / π * (π / a) = 1 by field_simp, Real.one_rpow]

/-- **Energy normalization**: `∫_{ℝᵐ} ((2a/π)^{m/4} e^{−a|x|²})² dV(x) = 1`. -/
theorem integral_gauss_energy_euclidean {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin m), ((2 * a / π) ^ ((m : ℝ) / 4) * Real.exp (-a * ‖x‖ ^ 2)) ^ 2 = 1 := by
  have e : (fun x : EuclideanSpace ℝ (Fin m) => ((2 * a / π) ^ ((m : ℝ) / 4) * Real.exp (-a * ‖x‖ ^ 2)) ^ 2) =
      fun x => (2 * a / π) ^ ((m : ℝ) / 2) * Real.exp (-(2 * a) * ‖x‖ ^ 2) := by
    funext x
    rw [mul_pow, ← Real.rpow_natCast ((2 * a / π) ^ ((m : ℝ) / 4)), ← Real.rpow_mul (by positivity),
      ← Real.exp_nat_mul]
    congr 2
    · push_cast; ring
    · push_cast; ring
  rw [e]
  exact integral_gauss_amplitude_euclidean (by positivity)

/-! ### The Fourier transform -/

theorem sqrt_two_mul_pos {a : ℝ} (ha : 0 < a) : 0 < √(2 * a) := Real.sqrt_pos.2 (by positivity)

variable (m) in
/-- **`D_n` in `𝓢(ℝᵐ; ℂ_m)`**: `N (−√(2a))ⁿ Ψ_n(√(2a) x)`, `Ψ_n` the Clifford–Hermite wavelet. -/
def cliffordGaussDerivSchwartz (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) : CliffordSchwartz m :=
  ((N * (-√(2 * a)) ^ n : ℝ) : ℂ) • schwartzDilation _ _ √(2 * a) (sqrt_two_mul_pos ha).ne'
    (genCliffordHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 n)

theorem cliffordGaussDerivSchwartz_apply (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordGaussDerivSchwartz m N ha n x = cliffordC m (cliffordGaussDeriv N a n (WithLp.ofLp x)) := by
  rw [cliffordGaussDerivSchwartz, smul_apply, schwartzDilation_apply,
    genCliffordHermiteWaveletSchwartz_apply (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1), genCliffordHermiteWavelet_one, cliffordGaussDeriv_eq_wavelet ha.le,
    map_smul, WithLp.ofLp_smul, Complex.coe_smul]

/-- **The Fourier transform of the Gaussian derivatives**:
`F[D_n](y) = (iy)ⁿ F[D_0](y) = N (1/√(2a))ᵐ (iy)ⁿ e^{−|y|²/(4a)}`, in the coordinates of `ℂ_m`. -/
theorem unitaryFourier_cliffordGaussDerivSchwartz (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y =
      ((N * (1 / √(2 * a)) ^ m * Real.exp (-‖y‖ ^ 2 / (4 * a)) : ℝ) * Complex.I ^ n : ℂ) •
        cliffordC m (ιₘ (WithLp.ofLp y) ^ n) := by
  have hs := sqrt_two_mul_pos ha
  rw [cliffordGaussDerivSchwartz, map_smul, smul_apply, unitaryFourier_dilation_apply hs,
    unitaryFourier_genCliffordHermiteWaveletSchwartz (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) hm, finrank_euclideanSpace_fin]
  simp only [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul, mul_one,
    add_zero, WithLp.ofLp_smul, map_smul, smul_pow, euclideanNormSq_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [← norm_sq_eq_euclideanNormSq_ofLp]
  have hsq : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have he : -((√(2 * a))⁻¹ ^ 2 * ‖y‖ ^ 2) / 2 = -‖y‖ ^ 2 / (4 * a) := by
    rw [inv_pow, hsq]; field_simp; ring
  rw [he]
  push_cast
  have hne : ((√(2 * a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : (-((√(2 * a) : ℝ) : ℂ)) ^ n * ((-Complex.I) ^ n * ((((√(2 * a) : ℝ) : ℂ))⁻¹) ^ n) =
      Complex.I ^ n := by
    rw [← mul_pow, ← mul_pow, show -((√(2 * a) : ℝ) : ℂ) * (-Complex.I * (((√(2 * a) : ℝ) : ℂ))⁻¹) =
      Complex.I by field_simp]
  rw [← h1]
  ring

/-- `F[D_n](y) = (iy)ⁿ F[D_0](y)`, the differentiation rule (3) applied `n` times. -/
theorem unitaryFourier_cliffordGaussDerivSchwartz_eq_mul (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y =
      Complex.I ^ n • cliffordMulC (ιₘ (WithLp.ofLp y) ^ n) (unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha 0) y) := by
  rw [unitaryFourier_cliffordGaussDerivSchwartz hm, unitaryFourier_cliffordGaussDerivSchwartz hm, pow_zero,
    pow_zero, mul_one, map_smul, cliffordMulC_cliffordC, mul_one, smul_smul, mul_comm]

/-- **`|F[D_n](y)|² = N² (1/(2a))ᵐ e^{−|y|²/(2a)} |y|^{2n}`**. -/
theorem norm_unitaryFourier_cliffordGaussDerivSchwartz_sq (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y‖ ^ 2 =
      N ^ 2 * (1 / (2 * a)) ^ m * Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n) := by
  have hn : euclideanNorm (WithLp.ofLp y) = ‖y‖ := by
    rw [← euclideanNorm_euclideanSpaceEquiv]; rfl
  have hsq : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hpow : ((1 / √(2 * a)) ^ m) ^ 2 = (1 / (2 * a)) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow, hsq]
  have hexp : Real.exp (-‖y‖ ^ 2 / (4 * a)) ^ 2 = Real.exp (-‖y‖ ^ 2 / (2 * a)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  have hy : (‖y‖ ^ n) ^ 2 = ‖y‖ ^ (2 * n) := by rw [← pow_mul, mul_comm]
  rw [unitaryFourier_cliffordGaussDerivSchwartz hm, norm_smul, norm_cliffordC_ι_pow, hn, norm_mul, norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow,
    hpow, hexp, hy]

/-! ### The `L²` norm -/

variable (m) in
/-- **The `L²` norm** `‖f‖₂ = (∫ |f(x)|² dV(x))^{1/2}` of a Clifford-valued function, `|·|` the norm of `ℂ_m`. -/
def cliffordL2Norm (f : EuclideanPoint m → EuclideanCliffordAlgebra m) : ℝ :=
  √(∫ x : EuclideanSpace ℝ (Fin m), ‖cliffordC m (f (WithLp.ofLp x))‖ ^ 2)

/-- **(13)**, by the Parseval formula: `‖D_n‖₂ = ‖F[D_n]‖₂ = N (1/(2a))^{m/2} (∫ e^{−|y|²/(2a)} |y|^{2n} dV(y))^{1/2}`. -/
theorem cliffordL2Norm_gaussDeriv_eq_fourier (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm m (cliffordGaussDeriv N a n) =
        √(∫ y, ‖unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y‖ ^ 2) ∧
      cliffordL2Norm m (cliffordGaussDeriv N a n) =
        N * (1 / (2 * a)) ^ ((m : ℝ) / 2) *
          √(∫ y : EuclideanSpace ℝ (Fin m), Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n)) := by
  have h1 : cliffordL2Norm m (cliffordGaussDeriv N a n) =
      √(∫ y, ‖unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y‖ ^ 2) := by
    rw [cliffordL2Norm, integral_norm_sq_unitaryFourier]
    simp_rw [cliffordGaussDerivSchwartz_apply]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp_rw [norm_unitaryFourier_cliffordGaussDerivSchwartz_sq hm]
  have e : (fun y : EuclideanSpace ℝ (Fin m) => N ^ 2 * (1 / (2 * a)) ^ m * Real.exp (-‖y‖ ^ 2 / (2 * a)) *
      ‖y‖ ^ (2 * n)) = fun y => (N ^ 2 * (1 / (2 * a)) ^ m) * (Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n)) := by
    funext y; ring
  rw [e, integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **(13) in spherical coordinates**:
`∫_{ℝᵐ} e^{−|y|²/(2a)} |y|^{2n} dV(y) = A_m ∫₀^∞ e^{−ρ²/(2a)} ρ^{2n+m−1} dρ`, `A_m` the area of `S^{m−1}`. -/
theorem integral_gauss_mul_norm_pow_eq_radial (hm : 0 < m) (a : ℝ) (n : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin m), Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n) =
      (sphereMeasure m).real univ * ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / (2 * a)) * ρ ^ (2 * n + m - 1) := by
  have h := integral_radial hm (fun r : ℝ => Real.exp (-r ^ 2 / (2 * a)) * r ^ (2 * n))
  have h2 := integral_euclideanSpaceEquiv (n := m)
    (fun x : EuclideanPoint m => Real.exp (-euclideanNorm x ^ 2 / (2 * a)) * euclideanNorm x ^ (2 * n))
  simp only [euclideanNorm_euclideanSpaceEquiv] at h2
  rw [h2, h, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [show 2 * n + m - 1 = (m - 1) + 2 * n by omega, pow_add]
  ring

/-- `∫₀^∞ e^{−ρ²/(2a)} ρ^{2n+m−1} dρ = (2a)^{n+m/2} Γ(n + m/2)/2`. -/
theorem integral_Ioi_gauss_mul_pow (hm : 0 < m) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / (2 * a)) * ρ ^ (2 * n + m - 1) =
      (2 * a) ^ ((n : ℝ) + m / 2) * Real.Gamma (n + m / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_sq_Ioi (β := ((2 * n + m - 1 : ℕ) : ℝ)) (u := (2 * a)⁻¹)
    (by have := Nat.cast_nonneg (α := ℝ) (2 * n + m - 1); linarith) (by positivity)
  have hb : ((2 * n + m - 1 : ℕ) : ℝ) + 1 = 2 * (n + m / 2) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hb] at h
  have e : ∀ ρ : ℝ, ρ ^ ((2 * n + m - 1 : ℕ) : ℝ) * Real.exp (-((2 * a)⁻¹ * ρ ^ 2)) =
      Real.exp (-ρ ^ 2 / (2 * a)) * ρ ^ (2 * n + m - 1) := fun ρ => by
    rw [Real.rpow_natCast, mul_comm]; congr 2; field_simp
  simp_rw [e] at h
  rw [h, show 2 * ((n : ℝ) + m / 2) / 2 = n + m / 2 by ring, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  ring

/-- **`‖D_n‖₂² = N² A_m (2a)^{n−m/2} Γ(n + m/2)/2`**. -/
theorem cliffordL2Norm_gaussDeriv_sq (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm m (cliffordGaussDeriv N a n) ^ 2 =
      N ^ 2 * (sphereMeasure m).real univ * (2 * a) ^ ((n : ℝ) - m / 2) * Real.Gamma (n + m / 2) / 2 := by
  rw [(cliffordL2Norm_gaussDeriv_eq_fourier hm hN ha n).2, integral_gauss_mul_norm_pow_eq_radial hm,
    integral_Ioi_gauss_mul_pow hm ha]
  have hA := sphereMeasure_real_univ_pos hm
  have hΓ : 0 < Real.Gamma (n + m / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ((1 / (2 * a)) ^ ((m : ℝ) / 2)) ^ 2 = (2 * a) ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    push_cast; ring_nf
  rw [h1]
  have h2 : (2 * a) ^ ((n : ℝ) - m / 2) = (2 * a) ^ (-(m : ℝ)) * (2 * a) ^ ((n : ℝ) + m / 2) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  rw [h2]
  ring

/-! ### The integral table and the closed forms -/

/-- `Γ(k + 1/2) = (2k − 1)!! √π/2ᵏ`, `(2k − 1)!! = 1·3⋯(2k − 1)`. -/
theorem gamma_nat_add_half (k : ℕ) : Real.Gamma (k + 1 / 2) = oddDoubleFactorial k * √π / 2 ^ k := by
  induction k with
  | zero => simpa [oddDoubleFactorial] using Real.Gamma_one_half_eq
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih]
    simp only [oddDoubleFactorial, Finset.prod_range_succ]
    field_simp
    ring

/-- **The table integral for even powers**: `∫₀^∞ x^{2k} e^{−αx²} dx = (2k−1)!! √π/(2^{k+1} α^{k+1/2})`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_sq_even {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-α * x ^ 2) =
      oddDoubleFactorial k * √π / (2 ^ (k + 1) * α ^ ((k : ℝ) + 1 / 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_sq_Ioi (β := ((2 * k : ℕ) : ℝ)) (u := α)
    (by have := Nat.cast_nonneg (α := ℝ) (2 * k); linarith) hα
  simp only [Real.rpow_natCast, neg_mul] at h ⊢
  rw [h, show (((2 * k : ℕ) : ℝ) + 1) / 2 = k + 1 / 2 by push_cast; ring, gamma_nat_add_half,
    Real.rpow_neg hα.le]
  rw [pow_succ]
  field_simp

/-- **The table integral for odd powers**: `∫₀^∞ x^{2k+1} e^{−αx²} dx = k!/(2α^{k+1})`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_sq_odd {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k + 1) * Real.exp (-α * x ^ 2) = k.factorial / (2 * α ^ (k + 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_sq_Ioi (β := ((2 * k + 1 : ℕ) : ℝ)) (u := α)
    (by have := Nat.cast_nonneg (α := ℝ) (2 * k + 1); linarith) hα
  simp only [Real.rpow_natCast, neg_mul] at h ⊢
  rw [h, show (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg hα.le, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  field_simp

/-- **`‖D_n‖₂` for `m = 2j` even**: `N √(A_m (n − 1 + m/2)! 2^{n−m/2−1} a^{n−m/2})`. -/
theorem cliffordL2Norm_gaussDeriv_even {j : ℕ} (hj : 0 < j) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm (2 * j) (cliffordGaussDeriv N a n) =
      N * √((sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * 2 ^ ((n : ℝ) - j - 1) *
        a ^ ((n : ℝ) - j)) := by
  have hm : 0 < 2 * j := by omega
  have hsq := cliffordL2Norm_gaussDeriv_sq hm hN ha n
  have hΓ : Real.Gamma (n + ((2 * j : ℕ) : ℝ) / 2) = (n + j - 1).factorial := by
    rw [show (n : ℝ) + ((2 * j : ℕ) : ℝ) / 2 = ((n + j - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h2a : (2 * a) ^ ((n : ℝ) - ((2 * j : ℕ) : ℝ) / 2) = 2 ^ ((n : ℝ) - j) * a ^ ((n : ℝ) - j) := by
    rw [Real.mul_rpow (by norm_num) ha.le]; push_cast; ring_nf
  have h2 : (2 : ℝ) ^ ((n : ℝ) - j - 1) = 2 ^ ((n : ℝ) - j) / 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have hX : N ^ 2 * (sphereMeasure (2 * j)).real univ * (2 * a) ^ ((n : ℝ) - ((2 * j : ℕ) : ℝ) / 2) *
      Real.Gamma (n + ((2 * j : ℕ) : ℝ) / 2) / 2 = N ^ 2 * ((sphereMeasure (2 * j)).real univ *
        (n + j - 1).factorial * 2 ^ ((n : ℝ) - j - 1) * a ^ ((n : ℝ) - j)) := by
    rw [hΓ, h2a, h2]; ring
  have hnn : 0 ≤ cliffordL2Norm (2 * j) (cliffordGaussDeriv N a n) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnn, hsq, hX, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN]

/-- **`‖D_n‖₂` for `m = 2j + 1` odd**: `N √(A_m 1·3⋯(2n + m − 2) √π a^{n−m/2}/2^{m+1/2})`. -/
theorem cliffordL2Norm_gaussDeriv_odd (j : ℕ) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm (2 * j + 1) (cliffordGaussDeriv N a n) =
      N * √((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π *
        a ^ ((n : ℝ) - ((2 * j + 1 : ℕ) : ℝ) / 2) / 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2)) := by
  have hm : 0 < 2 * j + 1 := by omega
  have hsq := cliffordL2Norm_gaussDeriv_sq hm hN ha n
  have hΓ : Real.Gamma (n + ((2 * j + 1 : ℕ) : ℝ) / 2) = oddDoubleFactorial (n + j) * √π / 2 ^ (n + j) := by
    rw [show (n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2 = ((n + j : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      gamma_nat_add_half]
  set x := (n : ℝ) - ((2 * j + 1 : ℕ) : ℝ) / 2
  have hp : (2 : ℝ) ^ x * 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2) = 2 ^ (n + j) * 2 := by
    rw [← Real.rpow_add two_pos, ← pow_succ, ← Real.rpow_natCast]; congr 1; simp only [x]; push_cast; ring
  have hq : (2 : ℝ) ^ x / (2 ^ (n + j) * 2) = 1 / 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hp]
  have hX : N ^ 2 * (sphereMeasure (2 * j + 1)).real univ * (2 * a) ^ x *
      (oddDoubleFactorial (n + j) * √π / 2 ^ (n + j)) / 2 =
      N ^ 2 * ((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π *
        a ^ x / 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2)) := by
    rw [Real.mul_rpow (by norm_num) ha.le]
    rw [show N ^ 2 * (sphereMeasure (2 * j + 1)).real univ * (2 ^ x * a ^ x) *
        (oddDoubleFactorial (n + j) * √π / 2 ^ (n + j)) / 2 =
        N ^ 2 * ((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π * a ^ x) *
          (2 ^ x / (2 ^ (n + j) * 2)) by ring, hq]
    ring
  rw [hΓ] at hsq
  have hnn : 0 ≤ cliffordL2Norm (2 * j + 1) (cliffordGaussDeriv N a n) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnn, hsq, hX, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN]

/-- `(1/(2σ²))^x = σ^{−2x}/2^x`. -/
theorem one_div_two_mul_sq_rpow {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (1 / (2 * σ ^ 2)) ^ x = σ ^ (-(2 * x)) / 2 ^ x := by
  rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Real.rpow_neg hσ.le]
  push_cast
  field_simp

/-- **(14) for `m = 2j` even**: with `a = 1/(2σ²)`, `‖D_n‖₂ = N √(A_m (n − 1 + m/2)! σ^{m−2n}/2)`. -/
theorem cliffordL2Norm_gaussDeriv_even_sigma {j : ℕ} (hj : 0 < j) {N : ℝ} (hN : 0 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) :
    cliffordL2Norm (2 * j) (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) =
      N * √((sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * σ ^ (((2 * j : ℕ) : ℝ) - 2 * n) / 2) := by
  rw [cliffordL2Norm_gaussDeriv_even hj hN (by positivity) n, one_div_two_mul_sq_rpow hσ]
  have h2 : (2 : ℝ) ^ ((n : ℝ) - j - 1) / 2 ^ ((n : ℝ) - j) = 1 / 2 := by
    rw [← Real.rpow_sub two_pos, show (n : ℝ) - j - 1 - (n - j) = -1 by ring, Real.rpow_neg_one, one_div]
  congr 2
  rw [show -(2 * ((n : ℝ) - j)) = ((2 * j : ℕ) : ℝ) - 2 * n by push_cast; ring]
  rw [show (sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * 2 ^ ((n : ℝ) - j - 1) *
      (σ ^ (((2 * j : ℕ) : ℝ) - 2 * n) / 2 ^ ((n : ℝ) - j)) =
      (sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * σ ^ (((2 * j : ℕ) : ℝ) - 2 * n) *
        (2 ^ ((n : ℝ) - j - 1) / 2 ^ ((n : ℝ) - j)) by ring, h2]
  ring

/-- **(14) for `m = 2j + 1` odd**: with `a = 1/(2σ²)`,
`‖D_n‖₂ = N √(A_m 1·3⋯(2n + m − 2) √π σ^{m−2n}/2^{n+m/2+1/2})`. -/
theorem cliffordL2Norm_gaussDeriv_odd_sigma (j : ℕ) {N : ℝ} (hN : 0 ≤ N) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    cliffordL2Norm (2 * j + 1) (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) =
      N * √((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π *
        σ ^ (((2 * j + 1 : ℕ) : ℝ) - 2 * n) / 2 ^ ((n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2 + 1 / 2)) := by
  rw [cliffordL2Norm_gaussDeriv_odd j hN (by positivity) n, one_div_two_mul_sq_rpow hσ]
  set x := (n : ℝ) - ((2 * j + 1 : ℕ) : ℝ) / 2
  have h2 : (2 : ℝ) ^ x * 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2) =
      2 ^ ((n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2 + 1 / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; simp only [x]; ring
  congr 2
  rw [show -(2 * x) = ((2 * j + 1 : ℕ) : ℝ) - 2 * n by simp only [x]; ring, ← h2]
  field_simp

/-- **The dependence on the order**: with `a = 1/(2σ²)`, `‖D_{n+1}‖₂ = √(n + m/2)/σ ‖D_n‖₂`, that is
`‖D_n‖₂/‖D_{n−1}‖₂ = √(n − 1 + m/2)/σ`, for `m` even and for `m` odd alike. -/
theorem cliffordL2Norm_gaussDeriv_succ (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (n + 1)) =
      √(n + m / 2) / σ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) := by
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h1 := cliffordL2Norm_gaussDeriv_sq hm hN.le ha (n + 1)
  have h0 := cliffordL2Norm_gaussDeriv_sq hm hN.le ha n
  have hnn1 : 0 ≤ cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (n + 1)) := Real.sqrt_nonneg _
  have hnn0 : 0 ≤ cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < (n : ℝ) + m / 2 := by positivity
  have key : cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (n + 1)) ^ 2 =
      (√(n + m / 2) / σ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hs.le, h1, h0]
    rw [show ((n + 1 : ℕ) : ℝ) + m / 2 = ((n : ℝ) + m / 2) + 1 by push_cast; ring, Real.Gamma_add_one hs.ne',
      show ((n + 1 : ℕ) : ℝ) - m / 2 = ((n : ℝ) - m / 2) + 1 by push_cast; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
    field_simp
  exact (pow_left_inj₀ hnn1 (by positivity) two_ne_zero).1 key

theorem cliffordL2Norm_gaussDeriv_pos (hm : 0 < m) {N : ℝ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < cliffordL2Norm m (cliffordGaussDeriv N a n) := by
  have h := cliffordL2Norm_gaussDeriv_sq hm hN.le ha n
  have hA := sphereMeasure_real_univ_pos hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hΓ : 0 < Real.Gamma ((n : ℝ) + m / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < cliffordL2Norm m (cliffordGaussDeriv N a n) ^ 2 := by rw [h]; positivity
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => by rw [← h0] at h2; simp at h2

/-- **The equal-`L²`-norm value `k_{L²}`, even part of higher order**: for `F = D_{2s} − ikσ^{−1}D_{2s−1}`,
`s ≥ 1` (here `2s = 2t + 2`), the even part `D_{2s}` and the odd part `ikσ^{−1}D_{2s−1}`, `k ≥ 0`, have the
same `L²` norm iff `k = √(n − 1 + m/2)`, `n = 2s`. -/
theorem kL2_even (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (t : ℕ) (k : ℝ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 2)) =
        k * σ⁻¹ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 1)) ↔
      k = √(((2 * t + 2 : ℕ) : ℝ) - 1 + m / 2) := by
  have hpos := cliffordL2Norm_gaussDeriv_pos hm hN (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2)) (2 * t + 1)
  rw [show 2 * t + 2 = (2 * t + 1) + 1 by ring, cliffordL2Norm_gaussDeriv_succ hm hN hσ,
    show ((2 * t + 1 + 1 : ℕ) : ℝ) - 1 + m / 2 = ((2 * t + 1 : ℕ) : ℝ) + m / 2 by push_cast; ring]
  constructor
  · intro h
    have h' := mul_right_cancel₀ hpos.ne' h
    rw [div_eq_mul_inv] at h'
    exact (mul_right_cancel₀ (inv_ne_zero hσ.ne') h').symm
  · intro h; rw [h, div_eq_mul_inv]

/-- **The equal-`L²`-norm value `k_{L²}`, odd part of higher order**: for `F = D_{2s} + ikσD_{2s+1}`, the even
part `D_{2s}` and the odd part `ikσD_{2s+1}`, `k ≥ 0`, have the same `L²` norm iff `k = 1/√(n − 1 + m/2)`,
`n = 2s + 1`. -/
theorem kL2_odd (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (s : ℕ) (k : ℝ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * s)) =
        k * σ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * s + 1)) ↔
      k = 1 / √(((2 * s + 1 : ℕ) : ℝ) - 1 + m / 2) := by
  have hpos := cliffordL2Norm_gaussDeriv_pos hm hN (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2)) (2 * s)
  rw [cliffordL2Norm_gaussDeriv_succ hm hN hσ,
    show ((2 * s + 1 : ℕ) : ℝ) - 1 + m / 2 = ((2 * s : ℕ) : ℝ) + m / 2 by push_cast; ring]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < √(((2 * s : ℕ) : ℝ) + m / 2) := Real.sqrt_pos.2 (by positivity)
  set L := cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * s))
  set q := √(((2 * s : ℕ) : ℝ) + m / 2)
  have e : k * σ * (q / σ * L) = L * (k * q) := by field_simp
  rw [e]
  constructor
  · intro h
    have h1 : L * 1 = L * (k * q) := by rw [mul_one]; exact h
    have h2 := mul_left_cancel₀ hpos.ne' h1
    rw [eq_div_iff hq.ne']; linarith
  · intro h; rw [h]; field_simp

/-- **The dependence on the amplitude**: for the energy normalized Gaussian `N₂ = (1/(πσ²))^{m/4}` and
`a = 1/(2σ²)`, `‖D_n‖₂ = c σ^{−n}`. -/
theorem cliffordL2Norm_gaussDeriv_energy (hm : 0 < m) (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ →
      cliffordL2Norm m (cliffordGaussDeriv ((1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4)) (1 / (2 * σ ^ 2)) n) =
        c * σ⁻¹ ^ n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set C := (sphereMeasure m).real univ * Real.Gamma (n + m / 2) / 2 * π ^ (-(m : ℝ) / 2)
  have hC : 0 ≤ C := by
    have := sphereMeasure_real_univ_pos hm
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + m / 2)
    positivity
  refine ⟨√C, fun σ hσ => ?_⟩
  have h := cliffordL2Norm_gaussDeriv_sq hm (N := (1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4))
    (by positivity) (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2)) n
  have hnn : 0 ≤ cliffordL2Norm m (cliffordGaussDeriv ((1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4)) (1 / (2 * σ ^ 2)) n) :=
    Real.sqrt_nonneg _
  have e1 : ((1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4)) ^ 2 = π ^ (-(m : ℝ) / 2) * σ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg hσ.le]
    congr 2 <;> push_cast <;> ring
  have e2 : (2 * (1 / (2 * σ ^ 2))) ^ ((n : ℝ) - m / 2) = σ ^ ((m : ℝ) - 2 * n) := by
    rw [show 2 * (1 / (2 * σ ^ 2)) = (σ ^ 2)⁻¹ by field_simp, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, ← Real.rpow_neg hσ.le]
    push_cast; ring_nf
  have e3 : σ ^ (-(m : ℝ)) * σ ^ ((m : ℝ) - 2 * n) = (σ⁻¹ ^ n) ^ 2 := by
    rw [← Real.rpow_add hσ, show -(m : ℝ) + ((m : ℝ) - 2 * n) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hσ.le, Real.rpow_natCast]
    ring
  have key : cliffordL2Norm m (cliffordGaussDeriv ((1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4)) (1 / (2 * σ ^ 2)) n) ^ 2 =
      (√C * σ⁻¹ ^ n) ^ 2 := by
    rw [h, mul_pow, Real.sq_sqrt hC, e1, e2, ← e3]
    simp only [C]
    ring
  exact (pow_left_inj₀ hnn (by positivity) two_ne_zero).1 key

/-- **The radial Clifford–Hermite polynomials have real coefficients, degree `n` and the parity of `n`**:
`H_n = ∑ⱼ cⱼ xʲ` with `c_n = 1`, `cⱼ = 0` for `j > n` and for `j ≢ n (mod 2)`. -/
theorem hermiteRadial_degree_parity (N n : ℕ) :
    (hermiteRadial N n).coeff n = 1 ∧ (∀ j, n < j → (hermiteRadial N n).coeff j = 0) ∧
      ∀ j, j % 2 ≠ n % 2 → (hermiteRadial N n).coeff j = 0 := by
  refine ⟨coeff_hermiteRadial_self N n, fun j hj => coeff_hermiteRadial_of_lt N hj, fun j hj => ?_⟩
  simp only [hermiteRadial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right_iff.2 (fun h => by omega), mul_zero]

/-! ### The Parseval formula for `ℂ_m`-valued signals -/

/-- **The Parseval formula for the inner product of `L²(ℝᵐ; H)`**: `∫ ⟪φ, ψ⟫ = ∫ ⟪F φ, F ψ⟫`. -/
theorem integral_inner_unitaryFourier {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ ψ : 𝓢(V, H)) :
    ∫ x, inner ℂ (φ x) (ψ x) = ∫ y, inner ℂ (unitaryFourier V H φ y) (unitaryFourier V H ψ y) := by
  have h := (unitaryFourierL2 V H).inner_map_map (φ.toLp 2) (ψ.toLp 2)
  rw [unitaryFourierL2_toLp, unitaryFourierL2_toLp, L2.inner_def, L2.inner_def] at h
  have e1 : ∫ x, inner ℂ (((φ.toLp 2 : Lp H 2 (volume : Measure V)) : V → H) x)
      (((ψ.toLp 2 : Lp H 2 (volume : Measure V)) : V → H) x) = ∫ x, inner ℂ (φ x) (ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
  have e2 : ∫ x, inner ℂ ((((unitaryFourier V H φ).toLp 2 : Lp H 2 (volume : Measure V)) : V → H) x)
      ((((unitaryFourier V H ψ).toLp 2 : Lp H 2 (volume : Measure V)) : V → H) x) =
      ∫ y, inner ℂ (unitaryFourier V H φ y) (unitaryFourier V H ψ y) := by
    refine integral_congr_ae ?_
    filter_upwards [(unitaryFourier V H φ).coeFn_toLp 2 volume,
      (unitaryFourier V H ψ).coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
  rw [e1, e2] at h
  exact h.symm

/-- `(u†v)_A = ⟪u e_A, v⟫`, `e_A` the basis vector of `ℂ_m`. -/
theorem cliffordCoordMul_dagger_apply (u v : CliffordCoordVec m) (A : Finset (Fin m)) :
    cliffordCoordMul (cliffordDagger m u) v A =
      inner ℂ (cliffordCoordMul u (EuclideanSpace.single A 1)) v := by
  rw [inner_eq_cliffordDagger_mul, cliffordDagger_mul, cliffordCoordMul_assoc,
    ← inner_eq_cliffordDagger_mul, EuclideanSpace.inner_single_left]
  simp

theorem integrable_cliffordDagger_mul_schwartz_m (φ ψ : CliffordSchwartz m) :
    Integrable fun y => cliffordCoordMul (cliffordDagger m (φ y)) (ψ y) := by
  set C := ‖ψ.toBoundedContinuousFunction‖
  refine (φ.integrable.norm.const_mul (2 ^ m * C)).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((cliffordCoordMulL m).continuous₂.comp
      (((cliffordDagger m).continuous.comp φ.continuous).prodMk ψ.continuous)).aestronglyMeasurable
  · refine (norm_cliffordCoordMul_le _ _).trans ?_
    rw [norm_cliffordDagger]
    have hψ : ‖ψ y‖ ≤ C := ψ.toBoundedContinuousFunction.norm_coe_le_norm y
    have := norm_nonneg (φ y)
    have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
    calc 2 ^ m * ‖φ y‖ * ‖ψ y‖ ≤ 2 ^ m * ‖φ y‖ * C := by gcongr
      _ = 2 ^ m * C * ‖φ y‖ := by ring

/-- **The Parseval formula** of [BDeSS06e, §2]: `⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩` for `f, g ∈ 𝓢(ℝᵐ; ℂ_m)`, with the
`ℂ_m`-valued inner product `⟨f, g⟩ = ∫ f†(x) g(x) dV(x)`. -/
theorem integral_dagger_mul_unitaryFourier (f g : CliffordSchwartz m) :
    ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (g x) =
      ∫ y, cliffordCoordMul (cliffordDagger m (unitaryFourier _ _ f y)) (unitaryFourier _ _ g y) := by
  ext A
  have hp := fun (φ ψ : CliffordSchwartz m) => (EuclideanSpace.proj (𝕜 := ℂ) A).integral_comp_comm
    (integrable_cliffordDagger_mul_schwartz_m φ ψ)
  refine ((hp f g).symm.trans ?_).trans (hp (unitaryFourier _ _ f) (unitaryFourier _ _ g))
  show ∫ x, (cliffordCoordMul (cliffordDagger m (f x)) (g x)) A =
    ∫ y, (cliffordCoordMul (cliffordDagger m (unitaryFourier _ _ f y)) (unitaryFourier _ _ g y)) A
  simp only [cliffordCoordMul_dagger_apply]
  set R := cliffordMulRightCCL m (EuclideanSpace.single A 1)
  have hR : ∀ φ : CliffordSchwartz m, ∀ x, cliffordCoordMul (φ x) (EuclideanSpace.single A 1) =
      postcompCLM R φ x := fun φ x => rfl
  simp_rw [hR]
  rw [integral_inner_unitaryFourier, unitaryFourier_postcompCLM]

/-! ### The Clifford–Hermite filters with the transform (2) -/

/-- **The Fourier transform of the Clifford–Hermite filters with the normalization (2)**: for `y = ρξ`,
`|ξ| = 1`, `F[d_n^σ](ρξ) = (iσ)ⁿ/(γ_n 2^{n/2}) ξⁿ ρⁿ e^{−σ²ρ²/4}`, `F = (2π)^{−m/2} ∫ e^{−i⟨x, y⟩}`. -/
theorem unitary_cliffordHermiteFilter_polar (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ = 1) :
    ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) •
        cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) • cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n) := by
  rw [integral_cexp_smul_cliffordHermiteFilter_polar hm hσ n ρ hξ, ← Complex.coe_smul, smul_smul]
  congr 1
  have h : ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) * (2 * π) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; simp
  have h' : ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, h, Complex.ofReal_one]
  linear_combination ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
    ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) * h'

/-- **The Clifford–Hermite filters are polar separable**: their Fourier transform is the product of a function
of `ρ = |y|` (the spatial frequency tuning) and a function of `ξ = y/|y|` (the orientation tuning). -/
theorem cliffordHermiteFilter_polar_separable (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∃ (A : ℝ → ℂ) (B : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m), ∀ ρ : ℝ, ∀ ξ, ‖ξ‖ = 1 →
      ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) •
        cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) = A ρ • B ξ :=
  ⟨fun ρ => (Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
      ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ),
    fun ξ => cliffordC m (ιₘ (WithLp.ofLp ξ) ^ n),
    fun ρ _ hξ => unitary_cliffordHermiteFilter_polar hm hσ n ρ hξ⟩

/-- **The decomposition of the complete signal with the weight outside, as printed** in [BDeSS06e, §3.2], p. 8,
`f(x) = W(x)⁻¹ ∑_j ∑_{p ∈ P} c_j(p) K_j†(x − p)`, is false on every lattice `Tℤᵐ`, `m ≥ 2`: there the weight is
periodic, so it is [BDeSS03]'s (10), refuted by `sin(2πx₁/T) sin(2πx₂/T)`. -/
theorem not_forall_cliffordHermiteExpansion_weight_printed (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ, ∀ x : EuclideanPoint m,
      euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m)) =
        ∑' j, ∑' p : cliffordHermiteLattice (m := m) T, euclideanCliffordCoordinateEquiv m
          ((cliffordHermiteWeight σ (cliffordHermiteLattice T) x)⁻¹ •
            (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - (p : EuclideanPoint m))))) := by
  intro h
  refine not_forall_cliffordHermitePatternExpansion_printed hm hT σ fun L x => ?_
  rw [h L x]
  congr 1; funext j; congr 1; funext p
  rw [cliffordHermitePattern, cliffordHermiteWeight_sub_lattice σ T p.2 x, mul_smul_comm]

end CliffordAnalysis
