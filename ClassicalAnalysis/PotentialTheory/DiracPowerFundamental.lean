/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Connections

/-!
# Complex powers of the Dirac operator and their fundamental solutions

[BDKDE04, §6], [BDKDE06, §7] and [BDeS05, §4.3, Table 1]: on an `m`-dimensional Euclidean space `V`, the
convolution kernel of `∂^μ`,
`z⁺_μ a_μ T*_{−m−μ} − z⁻_μ b_μ U*_{−m−μ}`, `z^±_μ = (1 ± e^{iπμ})/2`,
`a_μ = 2^μΓ((m + μ)/2)/π^{(m−μ)/2}`, `b_μ = 2^μΓ((m + μ + 1)/2)/π^{(m−μ+1)/2}`, read through its
scalar part and its vector components; its Fourier symbol `(2π|ξ|)^μ(z⁺_μ + iz⁻_μ ω)`; the kernels of
`(−Δ)^μ` and `𝓗∂^μ`; and the fundamental solutions of `∂^μ`.

* `diracPowScalar`, `diracPowVector`, `isFunctionDist_fourier_diracPowScalar`,
  `isFunctionDist_fourier_diracPowVector` — the kernel of `∂^μ` and its symbol;
* `temperedConvolve_diracPowScalar`, `temperedConvolve_diracPowVector` — `∂^μ f` through
  `temperedConvolve_eq_fourierInv_of_isFunctionDist` (`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`);
* `fundamental_even`, `fundamental_odd` — `E_{2l}`, `E_{2l+1}` for
  `μ = 1, …, m − 1`;
* `fundamental_complex_scalar`, `fundamental_complex_vector` — `∂^μ E_μ = δ` for `|Re μ| < m`, genuine.
* `integral_newtonKernel_mul_laplacian` — Newton's kernel `−Γ(m/2 − 1)/(4π^{m/2})|y|^{2−m}` is the
  fundamental solution of `Δ`, `m ≥ 3` ([BDeBDeS14b, Remarks 3.1, 4.1] at `m = 3, 4`).
* `ttConv_neg_finrank_sub_add`, `uuConv_neg_finrank_sub_add`, `powConstA_smul_utConv`,
  `powConstB_smul_utConv` — [BDKDE06, §7.3]: `T* ∗ T*`, `U* ∗ U*` and the two mixed terms of
  `∂^μE_μ`.
* `exists_differentiable_zPlus_powConstA_of_odd`, `differentiableAt_zPlus_powConstA` — [Bra24c, §24
  (i)–(ii)]: the coefficients `z⁺_μ a_μ`, `z⁻_μ b_μ` are entire off their removable points for odd
  `m` (by `sin(πs)Γ(s) = π/Γ(1 − s)`), holomorphic off `−m, −m − 1, …` in every dimension.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-! ## The kernel of `∂^μ` -/

/-- `z⁺_μ = (1 + e^{iπμ})/2`. -/
def zPlus (μ : ℂ) : ℂ := (1 + Complex.exp (Complex.I * π * μ)) / 2

/-- `z⁻_μ = (1 − e^{iπμ})/2`. -/
def zMinus (μ : ℂ) : ℂ := (1 - Complex.exp (Complex.I * π * μ)) / 2

variable (V) in
/-- `a_μ = 2^μ Γ((m + μ)/2)/π^{(m−μ)/2}`. -/
def powConstA (μ : ℂ) : ℂ :=
  (2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + μ) / 2) * ((π : ℂ) ^ ((finrank ℝ V - μ) / 2))⁻¹

variable (V) in
/-- `b_μ = 2^μ Γ((m + μ + 1)/2)/π^{(m−μ+1)/2}`. -/
def powConstB (μ : ℂ) : ℂ :=
  (2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + μ + 1) / 2) *
    ((π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2))⁻¹

variable (V) in
/-- **The scalar part of the kernel of `∂^μ`**, `z⁺_μ a_μ T*_{−m−μ}` [BDKDE04, §6]. -/
def diracPowScalar (μ : ℂ) : 𝓢'(V, ℂ) := (zPlus μ * powConstA V μ) • tStar V (-finrank ℝ V - μ)

variable (V) in
/-- **The vector part of the kernel of `∂^μ`**, `−z⁻_μ b_μ U*_{−m−μ}`, in the direction `v`. -/
def diracPowVector (v : V) (μ : ℂ) : 𝓢'(V, ℂ) :=
  (-(zMinus μ * powConstB V μ)) • uStar V v (-finrank ℝ V - μ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `a_μ N(μ) = (2π)^μ`. -/
theorem powConstA_mul_radialNormalizer {μ : ℂ} (h : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0) :
    powConstA V μ * radialNormalizer V μ = (2 : ℂ) ^ μ * (π : ℂ) ^ μ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp := pi_cpow_ne_zero ((finrank ℝ V - μ) / 2)
  have e : (π : ℂ) ^ ((μ + finrank ℝ V) / 2) = (π : ℂ) ^ μ * (π : ℂ) ^ ((finrank ℝ V - μ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [powConstA, radialNormalizer, e, show (μ + (finrank ℝ V : ℂ)) / 2 = (finrank ℝ V + μ) / 2 by
    ring]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `b_μ N(μ + 1) = (2π)^μ`. -/
theorem powConstB_mul_radialNormalizer {μ : ℂ}
    (h : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0) :
    powConstB V μ * radialNormalizer V (μ + 1) = (2 : ℂ) ^ μ * (π : ℂ) ^ μ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp := pi_cpow_ne_zero ((finrank ℝ V - μ + 1) / 2)
  have e : (π : ℂ) ^ ((μ + 1 + finrank ℝ V) / 2) =
      (π : ℂ) ^ μ * (π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2) := by
    rw [← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [powConstB, radialNormalizer, e, show (μ + 1 + (finrank ℝ V : ℂ)) / 2 =
    (finrank ℝ V + μ + 1) / 2 by ring]
  field_simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `(2π)^μ |ξ|^μ = (2π|ξ|)^μ`. -/
theorem two_pi_cpow_mul (μ : ℂ) (ξ : V) :
    (2 : ℂ) ^ μ * (π : ℂ) ^ μ * (‖ξ‖ : ℂ) ^ μ = ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ := by
  rw [show ((2 * π * ‖ξ‖ : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _),
    show ((2 * π : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg (by norm_num) pi_pos.le]
  push_cast; ring

/-- **[BDeS05, Table 1, row 9], the scalar part**: `F[z⁺_μ a_μ T*_{−m−μ}] = z⁺_μ (2π|ξ|)^μ` for
`Re μ > −m`. -/
theorem isFunctionDist_fourier_diracPowScalar {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 (diracPowScalar V μ))
      (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ) := by
  have hG : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)
  rw [diracPowScalar, FourierTransform.fourier_smul, show -(finrank ℝ V : ℂ) - μ =
    -μ - finrank ℝ V by ring, fourier_tStar_neg_sub]
  refine ((isFunctionDist_tStar hμ).smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← two_pi_cpow_mul, ← powConstA_mul_radialNormalizer hG]; ring

/-- **[BDeS05, Table 1, row 9], the vector part**: `F[−z⁻_μ b_μ U*_{−m−μ}] = i z⁻_μ (2π|ξ|)^μ ⟨ω, v⟩`
for `Re μ > −m`. -/
theorem isFunctionDist_fourier_diracPowVector (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 (diracPowVector V v μ))
      (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) := by
  have hG : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)
  rw [diracPowVector, FourierTransform.fourier_smul, show -(finrank ℝ V : ℂ) - μ =
    -μ - finrank ℝ V by ring, fourier_uStar_neg_sub, smul_smul]
  refine ((isFunctionDist_uStar v hμ).smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← two_pi_cpow_mul, ← powConstB_mul_radialNormalizer hG]; ring

/-- **[BDeS05, Table 1, row 9] and [BDKDE04, §6]: the scalar part of `∂^μ f`** is
`𝓕⁻[z⁺_μ (2π|ξ|)^μ 𝓕f]`, `Re μ > −m`. -/
theorem temperedConvolve_diracPowScalar {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
      𝓕⁻ (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y :=
  temperedConvolve_eq_fourierInv_of_isFunctionDist (isFunctionDist_fourier_diracPowScalar hμ) f y

/-- **[BDeS05, Table 1, row 9]: the vector part of `∂^μ f`** is
`𝓕⁻[i z⁻_μ (2π|ξ|)^μ ⟨ω, v⟩ 𝓕f]`, `Re μ > −m`. -/
theorem temperedConvolve_diracPowVector (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowVector V v μ) f y =
      𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_eq_fourierInv_of_isFunctionDist (isFunctionDist_fourier_diracPowVector v hμ) f y

/-- **[BDeS05, Table 1, row 10]: `(−Δ)^μ = c_μ T*_{−m−2μ} ∗`**, `c_μ = 2^{2μ}Γ(m/2 + μ)/π^{m/2−μ}`,
with symbol `(2π|ξ|)^{2μ}`, `Re 2μ > −m`. -/
theorem temperedConvolve_negLaplacianPow {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < (2 * μ).re)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (powConstA V (2 * μ) • tStar V (-finrank ℝ V - 2 * μ)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ (2 * μ) * 𝓕 f ξ) y := by
  refine temperedConvolve_eq_fourierInv_of_isFunctionDist ?_ f y
  have hG : Complex.Gamma ((finrank ℝ V + 2 * μ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.div_re] at hμ ⊢; norm_num at hμ ⊢; linarith)
  rw [FourierTransform.fourier_smul, show -(finrank ℝ V : ℂ) - 2 * μ = -(2 * μ) - finrank ℝ V by
    ring, fourier_tStar_neg_sub]
  refine ((isFunctionDist_tStar hμ).smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← two_pi_cpow_mul, ← powConstA_mul_radialNormalizer hG]; ring

/-! ## Natural powers: `(−Δ)ⁿ T*_s` -/

/-- `T*_{−m} = π^{m/2}/Γ(m/2) δ`, with the complex constants. -/
theorem tStar_neg_finrank_eq :
    tStar V (-(finrank ℝ V : ℂ)) =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (Complex.Gamma ((finrank ℝ V : ℂ) / 2))⁻¹) •
        TemperedDistribution.delta (0 : V) := by
  rw [tStar_neg_finrank]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal, div_eq_mul_inv]
  push_cast; ring_nf

/-- `(−Δ)ⁿ T*_{2n−m} = (4π)ⁿ π^{m/2}/Γ(m/2 − n) δ` when `m/2 − n` is not a pole. -/
theorem negLaplacian_iterate_tStar_eq_delta (n : ℕ) (z : ℂ)
    (hz : z + n = (finrank ℝ V : ℂ) / 2) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] (tStar V (-2 * z)) =
      ((4 * π) ^ n * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (Complex.Gamma z)⁻¹) •
        TemperedDistribution.delta (0 : V) := by
  have hd := finrank_pos_real (V := V)
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  rw [negLaplacian_iterate_tStar, show -2 * z - 2 * (n : ℂ) = -(finrank ℝ V : ℂ) by
    linear_combination -2 * hz, tStar_neg_finrank_eq, smul_smul]
  congr 1
  rw [show -(-2 * z) / 2 = z by ring, pochC_eq_Gamma_mul_inv z n fun k hk => by
    have : ((finrank ℝ V : ℂ) / 2).re = -(k : ℝ) := by rw [← hz, hk]; simp
    simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hz]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `Γ(m/2 − l) ≠ 0` for odd `m`, or for `2l < m`. -/
theorem Gamma_half_finrank_sub_ne_zero {l : ℕ} (h : Odd (finrank ℝ V) ∨ 2 * l < finrank ℝ V) :
    Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) ≠ 0 := by
  rcases h with ⟨j, hj⟩ | hl
  · refine Complex.Gamma_ne_zero fun n hn => ?_
    have := congrArg Complex.re hn
    rw [hj] at this
    simp at this
    have h1 : (2 : ℝ) * ((j : ℝ) - l + n) = -1 := by linarith
    have h2 : (2 : ℤ) * ((j : ℤ) - l + n) = -1 := by exact_mod_cast h1
    omega
  · have hl' : (2 * l : ℝ) < finrank ℝ V := by exact_mod_cast hl
    exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

/-- **`E_{2l} = Γ(m/2 − l)/(2^{2l}π^{m/2+l}) T*_{−m+2l}` is a fundamental solution of `(−Δ)ˡ`**
whenever `Γ(m/2 − l) ≠ 0`: for odd `m` every `l`, for even `m` every `2l < m`. -/
theorem fundamental_even_of_Gamma_ne_zero (l : ℕ)
    (hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) ≠ 0) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l]
        ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
            tStar V (-(finrank ℝ V : ℂ) + 2 * l)) = TemperedDistribution.delta (0 : V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [negLaplacian_iterate_smul, show -(finrank ℝ V : ℂ) + 2 * l =
    -2 * ((finrank ℝ V : ℂ) / 2 - l) by ring,
    negLaplacian_iterate_tStar_eq_delta l _ (by ring), smul_smul]
  convert one_smul ℂ (TemperedDistribution.delta (0 : V)) using 2
  have e : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * π ^ l := by
    rw [Complex.cpow_add _ _ hπ, Complex.cpow_natCast]
  rw [e, pow_mul, mul_pow]
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hG2 : Complex.Gamma (((finrank ℝ V : ℂ) - 2 * l) / 2) ≠ 0 := by
    rwa [show ((finrank ℝ V : ℂ) - 2 * l) / 2 = (finrank ℝ V : ℂ) / 2 - l by ring]
  field_simp
  norm_num

/-- **[BDKDE04, (6.12)], `μ = 2l < m`**: `E_{2l} = Γ(m/2 − l)/(2^{2l}π^{m/2+l}) T*_{−m+2l}` is a
fundamental solution of `∂^{2l} = (−Δ)ˡ`. -/
theorem fundamental_even (l : ℕ) (hl : 2 * l < finrank ℝ V) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l]
        ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
            tStar V (-(finrank ℝ V : ℂ) + 2 * l)) = TemperedDistribution.delta (0 : V) :=
  fundamental_even_of_Gamma_ne_zero l (Gamma_half_finrank_sub_ne_zero (Or.inr hl))

/-- **Newton's kernel is the fundamental solution of `Δ`** in dimension `d ≥ 3`:
`Δ(−Γ(d/2 − 1)/(4π^{d/2}) |y|^{2−d}) = δ`, i.e. `∫ −Γ(d/2 − 1)/(4π^{d/2}) |y|^{2−d} Δφ = φ(0)`. -/
theorem integral_newtonKernel_mul_laplacian (hd : 2 < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    ∫ y, (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - 1) / (4 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2))) *
      (‖y‖ : ℂ) ^ (2 - (finrank ℝ V : ℂ))) * (Δ φ) y = φ 0 := by
  have h := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (fundamental_even (V := V) 1 (by omega))
  simp only [Function.iterate_one, TemperedDistribution.delta_apply] at h
  have hs : -(finrank ℝ V : ℝ) < (-(finrank ℝ V : ℂ) + 2 * (1 : ℕ)).re := by simp
  rw [show (-Δ ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - (1 : ℕ)) * ((2 : ℂ) ^ (2 * 1) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + (1 : ℕ)))⁻¹) • tStar V (-(finrank ℝ V : ℂ) + 2 * (1 : ℕ))))
      φ = _ from negLaplacian_iterate_apply 1 _ φ] at h
  simp only [Function.iterate_one, smul_apply, smul_eq_mul, tStar_apply_of_lt hs,
    radialPowerFunctional_apply hs] at h
  have hN : radialNormalizer V (-(finrank ℝ V : ℂ) + 2 * (1 : ℕ)) = π := by
    rw [radialNormalizer, show (-(finrank ℝ V : ℂ) + 2 * (1 : ℕ) + finrank ℝ V) / 2 = 1 by
      push_cast; ring, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2 - 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; have : (2 : ℝ) < finrank ℝ V := by exact_mod_cast hd
                                        linarith)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have e : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + (1 : ℕ)) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * π := by
    rw [Complex.cpow_add _ _ hπ]; simp
  simp only [neg_apply, mul_neg, MeasureTheory.integral_neg, hN, e] at h
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul, ← h,
    show -(finrank ℝ V : ℂ) + 2 * ((1 : ℕ) : ℂ) = 2 - finrank ℝ V by push_cast; ring]
  push_cast
  field_simp
  ring

omit [Nontrivial V] in
/-- **Newton's kernel of `ℝ³`**: `Δ(−1/(4π|y|)) = δ`. -/
theorem integral_newtonKernel_three_mul_laplacian (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ∫ y, (-(1 / (4 * π)) * (1 / ‖y‖) : ℂ) * (Δ φ) y = φ 0 := by
  have h := integral_newtonKernel_mul_laplacian (V := EuclideanSpace ℝ (Fin 3)) (by simp) φ
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]
  congr 1
  funext y
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp := pi_cpow_ne_zero (1 / 2 : ℂ)
  rw [show ((3 : ℕ) : ℂ) / 2 - 1 = 1 / 2 by norm_num, Complex.Gamma_one_half_eq,
    show ((3 : ℕ) : ℂ) / 2 = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hπ, Complex.cpow_one,
    show (2 : ℂ) - ((3 : ℕ) : ℂ) = -1 by norm_num, Complex.cpow_neg_one]
  field_simp

omit [Nontrivial V] in
/-- **Newton's kernel of `ℝ⁴`**: `Δ(−1/(4π²|y|²)) = δ`. -/
theorem integral_newtonKernel_four_mul_laplacian (φ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    ∫ y, (-(1 / (4 * π ^ 2)) * (1 / ‖y‖ ^ 2) : ℂ) * (Δ φ) y = φ 0 := by
  have h := integral_newtonKernel_mul_laplacian (V := EuclideanSpace ℝ (Fin 4)) (by simp) φ
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]
  congr 1
  funext y
  rw [show ((4 : ℕ) : ℂ) / 2 - 1 = 1 by norm_num, Complex.Gamma_one,
    show ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    show (2 : ℂ) - ((4 : ℕ) : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
    Complex.cpow_natCast]
  field_simp

/-- **[BDKDE04, (6.13)]**: `E_{2l+1} = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1}) U*_{−m+2l+1}` is a
fundamental solution of `∂^{2l+1}` whenever `Γ(m/2 − l) ≠ 0` (for odd `m` every `l`, for even `m` every
`2l < m`): the scalar part `(−Δ)ˡ(−∑ᵢ ∂_{bᵢ}E_{bᵢ}) = δ`, and the bivector part `∂_u E_v − ∂_v E_u`
vanishes. -/
theorem fundamental_odd_of_Gamma_ne_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (l : ℕ) (hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) ≠ 0) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
            uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))) =
        TemperedDistribution.delta (0 : V) ∧
      ∀ u v : V, ∂_{u} (uStar V v (-(finrank ℝ V : ℂ) + 2 * l + 1)) =
        ∂_{v} (uStar V u (-(finrank ℝ V : ℂ) + 2 * l + 1)) := by
  refine ⟨?_, fun u v => lineDerivOp_uStar_comm u v _⟩
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp_rw [LineDeriv.lineDerivOp_smul]
  rw [← Finset.smul_sum, sum_lineDerivOp_uStar, smul_smul, ← neg_smul,
    show -(finrank ℝ V : ℂ) + 2 * l + 1 - 1 = -(finrank ℝ V : ℂ) + 2 * l by ring]
  convert fundamental_even_of_Gamma_ne_zero (V := V) l hG using 3
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2 + l)
  rw [show (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l) * π by
    rw [Complex.cpow_add _ _ hπ, Complex.cpow_one], pow_succ]
  field_simp

/-- **[BDKDE04, (6.13)], `μ = 2l + 1 < m`**: `E_{2l+1} = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1})
U*_{−m+2l+1}` is a fundamental solution of `∂^{2l+1}`: the scalar part
`(−Δ)ˡ(−∑ᵢ ∂_{bᵢ}E_{bᵢ}) = δ`, and the bivector part `∂_u E_v − ∂_v E_u` vanishes. -/
theorem fundamental_odd {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (l : ℕ)
    (hl : 2 * l + 1 < finrank ℝ V) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
            uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))) =
        TemperedDistribution.delta (0 : V) ∧
      ∀ u v : V, ∂_{u} (uStar V v (-(finrank ℝ V : ℂ) + 2 * l + 1)) =
        ∂_{v} (uStar V u (-(finrank ℝ V : ℂ) + 2 * l + 1)) :=
  fundamental_odd_of_Gamma_ne_zero b l (Gamma_half_finrank_sub_ne_zero (Or.inr (by omega)))

/-! ## Odd dimension, `μ = m + k`: [BDKDE04, §6.2] -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem Gamma_half_sub_nat_ne_zero (k : ℕ) : Complex.Gamma (1 / 2 - k) ≠ 0 :=
  Complex.Gamma_ne_zero fun n hn => by
    have := congrArg Complex.re hn
    simp at this
    have h1 : (2 : ℝ) * (n - k) = -1 := by linarith
    have h2 : (2 : ℤ) * ((n : ℤ) - k) = -1 := by exact_mod_cast h1
    omega

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem Gamma_neg_half_sub_nat_ne_zero (k : ℕ) : Complex.Gamma (-1 / 2 - k) ≠ 0 := by
  have := Gamma_half_sub_nat_ne_zero (k + 1)
  rwa [show (1 : ℂ) / 2 - ((k + 1 : ℕ) : ℂ) = -1 / 2 - k by push_cast; ring] at this

/-- **[BDKDE04, (6.14)], odd `m = 2j + 1`**: `E_{m+2k} = −Γ(1/2 − k)/(2^{m+2k}π^{1/2+m+k}) U*_{2k}` is a
fundamental solution of `∂^{m+2k}`: `(−Δ)^{j+k}(−∑ᵢ ∂_{bᵢ}E_{bᵢ}) = δ` (the bivector part vanishes,
`lineDerivOp_uStar_comm`). -/
theorem fundamental_odd_dim_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma (1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹)) • uStar V (b i) (2 * k))) =
      TemperedDistribution.delta (0 : V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG := Gamma_half_sub_nat_ne_zero k
  simp_rw [LineDeriv.lineDerivOp_smul]
  rw [← Finset.smul_sum, sum_lineDerivOp_uStar, smul_smul, ← neg_smul, negLaplacian_iterate_smul,
    show (2 * k : ℂ) - 1 = -2 * (1 / 2 - k) by ring,
    negLaplacian_iterate_tStar_eq_delta (j + k) _ (by rw [hm]; push_cast; ring), smul_smul]
  convert one_smul ℂ (TemperedDistribution.delta (0 : V)) using 2
  have e : (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k) =
      π * π ^ (j + k) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [show (π : ℂ) * π ^ (j + k) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) =
      (π : ℂ) ^ ((1 : ℂ) + ((j + k : ℕ) : ℂ) + (finrank ℝ V : ℂ) / 2) by
        rw [Complex.cpow_add _ _ hπ, Complex.cpow_add _ _ hπ, Complex.cpow_one,
          Complex.cpow_natCast]]
    congr 1; rw [hm]; push_cast; ring
  have e2 : (2 : ℂ) ^ (finrank ℝ V + 2 * k) = 2 * 4 ^ (j + k) := by
    rw [hm, show 2 * j + 1 + 2 * k = 2 * (j + k) + 1 by ring, pow_succ, pow_mul]; norm_num; ring
  rw [e, e2]
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hG' : Complex.Gamma ((1 - 2 * (k : ℂ)) / 2) ≠ 0 := by
    rwa [show (1 - 2 * (k : ℂ)) / 2 = 1 / 2 - k by ring]
  field_simp
  ring

/-- **[BDKDE04, (6.15)], odd `m = 2j + 1`**: `E_{m+2k+1} = Γ(−1/2 − k)/(2^{m+2k+1}π^{1/2+m+k})
T*_{2k+1}` is a fundamental solution of `∂^{m+2k+1} = (−Δ)^{j+k+1}`. -/
theorem fundamental_odd_dim_tStar {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k + 1]
        ((Complex.Gamma (-1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k + 1) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹) • tStar V (2 * k + 1)) =
      TemperedDistribution.delta (0 : V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG := Gamma_neg_half_sub_nat_ne_zero k
  rw [negLaplacian_iterate_smul, show (2 * k + 1 : ℂ) = -2 * (-1 / 2 - k) by ring,
    negLaplacian_iterate_tStar_eq_delta (j + k + 1) _ (by rw [hm]; push_cast; ring), smul_smul]
  convert one_smul ℂ (TemperedDistribution.delta (0 : V)) using 2
  have e : (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k) =
      π ^ (j + k + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hπ]
    congr 1; rw [hm]; push_cast; ring
  have e2 : (2 : ℂ) ^ (finrank ℝ V + 2 * k + 1) = 4 ^ (j + k + 1) := by
    rw [hm, show 2 * j + 1 + 2 * k + 1 = 2 * (j + k + 1) by ring, pow_mul]; norm_num
  rw [e, e2]
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hG' : Complex.Gamma ((-1 - 2 * (k : ℂ)) / 2) ≠ 0 := by
    rwa [show (-1 - 2 * (k : ℂ)) / 2 = -1 / 2 - k by ring]
  field_simp
  ring

/-- **[BDKDE04, §6.2], odd `m = 2j + 1`**: `T*_{−2m−2k−1} ∗ T*_{2k+1} =
π^m/(Γ(m + k + 1/2)Γ(−k − 1/2)) δ`, a genuine convolution. -/
theorem isTemperedConvolution_tStar_odd_dim {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolution (tStar V (-2 * finrank ℝ V - 2 * k - 1)) (tStar V (2 * k + 1))
      (((π : ℂ) ^ (finrank ℝ V : ℂ) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k - 1 / 2))⁻¹) • TemperedDistribution.delta (0 : V)) := by
  have H := isTemperedConvolution_tStar_neg_sub_two_mul (V := V) (j + k + 1) (2 * k + 1)
  rw [show -(finrank ℝ V : ℂ) - 2 * ((j + k + 1 : ℕ) : ℂ) = -2 * finrank ℝ V - 2 * k - 1 by
      rw [hm]; push_cast; ring,
    show (2 * k + 1 : ℂ) - 2 * ((j + k + 1 : ℕ) : ℂ) = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring,
    tStar_neg_finrank_eq, smul_smul] at H
  convert H using 2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG := Gamma_neg_half_sub_nat_ne_zero k
  have hd := finrank_pos_real (V := V)
  have hGd : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  rw [pochConst, pochC_eq_Gamma_mul_inv _ _ fun n hn => by
      have := congrArg Complex.re hn; push_cast at this; simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
    show -(2 * (k : ℂ) + 1) / 2 + ((j + k + 1 : ℕ) : ℂ) = (finrank ℝ V : ℂ) / 2 by
      rw [hm]; push_cast; ring,
    show (finrank ℝ V : ℂ) / 2 + ((j + k + 1 : ℕ) : ℂ) = finrank ℝ V + k + 1 / 2 by
      rw [hm]; push_cast; ring,
    show -(2 * (k : ℂ) + 1) / 2 = -k - 1 / 2 by ring,
    show (π : ℂ) ^ (finrank ℝ V : ℂ) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) by rw [← Complex.cpow_add _ _ hπ]; ring_nf]
  rw [show (-(k : ℂ) - 1 / 2) = -1 / 2 - k by ring] at *
  field_simp

/-- **[BDKDE04, §6.2], odd `m = 2j + 1`**: `U*_{−2m−2k} ∗ U*_{2k} =
π^{m+1}/(Γ(m + k + 1/2)Γ(−k + 1/2)) δ`, the scalar part `−∑ᵢ U*_{−2m−2k,bᵢ} ∗ U*_{2k,bᵢ}`, a genuine
convolution. -/
theorem isTemperedConvolutionSum_uStar_odd_dim {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-2 * finrank ℝ V - 2 * k))
      (fun i => uStar V (b i) (2 * k))
      ((-((π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k + 1 / 2))⁻¹)) • TemperedDistribution.delta (0 : V)) := by
  have H := isTemperedConvolutionSum_uStar_neg_sub_two_mul_sub_one (V := V) b (j + k) (2 * k)
  rw [show -(finrank ℝ V : ℂ) - 2 * ((j + k : ℕ) : ℂ) - 1 = -2 * finrank ℝ V - 2 * k by
      rw [hm]; push_cast; ring,
    show (2 * k : ℂ) - 2 * ((j + k : ℕ) : ℂ) - 1 = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring,
    tStar_neg_finrank_eq, smul_smul] at H
  convert H using 2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG := Gamma_half_sub_nat_ne_zero k
  have hGd : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  rw [pochConstUU, pochC_eq_Gamma_mul_inv _ _ fun n hn => by
      have := congrArg Complex.re hn; push_cast at this; simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
    show (1 - 2 * (k : ℂ)) / 2 + ((j + k : ℕ) : ℂ) = (finrank ℝ V : ℂ) / 2 by
      rw [hm]; push_cast; ring,
    show (finrank ℝ V : ℂ) / 2 + ((j + k : ℕ) : ℂ) + 1 = finrank ℝ V + k + 1 / 2 by
      rw [hm]; push_cast; ring,
    show (1 - 2 * (k : ℂ)) / 2 = 1 / 2 - k by ring,
    show (π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) by rw [← Complex.cpow_add _ _ hπ]; ring_nf]
  rw [show (-(k : ℂ) + 1 / 2) = 1 / 2 - k by ring]
  field_simp

/-! ## Non-natural powers: [BDKDE04, §6.3] -/

variable (V) in
/-- `C_T(m, μ) = (e^{−iπμ} + 1)/2 Γ((m − μ)/2)/(2^μπ^{(m+μ)/2})`. -/
def fundConstT (μ : ℂ) : ℂ :=
  (Complex.exp (-(Complex.I * π * μ)) + 1) / 2 * Complex.Gamma ((finrank ℝ V - μ) / 2) *
    ((2 : ℂ) ^ μ * (π : ℂ) ^ ((finrank ℝ V + μ) / 2))⁻¹

variable (V) in
/-- `C_U(m, μ) = (e^{−iπμ} − 1)/2 Γ((m − μ + 1)/2)/(2^μπ^{(m+μ+1)/2})`. -/
def fundConstU (μ : ℂ) : ℂ :=
  (Complex.exp (-(Complex.I * π * μ)) - 1) / 2 * Complex.Gamma ((finrank ℝ V - μ + 1) / 2) *
    ((2 : ℂ) ^ μ * (π : ℂ) ^ ((finrank ℝ V + μ + 1) / 2))⁻¹

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem exp_mul_exp_neg_I_pi (μ : ℂ) :
    Complex.exp (Complex.I * π * μ) * Complex.exp (-(Complex.I * π * μ)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `a_μ C_T c_m(−m − μ, −m + μ) = (e^{−iπμ} + 1)/2 Γ(m/2)/π^{m/2}`. -/
theorem powConstA_fundConstT {μ : ℂ} (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0) :
    powConstA V μ * fundConstT V μ *
        convConst V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      (Complex.exp (-(Complex.I * π * μ)) + 1) / 2 *
        (Complex.Gamma ((finrank ℝ V : ℂ) / 2) * ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2))⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 := two_cpow_ne_zero μ
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ) / 2) * (π : ℂ) ^ ((finrank ℝ V + μ) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V - μ) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V + μ) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  rw [powConstA, fundConstT, convConst, show -(-(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) +
      finrank ℝ V) / 2 = (finrank ℝ V : ℂ) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ) / 2 = (finrank ℝ V - μ) / 2 by ring]
  set E := Complex.exp (-(Complex.I * π * μ))
  field_simp
  first
  | linear_combination (E + 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2) * hp
  | linear_combination (-((E + 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2))) * hp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `b_μ C_U K_{UU}(−m − μ, −m + μ) = (e^{−iπμ} − 1)/2 Γ(m/2)/π^{m/2}`. -/
theorem powConstB_fundConstU {μ : ℂ} (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    powConstB V μ * fundConstU V μ *
        convConstUU V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      (Complex.exp (-(Complex.I * π * μ)) - 1) / 2 *
        (Complex.Gamma ((finrank ℝ V : ℂ) / 2) * ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2))⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 := two_cpow_ne_zero μ
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2) * (π : ℂ) ^ ((finrank ℝ V + μ + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V - μ + 1) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V + μ + 1) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  rw [powConstB, fundConstU, convConstUU, show -(-(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) +
      finrank ℝ V) / 2 = (finrank ℝ V : ℂ) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) - μ)) / 2 = (finrank ℝ V + μ + 1) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) + μ)) / 2 = (finrank ℝ V - μ + 1) / 2 by ring]
  set E := Complex.exp (-(Complex.I * π * μ))
  set P := (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1)
  field_simp
  first
  | linear_combination (E - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2) * hp
  | linear_combination (-((E - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2))) * hp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `a_μ C_U c_m(−m + μ − 1, −m − μ) = (e^{−iπμ} − 1)/2 Γ((m + 1)/2)/π^{(m+1)/2}`. -/
theorem powConstA_fundConstU {μ : ℂ} (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    powConstA V μ * fundConstU V μ *
        convConst V (-finrank ℝ V + μ - 1) (-finrank ℝ V - μ) =
      (Complex.exp (-(Complex.I * π * μ)) - 1) / 2 * (Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) *
        ((π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2))⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 := two_cpow_ne_zero μ
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ) / 2) * (π : ℂ) ^ ((finrank ℝ V + μ + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V - μ) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V + μ + 1) / 2)
  have := pi_cpow_ne_zero (((finrank ℝ V : ℂ) + 1) / 2)
  rw [powConstA, fundConstU, convConst, show -(-(finrank ℝ V : ℂ) + μ - 1 + (-finrank ℝ V - μ) +
      finrank ℝ V) / 2 = ((finrank ℝ V : ℂ) + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ - 1) / 2 = (finrank ℝ V - μ + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring]
  set E := Complex.exp (-(Complex.I * π * μ))
  field_simp
  first
  | linear_combination (E - 1) * Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) * hp
  | linear_combination (-((E - 1) * Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2))) * hp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `b_μ C_T c_m(−m − μ − 1, −m + μ) = (e^{−iπμ} + 1)/2 Γ((m + 1)/2)/π^{(m+1)/2}`. -/
theorem powConstB_fundConstT {μ : ℂ} (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0) :
    powConstB V μ * fundConstT V μ *
        convConst V (-finrank ℝ V - μ - 1) (-finrank ℝ V + μ) =
      (Complex.exp (-(Complex.I * π * μ)) + 1) / 2 * (Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) *
        ((π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2))⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 := two_cpow_ne_zero μ
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2) * (π : ℂ) ^ ((finrank ℝ V + μ) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V - μ + 1) / 2)
  have := pi_cpow_ne_zero ((finrank ℝ V + μ) / 2)
  have := pi_cpow_ne_zero (((finrank ℝ V : ℂ) + 1) / 2)
  rw [powConstB, fundConstT, convConst, show -(-(finrank ℝ V : ℂ) - μ - 1 + (-finrank ℝ V + μ) +
      finrank ℝ V) / 2 = ((finrank ℝ V : ℂ) + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ - 1) / 2 = (finrank ℝ V + μ + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ) / 2 = (finrank ℝ V - μ) / 2 by ring]
  set E := Complex.exp (-(Complex.I * π * μ))
  field_simp
  first
  | linear_combination (E + 1) * Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) * hp
  | linear_combination (-((E + 1) * Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2))) * hp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDKDE04, (6.21)], the condition**: `C_T/C_U = π^{1/2}(1 + e^{iπμ})/(1 − e^{iπμ})
Γ((m − μ)/2)/Γ((m − μ + 1)/2)`, as `C_T (1 − e^{iπμ}) Γ((m − μ + 1)/2) =
C_U π^{1/2}(1 + e^{iπμ}) Γ((m − μ)/2)`. -/
theorem fundConstT_fundConstU_condition (μ : ℂ) :
    fundConstT V μ * (1 - Complex.exp (Complex.I * π * μ)) *
        Complex.Gamma ((finrank ℝ V - μ + 1) / 2) =
      fundConstU V μ * ((π : ℂ) ^ (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * π * μ))) *
        Complex.Gamma ((finrank ℝ V - μ) / 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have he := exp_mul_exp_neg_I_pi μ
  have hp : (π : ℂ) ^ ((finrank ℝ V + μ + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V + μ) / 2) * (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V + μ) / 2)
  have := pi_cpow_ne_zero (1 / 2 : ℂ)
  have h2 := two_cpow_ne_zero μ
  rw [fundConstT, fundConstU, hp]
  set E := Complex.exp (-(Complex.I * π * μ))
  set F := Complex.exp (Complex.I * π * μ)
  set GA := Complex.Gamma ((finrank ℝ V - μ) / 2)
  set GB := Complex.Gamma ((finrank ℝ V - μ + 1) / 2)
  set q := (π : ℂ) ^ (1 / 2 : ℂ)
  field_simp
  linear_combination (-2 * GA * GB) * he

/-- **[BDKDE04, §6.3], formally, the scalar part**: `z⁺_μ a_μ C_T T*_{−m−μ} ∗ T*_{−m+μ} −
z⁻_μ b_μ C_U U*_{−m−μ} ∗ U*_{−m+μ} = δ` with the convolutions of Definitions 4.6 and 4.9, whenever
`Γ((m ± μ)/2)`, `Γ((m ± μ + 1)/2)` are finite and nonzero. -/
theorem fundamental_complex_formal_scalar {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstT V μ) •
        ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
      (zMinus μ * powConstB V μ * fundConstU V μ) •
        uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) := by
  have hGd : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hpd := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  rw [ttConv, uuConv, show -(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V =
    -finrank ℝ V by ring, tStar_neg_finrank_eq, smul_smul, smul_smul, smul_smul, smul_smul,
    ← sub_smul]
  convert one_smul ℂ (TemperedDistribution.delta (0 : V)) using 2
  have k1 := powConstA_fundConstT (V := V) hA hA'
  have k2 := powConstB_fundConstU (V := V) hB hB'
  have he := exp_mul_exp_neg_I_pi μ
  rw [zPlus, zMinus]
  set E := Complex.exp (-(Complex.I * π * μ))
  set F := Complex.exp (Complex.I * π * μ)
  set P := (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2)
  set G := Complex.Gamma ((finrank ℝ V : ℂ) / 2)
  calc _ = (1 + F) / 2 * (powConstA V μ * fundConstT V μ *
          convConst V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) * (P * G⁻¹) -
        (1 - F) / 2 * (powConstB V μ * fundConstU V μ *
          convConstUU V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) * (P * G⁻¹) := by ring
    _ = 1 := by
      rw [k1, k2]
      field_simp
      linear_combination 2 * he

omit [Nontrivial V] in
/-- **[BDKDE04, §6.3], formally, the vector part**: the mixed terms cancel,
`z⁺_μ a_μ C_U T*_{−m−μ} ∗ U*_{−m+μ} − z⁻_μ b_μ C_T U*_{−m−μ} ∗ T*_{−m+μ} = 0`, in the direction `v`, by
the condition (6.21). -/
theorem fundamental_complex_formal_vector (v : V) {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstU V μ) •
        utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) -
      (zMinus μ * powConstB V μ * fundConstT V μ) •
        utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 := by
  rw [utConv, utConv, show -(finrank ℝ V : ℂ) + μ + (-finrank ℝ V - μ) + finrank ℝ V =
    -finrank ℝ V by ring, show -(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V =
    -finrank ℝ V by ring, smul_smul, smul_smul, ← sub_smul]
  convert zero_smul ℂ (uStar V v (-finrank ℝ V)) using 2
  have k3 := powConstA_fundConstU (V := V) hA hB'
  have k4 := powConstB_fundConstT (V := V) hB hA'
  have he := exp_mul_exp_neg_I_pi μ
  rw [zPlus, zMinus]
  set E := Complex.exp (-(Complex.I * π * μ))
  set F := Complex.exp (Complex.I * π * μ)
  calc _ = (1 + F) / 2 * (powConstA V μ * fundConstU V μ *
          convConst V (-finrank ℝ V + μ - 1) (-finrank ℝ V - μ)) -
        (1 - F) / 2 * (powConstB V μ * fundConstT V μ *
          convConst V (-finrank ℝ V - μ - 1) (-finrank ℝ V + μ)) := by ring
    _ = 0 := by
      rw [k3, k4]
      linear_combination (Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) *
        ((π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2))⁻¹ / 2) * he

/-- **[BDKDE04, §6.3]: for `|Re μ| < m` the fundamental solution `E_μ = C_T T*_{−m+μ} +
C_U U*_{−m+μ}` of `∂^μ`, the scalar part**: the four convolutions are genuine and
`(z⁺_μ a_μ T*_{−m−μ}) ∗ (C_T T*_{−m+μ}) − ∑ᵢ (−z⁻_μ b_μ U*_{−m−μ})ᵢ ∗ (C_U U*_{−m+μ})ᵢ = δ`. -/
theorem fundamental_complex_scalar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (h1 : -(finrank ℝ V : ℝ) < μ.re) (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      IsTemperedConvolutionSum (fun i => diracPowVector V (b i) μ)
        (fun i => fundConstU V μ • uStar V (b i) (-finrank ℝ V + μ))
        ((zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
        (zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) := by
  have hd := finrank_pos_real (V := V)
  have hre1 : (-(finrank ℝ V : ℂ) - μ).re < 0 := by simp; linarith
  have hre2 : (-(finrank ℝ V : ℂ) + μ).re < 0 := by simp; linarith
  have hre3 : (-(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ)).re < -(finrank ℝ V : ℝ) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith
  refine ⟨?_, ?_, fundamental_complex_formal_scalar (Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))⟩
  · have H := ((isTemperedConvolution_tStar_tStar (V := V) hre1 hre2 hre3).smul_left
      (zPlus μ * powConstA V μ)).smul_right (fundConstT V μ)
    rw [smul_smul, smul_smul] at H
    unfold diracPowScalar ttConv
    rw [smul_smul]
    convert H using 2; ring
  · have H := ((isTemperedConvolutionSum_uStar_uStar (V := V) b hre1 hre2 hre3).smul_left
      (-(zMinus μ * powConstB V μ))).smul_right (fundConstU V μ)
    rw [smul_smul, smul_smul] at H
    unfold diracPowVector uuConv
    rw [smul_smul]
    convert H using 2; ring

/-- **[BDKDE04, §6.3]: for `|Re μ| < m`, the vector part of `∂^μ E_μ`**: the mixed convolutions
are genuine and cancel, in the direction `v`. -/
theorem fundamental_complex_vector (v : V) {μ : ℂ} (h1 : -(finrank ℝ V : ℝ) < μ.re)
    (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstU V μ • uStar V v (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ)) ∧
      IsTemperedConvolution (diracPowVector V v μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) +
        (-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 := by
  have hd := finrank_pos_real (V := V)
  have hre1 : (-(finrank ℝ V : ℂ) - μ).re < 0 := by simp; linarith
  have hre2 : (-(finrank ℝ V : ℂ) + μ).re < 0 := by simp; linarith
  have hf := fundamental_complex_formal_vector (μ := μ) v
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  rw [sub_eq_add_neg, show ∀ (c : ℂ) (T : 𝓢'(V, ℂ)), -(c • T) = (-c) • T from
    fun c T => (neg_smul c T).symm] at hf
  refine ⟨?_, ?_, hf⟩
  · have H := (((isTemperedConvolution_uStar_tStar (V := V) v hre2 hre1 (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith)).symm
      ).smul_left (zPlus μ * powConstA V μ)).smul_right (fundConstU V μ)
    rw [smul_smul, smul_smul] at H
    unfold diracPowScalar utConv
    rw [smul_smul]
    convert H using 2; ring
  · have H := ((isTemperedConvolution_uStar_tStar (V := V) v hre1 hre2 (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith)).smul_left (-(zMinus μ * powConstB V μ))).smul_right (fundConstT V μ)
    rw [smul_smul, smul_smul] at H
    unfold diracPowVector utConv
    rw [smul_smul]
    convert H using 2; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem exp_neg_I_pi_two_mul (l : ℕ) : Complex.exp (-(Complex.I * π * (2 * l : ℂ))) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨-l, by push_cast; ring⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem exp_neg_I_pi_two_mul_add_one (l : ℕ) :
    Complex.exp (-(Complex.I * π * (2 * l + 1 : ℂ))) = -1 := by
  rw [show -(Complex.I * π * (2 * l + 1 : ℂ)) = -(Complex.I * π * (2 * l : ℂ)) + -(π * Complex.I) by
    ring, Complex.exp_add, exp_neg_I_pi_two_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDKDE04, §6.3]: the natural powers are included**, `μ = 2l`: `C_T = Γ(m/2 − l)/(2^{2l}π^{m/2+l})`,
`C_U = 0`, the fundamental solution (6.12). -/
theorem fundConst_two_mul (l : ℕ) :
    fundConstT V (2 * l) = Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹ ∧
      fundConstU V (2 * l) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fundConstT, exp_neg_I_pi_two_mul, show (2 : ℂ) ^ (2 * (l : ℂ)) = 2 ^ (2 * l) by
      rw [← Complex.cpow_natCast]; push_cast; ring_nf]
    ring_nf
  · rw [fundConstU, exp_neg_I_pi_two_mul]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDKDE04, §6.3]: the natural powers are included**, `μ = 2l + 1`: `C_T = 0`,
`C_U = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1})`, the fundamental solution (6.13). -/
theorem fundConst_two_mul_add_one (l : ℕ) :
    fundConstT V (2 * l + 1) = 0 ∧
      fundConstU V (2 * l + 1) = -(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹) := by
  refine ⟨?_, ?_⟩
  · rw [fundConstT, exp_neg_I_pi_two_mul_add_one]; ring
  · rw [fundConstU, exp_neg_I_pi_two_mul_add_one, show (2 : ℂ) ^ (2 * (l : ℂ) + 1) = 2 ^ (2 * l + 1)
      by rw [← Complex.cpow_natCast]; push_cast; ring_nf]
    ring_nf

/-! ## The Hilbert–Dirac kernels of complex order: [BDeS05, §4.3] -/

/-- **[BDeS05, §4.3], from [BDKDE04]**: `T*_{−m−μ} ∗ U*_{−m} = U*_{−m} ∗ T*_{−m−μ} =
π^{m/2}Γ((m + μ + 1)/2)/(Γ((m + 1)/2)Γ((m + μ)/2)) U*_{−m−μ}`, in the direction `v`, genuine for
`Re μ > −m`. -/
theorem isTemperedConvolution_uStar_neg_finrank_tStar {μ : ℂ} (v : V)
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (uStar V v (-finrank ℝ V)) (tStar V (-finrank ℝ V - μ))
      (((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma ((finrank ℝ V + μ + 1) / 2) *
        (Complex.Gamma ((finrank ℝ V + 1) / 2))⁻¹ * (Complex.Gamma ((finrank ℝ V + μ) / 2))⁻¹) •
          uStar V v (-finrank ℝ V - μ)) := by
  have hd := finrank_pos_real (V := V)
  have H := isTemperedConvolution_uStar_tStar (V := V) v (α := -finrank ℝ V)
    (β := -finrank ℝ V - μ) (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)
    (by simp; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith)
  convert H using 2
  · rw [convConst, show -(-(finrank ℝ V : ℂ) - 1 + (-finrank ℝ V - μ) + finrank ℝ V) / 2 =
      (finrank ℝ V + μ + 1) / 2 by ring, show -(-(finrank ℝ V : ℂ) - 1) / 2 = (finrank ℝ V + 1) / 2
      by ring, show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring]
  · ring_nf

/-- **[BDeS05, §4.3], from [BDKDE04]**: `U*_{−m} ∗ U*_{−m−μ} = U*_{−m−μ} ∗ U*_{−m} =
π^{m/2+1}Γ((m + μ)/2)/(Γ((m + 1)/2)Γ((m + μ + 1)/2)) T*_{−m−μ}`, the scalar part
`−∑ᵢ U*_{−m,bᵢ} ∗ U*_{−m−μ,bᵢ}`, genuine for `Re μ > −m`. -/
theorem isTemperedConvolutionSum_uStar_neg_finrank_uStar {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-finrank ℝ V))
      (fun i => uStar V (b i) (-finrank ℝ V - μ))
      ((-((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * Complex.Gamma ((finrank ℝ V + μ) / 2) *
        (Complex.Gamma ((finrank ℝ V + 1) / 2))⁻¹ *
          (Complex.Gamma ((finrank ℝ V + μ + 1) / 2))⁻¹)) • tStar V (-finrank ℝ V - μ)) := by
  have hd := finrank_pos_real (V := V)
  have H := isTemperedConvolutionSum_uStar_uStar (V := V) b (α := -finrank ℝ V)
    (β := -finrank ℝ V - μ) (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)
    (by simp; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith)
  convert H using 3
  · rw [convConstUU, show -(-(finrank ℝ V : ℂ) + (-finrank ℝ V - μ) + finrank ℝ V) / 2 =
      (finrank ℝ V + μ) / 2 by ring, show (1 - -(finrank ℝ V : ℂ)) / 2 = (finrank ℝ V + 1) / 2
      by ring, show (1 - (-(finrank ℝ V : ℂ) - μ)) / 2 = (finrank ℝ V + μ + 1) / 2 by ring]
  · ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `b_μ √π Γ((m + μ)/2)/Γ((m + μ + 1)/2) = a_μ`. -/
theorem powConstB_mul_eq_powConstA {μ : ℂ} (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0) :
    powConstB V μ * ((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((finrank ℝ V + μ) / 2) *
      (Complex.Gamma ((finrank ℝ V + μ + 1) / 2))⁻¹) = powConstA V μ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V - μ) / 2) * (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hπ]; congr 1; ring
  have := pi_cpow_ne_zero ((finrank ℝ V - μ) / 2)
  have := pi_cpow_ne_zero (1 / 2 : ℂ)
  rw [powConstB, powConstA, hp]
  field_simp

/-- **[BDeS05, §4.3] and Table 1, row 11, from [BDKDE04]: `𝓗∂^μ = ∂^μ𝓗 =
z⁻_μ a_μ T*_{−m−μ} ∗ − z⁺_μ b_μ U*_{−m−μ} ∗`**, the scalar part: `−∑ᵢ 𝓗_{bᵢ} ∗ (∂^μ)_{bᵢ} =
z⁻_μ a_μ T*_{−m−μ}`, genuine for `Re μ > −m`. -/
theorem isTemperedConvolutionSum_hilbertKernelStar_diracPowVector {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i))
      (fun i => diracPowVector V (b i) μ)
      ((-(zMinus μ * powConstA V μ)) • tStar V (-finrank ℝ V - μ)) := by
  have hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have H := (isTemperedConvolutionSum_hilbertKernelStar_uStar (V := V) b
    (s := -finrank ℝ V - μ) (by simp; linarith)).smul_right (-(zMinus μ * powConstB V μ))
  rw [smul_smul, show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) - μ)) / 2 = (finrank ℝ V + μ + 1) / 2 by ring] at H
  unfold diracPowVector
  convert H using 2
  rw [← powConstB_mul_eq_powConstA hB]; ring

/-- **[BDeS05, §4.3] and Table 1, row 11, the vector part**: `𝓗_v ∗ (z⁺_μ a_μ T*_{−m−μ}) =
−z⁺_μ b_μ ⟨U*_{−m−μ}⟩_v`, genuine for `Re μ > −m`. -/
theorem isTemperedConvolution_hilbertKernelStar_diracPowScalar (v : V) {μ : ℂ}
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (hilbertKernelStar V v) (diracPowScalar V μ)
      ((-(zPlus μ * powConstB V μ)) • uStar V v (-finrank ℝ V - μ)) := by
  have hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have H := (isTemperedConvolution_hilbertKernelStar_tStar (V := V) v
    (s := -finrank ℝ V - μ) (by simp; linarith)).smul_right (zPlus μ * powConstA V μ)
  rw [smul_smul, show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) - μ)) / 2 = (finrank ℝ V + μ + 1) / 2 by ring] at H
  unfold diracPowScalar
  convert H using 2
  rw [← powConstB_mul_eq_powConstA hB]
  have := pi_cpow_ne_zero (1 / 2 : ℂ)
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDeS05, §4.3]: `E^{(μ)}(0+) = ½∂^μδ + ½𝓗∂^μ = 2^{μ−1}Γ((m + μ)/2)/π^{(m−μ)/2} T*_{−m−μ} −
2^{μ−1}Γ((m + μ + 1)/2)/π^{(m−μ+1)/2} U*_{−m−μ}`**: the coefficients, `z⁺ + z⁻ = 1`. -/
theorem cauchyPow_plus_coeffs (μ : ℂ) :
    (zPlus μ * powConstA V μ + zMinus μ * powConstA V μ) / 2 =
        (2 : ℂ) ^ (μ - 1) * Complex.Gamma ((finrank ℝ V + μ) / 2) *
          ((π : ℂ) ^ ((finrank ℝ V - μ) / 2))⁻¹ ∧
      (-(zMinus μ * powConstB V μ) + -(zPlus μ * powConstB V μ)) / 2 =
        -((2 : ℂ) ^ (μ - 1) * Complex.Gamma ((finrank ℝ V + μ + 1) / 2) *
          ((π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2))⁻¹) := by
  have h2 : (2 : ℂ) ^ (μ - 1) = 2 ^ μ / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  rw [h2, zPlus, zMinus, powConstA, powConstB]
  constructor <;> ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDeS05, §4.3]: `E^{(μ)}(0−) = −½∂^μδ + ½𝓗∂^μ = −e^{iπμ}(2^{μ−1}Γ((m + μ)/2)/π^{(m−μ)/2}
T*_{−m−μ} + 2^{μ−1}Γ((m + μ + 1)/2)/π^{(m−μ+1)/2} U*_{−m−μ})`**: the coefficients. -/
theorem cauchyPow_minus_coeffs (μ : ℂ) :
    (-(zPlus μ * powConstA V μ) + zMinus μ * powConstA V μ) / 2 =
        -Complex.exp (Complex.I * π * μ) * ((2 : ℂ) ^ (μ - 1) *
          Complex.Gamma ((finrank ℝ V + μ) / 2) * ((π : ℂ) ^ ((finrank ℝ V - μ) / 2))⁻¹) ∧
      (zMinus μ * powConstB V μ + -(zPlus μ * powConstB V μ)) / 2 =
        -Complex.exp (Complex.I * π * μ) * ((2 : ℂ) ^ (μ - 1) *
          Complex.Gamma ((finrank ℝ V + μ + 1) / 2) *
            ((π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2))⁻¹) := by
  have h2 : (2 : ℂ) ^ (μ - 1) = 2 ^ μ / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  rw [h2, zPlus, zMinus, powConstA, powConstB]
  constructor <;> ring

/-- **[BDeS05, §4.3]: `F[E^{(μ)}(0±)] = ±(e^{iπμ})(2π)^μ T_μ (1 ± iω)/2`**, the general symbol:
`F[c a_μ T*_{−m−μ}] = c (2π|ξ|)^μ` for `Re μ > −m`. -/
theorem isFunctionDist_fourier_powConstA_tStar (c : ℂ) {μ : ℂ}
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((c * powConstA V μ) • tStar V (-finrank ℝ V - μ)))
      (fun ξ => c * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ) := by
  have hG : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)
  rw [FourierTransform.fourier_smul, show -(finrank ℝ V : ℂ) - μ = -μ - finrank ℝ V by ring,
    fourier_tStar_neg_sub]
  refine ((isFunctionDist_tStar hμ).smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← two_pi_cpow_mul, ← powConstA_mul_radialNormalizer hG]; ring

/-- **[BDeS05, §4.3]: the vector symbol**, `F[c b_μ U*_{−m−μ}] = −ic (2π|ξ|)^μ ⟨ω, v⟩` for
`Re μ > −m`. -/
theorem isFunctionDist_fourier_powConstB_uStar (v : V) (c : ℂ) {μ : ℂ}
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((c * powConstB V μ) • uStar V v (-finrank ℝ V - μ)))
      (fun ξ => -Complex.I * c * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) := by
  have hG : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp; linarith)
  rw [FourierTransform.fourier_smul, show -(finrank ℝ V : ℂ) - μ = -μ - finrank ℝ V by ring,
    fourier_uStar_neg_sub, smul_smul]
  refine ((isFunctionDist_uStar v hμ).smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← two_pi_cpow_mul, ← powConstB_mul_radialNormalizer hG]; ring

/-! ## The convolutions of §7.3 of [BDKDE06] -/

/-- **[BDKDE06, §7.3]**: `T*_{−m−μ} ∗ T*_{−m+μ} = π^m/(Γ((m + μ)/2)Γ((m − μ)/2)) δ`, with the
convolution of Definition 4.3, for every `μ` (genuine for `|Re μ| < m`). -/
theorem ttConv_neg_finrank_sub_add (μ : ℂ) :
    ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((π : ℂ) ^ (finrank ℝ V : ℂ) * (Complex.Gamma ((finrank ℝ V + μ) / 2))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - μ) / 2))⁻¹) • TemperedDistribution.delta (0 : V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hGd : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  rw [ttConv, show -(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V = -finrank ℝ V by
    ring, tStar_neg_finrank_eq, smul_smul]
  congr 1
  rw [convConst, show -(-(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V) / 2 =
      (finrank ℝ V : ℂ) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ) / 2 = (finrank ℝ V - μ) / 2 by ring,
    show (π : ℂ) ^ (finrank ℝ V : ℂ) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) by rw [← Complex.cpow_add _ _ hπ]; ring_nf]
  field_simp

/-- **[BDKDE06, §7.3]**: `U*_{−m−μ} ∗ U*_{−m+μ} = π^{m+1}/(Γ((m + μ + 1)/2)Γ((m − μ + 1)/2)) δ`,
with the convolution of Definition 4.3 (the scalar `U*_α ∗ U*_β`), for every `μ`. -/
theorem uuConv_neg_finrank_sub_add (μ : ℂ) :
    uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) * (Complex.Gamma ((finrank ℝ V + μ + 1) / 2))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - μ + 1) / 2))⁻¹) • TemperedDistribution.delta (0 : V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hGd : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  rw [uuConv, show -(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V = -finrank ℝ V by
    ring, tStar_neg_finrank_eq, smul_smul]
  congr 1
  rw [convConstUU, show -(-(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V) / 2 =
      (finrank ℝ V : ℂ) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) - μ)) / 2 = (finrank ℝ V + μ + 1) / 2 by ring,
    show (1 - (-(finrank ℝ V : ℂ) + μ)) / 2 = (finrank ℝ V - μ + 1) / 2 by ring,
    show (π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) by rw [← Complex.cpow_add _ _ hπ]; ring_nf]
  field_simp

omit [Nontrivial V] in
/-- **[BDKDE06, §7.3], the first mixed term**: `a_μ T*_{−m−μ} ∗ U*_{−m+μ} =
2^μΓ((m + 1)/2)/(π^{−μ/2}Γ((m − μ + 1)/2)) U*_{−m}`, with the convolution of Definition 4.3, in
the direction `v`. -/
theorem powConstA_smul_utConv (v : V) {μ : ℂ} (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0) :
    powConstA V μ • utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) =
      ((2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (-μ / 2) * Complex.Gamma ((finrank ℝ V - μ + 1) / 2))⁻¹) •
          uStar V v (-finrank ℝ V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [utConv, smul_smul, show -(finrank ℝ V : ℂ) + μ + (-finrank ℝ V - μ) + finrank ℝ V =
    -finrank ℝ V by ring]
  congr 1
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ) / 2) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ (-μ / 2) := by rw [← Complex.cpow_add _ _ hπ]; ring_nf
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have := pi_cpow_ne_zero (-μ / 2)
  rw [powConstA, convConst, hp, show -(-(finrank ℝ V : ℂ) + μ - 1 + (-finrank ℝ V - μ) +
      finrank ℝ V) / 2 = (finrank ℝ V + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ - 1) / 2 = (finrank ℝ V - μ + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ) / 2 = (finrank ℝ V + μ) / 2 by ring]
  field_simp

omit [Nontrivial V] in
/-- **[BDKDE06, §7.3], the second mixed term**: `b_μ U*_{−m−μ} ∗ T*_{−m+μ} =
2^μΓ((m + 1)/2)/(π^{−(μ−1)/2}Γ((m − μ)/2)) U*_{−m}`, with the convolution of Definition 4.3, in the
direction `v`. -/
theorem powConstB_smul_utConv (v : V) {μ : ℂ}
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0) :
    powConstB V μ • utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (-(μ - 1) / 2) * Complex.Gamma ((finrank ℝ V - μ) / 2))⁻¹) •
          uStar V v (-finrank ℝ V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [utConv, smul_smul, show -(finrank ℝ V : ℂ) - μ + (-finrank ℝ V + μ) + finrank ℝ V =
    -finrank ℝ V by ring]
  congr 1
  have hp : (π : ℂ) ^ ((finrank ℝ V - μ + 1) / 2) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ (-(μ - 1) / 2) := by rw [← Complex.cpow_add _ _ hπ]; ring_nf
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have := pi_cpow_ne_zero (-(μ - 1) / 2)
  rw [powConstB, convConst, hp, show -(-(finrank ℝ V : ℂ) - μ - 1 + (-finrank ℝ V + μ) +
      finrank ℝ V) / 2 = (finrank ℝ V + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) - μ - 1) / 2 = (finrank ℝ V + μ + 1) / 2 by ring,
    show -(-(finrank ℝ V : ℂ) + μ) / 2 = (finrank ℝ V - μ) / 2 by ring]
  field_simp

/-! ## The coefficients `z^±_μ` and the constants `a_μ`, `b_μ`: [BDeBDeS13] -/

/-- **[BDeBDeS13, Proposition 4.1], the scalar coefficient**: `z⁺_μz⁺_ν + z⁻_μz⁻_ν = z⁺_{μ+ν}`. -/
theorem zPlus_mul_add_zMinus_mul (μ ν : ℂ) :
    zPlus μ * zPlus ν + zMinus μ * zMinus ν = zPlus (μ + ν) := by
  rw [zPlus, zPlus, zPlus, zMinus, zMinus, show Complex.I * π * (μ + ν) =
    Complex.I * π * μ + Complex.I * π * ν by ring, Complex.exp_add]
  ring

/-- **[BDeBDeS13, Proposition 4.1], the vector coefficient**: `z⁺_μz⁻_ν + z⁻_μz⁺_ν = z⁻_{μ+ν}`. -/
theorem zPlus_mul_zMinus_add_zMinus_mul_zPlus (μ ν : ℂ) :
    zPlus μ * zMinus ν + zMinus μ * zPlus ν = zMinus (μ + ν) := by
  rw [zPlus, zPlus, zMinus, zMinus, zMinus, show Complex.I * π * (μ + ν) =
    Complex.I * π * μ + Complex.I * π * ν by ring, Complex.exp_add]
  ring

theorem exp_I_pi_two_mul_int (k : ℤ) : Complex.exp (Complex.I * π * (2 * k : ℂ)) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨k, by ring⟩

theorem exp_I_pi_two_mul_int_add_one (k : ℤ) :
    Complex.exp (Complex.I * π * (2 * k + 1 : ℂ)) = -1 := by
  rw [show Complex.I * π * (2 * k + 1 : ℂ) = Complex.I * π * (2 * k : ℂ) + π * Complex.I by ring,
    Complex.exp_add, exp_I_pi_two_mul_int, Complex.exp_pi_mul_I, one_mul]

@[simp] theorem zPlus_zero : zPlus 0 = 1 := by simp [zPlus]

@[simp] theorem zMinus_zero : zMinus 0 = 0 := by simp [zMinus]

/-- `z⁺_{2k} = 1`, `z⁻_{2k} = 0` for every integer `k`. -/
theorem zPlus_zMinus_two_mul_int (k : ℤ) : zPlus (2 * k) = 1 ∧ zMinus (2 * k) = 0 := by
  rw [zPlus, zMinus, exp_I_pi_two_mul_int]; norm_num

/-- `z⁺_{2k+1} = 0`, `z⁻_{2k+1} = 1` for every integer `k`. -/
theorem zPlus_zMinus_two_mul_int_add_one (k : ℤ) :
    zPlus (2 * k + 1) = 0 ∧ zMinus (2 * k + 1) = 1 := by
  rw [zPlus, zMinus, exp_I_pi_two_mul_int_add_one]; norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem powConstA_ne_zero {μ : ℂ} (h : 0 < ((finrank ℝ V : ℂ) + μ).re) : powConstA V μ ≠ 0 := by
  have hG := Complex.Gamma_ne_zero_of_re_pos (s := (finrank ℝ V + μ) / 2) (by
    simp only [Complex.div_re] at h ⊢; simpa using h)
  have := pi_cpow_ne_zero ((finrank ℝ V - μ) / 2)
  have h2 : (2 : ℂ) ^ μ ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [powConstA]; exact mul_ne_zero (mul_ne_zero h2 hG) (inv_ne_zero this)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem powConstB_ne_zero {μ : ℂ} (h : 0 < ((finrank ℝ V : ℂ) + μ + 1).re) :
    powConstB V μ ≠ 0 := by
  have hG := Complex.Gamma_ne_zero_of_re_pos (s := (finrank ℝ V + μ + 1) / 2) (by
    simp only [Complex.div_re] at h ⊢; simpa using h)
  have := pi_cpow_ne_zero ((finrank ℝ V - μ + 1) / 2)
  have h2 : (2 : ℂ) ^ μ ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [powConstB]; exact mul_ne_zero (mul_ne_zero h2 hG) (inv_ne_zero this)

/-! ## Where the coefficients of `∂^μ` are defined: [Bra24c, §24] -/

/-- `sin(πs)Γ(s) = π/Γ(1 − s)` off the poles of `Γ`. -/
theorem sin_mul_Gamma_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Complex.sin (π * s) * Complex.Gamma s = π * (Complex.Gamma (1 - s))⁻¹ := by
  by_cases hsin : Complex.sin (π * s) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hsin
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hsk : s = k := by
      apply mul_left_cancel₀ hπ; rw [hk]; ring
    have hk1 : 1 ≤ k := by
      by_contra h
      apply hs (-k).toNat
      rw [hsk, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -k)]; push_cast; ring
    have : 1 - s = -(((k - 1).toNat : ℕ) : ℂ) := by
      rw [hsk, show (((k - 1).toNat : ℕ) : ℂ) = ((k - 1 : ℤ) : ℂ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast; ring
    rw [hsin, this, Complex.Gamma_neg_nat_eq_zero]; simp
  · have h := Complex.Gamma_mul_Gamma_one_sub s
    have hG : Complex.Gamma (1 - s) ≠ 0 := fun h0 => by
      rw [h0, mul_zero, eq_comm, div_eq_zero_iff] at h
      exact h.elim (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hsin
    rw [eq_div_iff hsin] at h
    field_simp
    linear_combination h

/-- `(1 − e^{2πis})/2 = −ie^{iπs} sin(πs)`. -/
theorem one_sub_exp_two_mul_div_two (s : ℂ) :
    (1 - Complex.exp (Complex.I * π * (2 * s))) / 2 =
      -Complex.I * Complex.exp (Complex.I * π * s) * Complex.sin (π * s) := by
  rw [Complex.sin, show Complex.I * π * (2 * s) = Complex.I * π * s + Complex.I * π * s by ring,
    Complex.exp_add, show -(π * s) * Complex.I = -(Complex.I * π * s) by ring,
    show (π * s) * Complex.I = Complex.I * π * s by ring, Complex.exp_neg]
  have := Complex.exp_ne_zero (Complex.I * π * s)
  field_simp
  linear_combination (-(Complex.exp (Complex.I * π * s)) ^ 2 + 1) * Complex.I_sq

/-- For odd `m`: `z⁺_μ = −ie^{iπs} sin(πs)`, `s = (m + μ)/2`. -/
theorem zPlus_eq_of_odd {m : ℕ} (hm : Odd m) (μ : ℂ) :
    zPlus μ = -Complex.I * Complex.exp (Complex.I * π * ((m + μ) / 2)) *
      Complex.sin (π * ((m + μ) / 2)) := by
  obtain ⟨j, rfl⟩ := hm
  rw [← one_sub_exp_two_mul_div_two, zPlus, show Complex.I * π * (2 * ((((2 * j + 1 : ℕ) : ℂ) + μ) /
    2)) = Complex.I * π * μ + Complex.I * π * (2 * (j : ℤ) + 1 : ℂ) by push_cast; ring,
    Complex.exp_add, exp_I_pi_two_mul_int_add_one]
  ring

/-- For odd `m`: `z⁻_μ = −ie^{iπs} sin(πs)`, `s = (m + μ + 1)/2`. -/
theorem zMinus_eq_of_odd {m : ℕ} (hm : Odd m) (μ : ℂ) :
    zMinus μ = -Complex.I * Complex.exp (Complex.I * π * ((m + μ + 1) / 2)) *
      Complex.sin (π * ((m + μ + 1) / 2)) := by
  obtain ⟨j, rfl⟩ := hm
  rw [← one_sub_exp_two_mul_div_two, zMinus, show Complex.I * π * (2 * ((((2 * j + 1 : ℕ) : ℂ) + μ +
    1) / 2)) = Complex.I * π * μ + Complex.I * π * (2 * ((j + 1 : ℤ) : ℂ)) by push_cast; ring,
    Complex.exp_add, exp_I_pi_two_mul_int, mul_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[Bra24c, §24 (i)]**: for odd `m` the coefficients `z⁺_μ a_μ` and `z⁻_μ b_μ` of (50) are, off
the poles `μ = −m − n` of the Gamma factors, the values of entire functions. -/
theorem exists_differentiable_zPlus_powConstA_of_odd (hm : Odd (finrank ℝ V)) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ h ∧
      ∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(finrank ℝ V : ℂ) - n) →
        g μ = zPlus μ * powConstA V μ ∧ h μ = zMinus μ * powConstB V μ := by
  set m := finrank ℝ V
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hA : ∀ z : ℂ, Differentiable ℂ fun μ : ℂ => ((π : ℂ) ^ ((m - μ + z) / 2))⁻¹ := fun z =>
    ((by fun_prop : Differentiable ℂ fun μ : ℂ => ((m : ℂ) - μ + z) / 2).const_cpow
      (Or.inl hπ)).inv fun μ => pi_cpow_ne_zero _
  have h2 : Differentiable ℂ fun μ : ℂ => (2 : ℂ) ^ μ :=
    differentiable_id.const_cpow (Or.inl two_ne_zero)
  have hΓ : ∀ z : ℂ, Differentiable ℂ fun μ : ℂ => (Complex.Gamma (1 - (m + μ + z) / 2))⁻¹ :=
    fun z => Complex.differentiable_one_div_Gamma.comp
      (f := fun μ : ℂ => 1 - ((m : ℂ) + μ + z) / 2) (by fun_prop)
  refine ⟨fun μ => -Complex.I * Complex.exp (Complex.I * π * ((m + μ) / 2)) *
      (π * (Complex.Gamma (1 - (m + μ + 0) / 2))⁻¹) * (2 : ℂ) ^ μ *
        ((π : ℂ) ^ ((m - μ + 0) / 2))⁻¹,
    fun μ => -Complex.I * Complex.exp (Complex.I * π * ((m + μ + 1) / 2)) *
      (π * (Complex.Gamma (1 - (m + μ + 1) / 2))⁻¹) * (2 : ℂ) ^ μ *
        ((π : ℂ) ^ ((m - μ + 1) / 2))⁻¹, ?_, ?_, fun μ hμ => ⟨?_, ?_⟩⟩
  · exact ((((by fun_prop : Differentiable ℂ fun μ : ℂ =>
      -Complex.I * Complex.exp (Complex.I * π * ((m + μ) / 2)))).mul
      ((differentiable_const _).mul (hΓ 0))).mul h2).mul (hA 0)
  · exact ((((by fun_prop : Differentiable ℂ fun μ : ℂ =>
      -Complex.I * Complex.exp (Complex.I * π * ((m + μ + 1) / 2)))).mul
      ((differentiable_const _).mul (hΓ 1))).mul h2).mul (hA 1)
  · have hs : ∀ n : ℕ, ((m : ℂ) + μ) / 2 ≠ -n := fun n h' => hμ (2 * n) (by
      push_cast; linear_combination 2 * h')
    simp only [add_zero]
    rw [zPlus_eq_of_odd hm, powConstA, ← sin_mul_Gamma_eq hs]
    ring
  · have hs : ∀ n : ℕ, ((m : ℂ) + μ + 1) / 2 ≠ -n := fun n h' => hμ (2 * n + 1) (by
      push_cast; linear_combination 2 * h')
    beta_reduce
    rw [zMinus_eq_of_odd hm, powConstB, ← sin_mul_Gamma_eq hs]
    ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[Bra24c, §24 (ii)]**: the coefficients `z⁺_μ a_μ` and `z⁻_μ b_μ` of (50) are holomorphic off
`μ = −m, −m − 1, −m − 2, …`, in every dimension (for even `m` these are poles). -/
theorem differentiableAt_zPlus_powConstA {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ -(finrank ℝ V : ℂ) - n) :
    DifferentiableAt ℂ (fun μ => zPlus μ * powConstA V μ) μ ∧
      DifferentiableAt ℂ (fun μ => zMinus μ * powConstB V μ) μ := by
  set m := finrank ℝ V
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : ∀ n : ℕ, ((m : ℂ) + μ) / 2 ≠ -n := fun n h' => hμ (2 * n) (by
    push_cast; linear_combination 2 * h')
  have hs' : ∀ n : ℕ, ((m : ℂ) + μ + 1) / 2 ≠ -n := fun n h' => hμ (2 * n + 1) (by
    push_cast; linear_combination 2 * h')
  have h2 : DifferentiableAt ℂ (fun μ : ℂ => (2 : ℂ) ^ μ) μ :=
    differentiableAt_id.const_cpow (Or.inl two_ne_zero)
  have hA : ∀ z : ℂ, DifferentiableAt ℂ (fun μ : ℂ => ((π : ℂ) ^ ((m - μ + z) / 2))⁻¹) μ :=
    fun z => (((by fun_prop : Differentiable ℂ fun μ : ℂ => ((m : ℂ) - μ + z) / 2).const_cpow
      (Or.inl hπ)) μ).inv (pi_cpow_ne_zero _)
  have hz : Differentiable ℂ zPlus := by unfold zPlus; fun_prop
  have hz' : Differentiable ℂ zMinus := by unfold zMinus; fun_prop
  refine ⟨?_, ?_⟩
  · have hG : DifferentiableAt ℂ (fun μ : ℂ => Complex.Gamma ((m + μ) / 2)) μ :=
      (Complex.differentiableAt_Gamma _ hs).comp μ (by fun_prop)
    have := (hz μ).mul ((h2.mul hG).mul (hA 0))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ν => by
      simp only [Pi.mul_apply, powConstA, add_zero]; ring)
  · have hG : DifferentiableAt ℂ (fun μ : ℂ => Complex.Gamma ((m + μ + 1) / 2)) μ :=
      (Complex.differentiableAt_Gamma _ hs').comp μ (by fun_prop)
    have := (hz' μ).mul ((h2.mul hG).mul (hA 1))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ν => by
      simp only [Pi.mul_apply, powConstB]; ring)

/-! ## Definitions 33–34 of [Bra24c]: `∂^{−2l}T = E_{2l} ∗ T` as a genuine convolution -/

omit [Nontrivial V] in
/-- **`δ ∗ T = T`**, a genuine convolution, for every tempered `T`. -/
theorem isTemperedConvolution_delta (T : 𝓢'(V, ℂ)) :
    IsTemperedConvolution (TemperedDistribution.delta (0 : V)) T T := by
  have := isTemperedProduct_of_temperate_left (Q := 𝓕 T) (Function.HasTemperateGrowth.const 1)
    isFunctionDist_fourier_delta_zero
  unfold IsTemperedConvolution
  rwa [TemperedDistribution.smulLeftCLM_const, one_smul] at this

omit [Nontrivial V] in
/-- `𝓕[−ΔS] = 4π²|ξ|² 𝓕S`. -/
theorem fourier_neg_laplacian_tempered (S : 𝓢'(V, ℂ)) :
    𝓕 (-Δ S) = TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : V => ((2 * π) ^ 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (𝓕 S) := by
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply, smulLeftCLM_const_mul _ (by fun_prop)]
  rw [neg_smul, neg_neg, ← Complex.coe_smul, FourierTransform.fourier_smul,
    FourierTransform.fourier_fourierInv_eq]
  push_cast
  rfl

omit [Nontrivial V] in
/-- **The derivation rule `−Δ(S ∗ T) = (−ΔS) ∗ T`** for a genuine convolution. -/
theorem IsTemperedConvolution.negLaplacian_left {S T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution S T W) : IsTemperedConvolution (-Δ S) T (-Δ W) := by
  unfold IsTemperedConvolution at h ⊢
  rw [fourier_neg_laplacian_tempered, fourier_neg_laplacian_tempered]
  exact IsTemperedProductSum.smulLeftCLM_left h (by fun_prop)

omit [Nontrivial V] in
theorem IsTemperedConvolution.negLaplacian_iterate_left {S T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution S T W) (l : ℕ) :
    IsTemperedConvolution ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] S) T
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] W) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.negLaplacian_left

omit [Nontrivial V] in
/-- **`∂^{2l}(E ∗ T) = T`** for a fundamental solution `E` of `(−Δ)ˡ` and a genuine convolution
`W = E ∗ T`. -/
theorem negLaplacian_iterate_eq_of_isTemperedConvolution {l : ℕ} {E T W : 𝓢'(V, ℂ)}
    (hE : (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] E = TemperedDistribution.delta 0)
    (h : IsTemperedConvolution E T W) : (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] W = T := by
  have h' := h.negLaplacian_iterate_left l
  rw [hE] at h'
  exact h'.unique (isTemperedConvolution_delta T)

/-- **[Bra24c, Definition 34], `n = 2l < m`**: `∂^{2l}(E_{2l} ∗ T) = T`, i.e. `(−Δ)ˡW = T` whenever
`W = E_{2l} ∗ T` is a genuine convolution, `E_{2l} = Γ(m/2 − l)/(2^{2l}π^{m/2+l}) T*_{−m+2l}`. -/
theorem negLaplacian_iterate_eq_of_isTemperedConvolution_fundamental {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * l < finrank ℝ V) {T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
      ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * l)) T W) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] W = T :=
  negLaplacian_iterate_eq_of_isTemperedConvolution
    (fundamental_even_of_Gamma_ne_zero l (Gamma_half_finrank_sub_ne_zero hl)) h

omit [Nontrivial V] in
theorem IsTemperedConvolution.negLaplacian_iterate_right {S T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution S T W) (l : ℕ) :
    IsTemperedConvolution S ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] T)
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] W) :=
  (h.symm.negLaplacian_iterate_left l).symm

omit [Nontrivial V] in
/-- **`S ∗ ∂^{2l}δ = ∂^{2l}S`**, a genuine convolution, `∂^{2l} = (−Δ)ˡ`. -/
theorem isTemperedConvolution_negLaplacian_iterate_delta (S : 𝓢'(V, ℂ)) (l : ℕ) :
    IsTemperedConvolution S ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (TemperedDistribution.delta 0))
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] S) :=
  (isTemperedConvolution_delta S).symm.negLaplacian_iterate_right l

omit [Nontrivial V] in
/-- **`S ∗ ∂_v∂^{2l}δ = ∂_v∂^{2l}S`**, a genuine convolution. -/
theorem isTemperedConvolution_lineDerivOp_negLaplacian_iterate_delta (S : 𝓢'(V, ℂ)) (l : ℕ)
    (v : V) :
    IsTemperedConvolution S (∂_{v} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (TemperedDistribution.delta 0)))
      (∂_{v} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] S)) :=
  (isTemperedConvolution_negLaplacian_iterate_delta S l).lineDerivOp_right v

/-- **[Bra24c, p. 5319], `n = 2l`: `Eₙ ∗ ∂ⁿδ = ∂ⁿEₙ = δ`**, a genuine convolution: `∂ⁿδ = E_{−n}` is the
fundamental solution of `∂^{−n}`. -/
theorem isTemperedConvolution_fundamental_even_delta {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * l < finrank ℝ V) :
    IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
      ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * l))
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (TemperedDistribution.delta 0))
      (TemperedDistribution.delta 0) := by
  have := isTemperedConvolution_negLaplacian_iterate_delta ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 -
    l) * ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
      tStar V (-(finrank ℝ V : ℂ) + 2 * l)) l
  rwa [fundamental_even_of_Gamma_ne_zero l (Gamma_half_finrank_sub_ne_zero hl)] at this

/-- `E_{2l+1} = ∂E_{2l+2}` in components: `∂_v E_{2l+2} = E_{2l+1,v}`. -/
theorem lineDerivOp_fundamental_even_succ (v : V) {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * (l + 1) < finrank ℝ V) :
    ∂_{v} ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - (l + 1 : ℕ)) *
      ((2 : ℂ) ^ (2 * (l + 1)) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + (l + 1 : ℕ)))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * (l + 1 : ℕ))) =
      (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
          uStar V v (-(finrank ℝ V : ℂ) + 2 * l + 1) := by
  have hG := Gamma_half_finrank_sub_ne_zero (V := V) hl
  set z : ℂ := (finrank ℝ V : ℂ) / 2 - (l + 1 : ℕ) with hz
  have hz0 : z ≠ 0 := fun h0 => hG (by rw [h0, Complex.Gamma_zero])
  have hΓ : Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) = z * Complex.Gamma z := by
    rw [← Complex.Gamma_add_one z hz0, hz]; congr 1; push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [LineDeriv.lineDerivOp_smul, lineDerivOp_tStar, smul_smul, hΓ,
    show -(finrank ℝ V : ℂ) + 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(finrank ℝ V : ℂ) + 2 * l + 1 by
      push_cast; ring,
    show (finrank ℝ V : ℂ) / 2 + ((l + 1 : ℕ) : ℂ) = (finrank ℝ V : ℂ) / 2 + l + 1 by
      push_cast; ring]
  congr 1
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2 + l + 1)
  rw [show -(finrank ℝ V : ℂ) + 2 * ((l + 1 : ℕ) : ℂ) = -2 * z by rw [hz]; push_cast; ring,
    pow_succ, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, pow_succ]
  field_simp
  ring

omit [Nontrivial V] in
/-- **`∂^{2l+1}(E′ ∗ T) = T` in components**: for `E` a fundamental solution of `(−Δ)^{l+1}` and
`Kᵢ = ∂_{bᵢ}E`, genuine convolutions `U = E ∗ T` and `Wᵢ = Kᵢ ∗ T` give the scalar part
`(−Δ)ˡ(−∑ᵢ∂_{bᵢ}Wᵢ) = T` and `∂_{bᵢ}Wⱼ = ∂_{bⱼ}Wᵢ`. -/
theorem negLaplacian_iterate_sum_eq_of_isTemperedConvolution {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {l : ℕ} {E T U : 𝓢'(V, ℂ)} {K W : ι → 𝓢'(V, ℂ)}
    (hE : (fun S : 𝓢'(V, ℂ) => -Δ S)^[l + 1] E = TemperedDistribution.delta 0)
    (hK : ∀ i, ∂_{b i} E = K i) (hU : IsTemperedConvolution E T U)
    (hW : ∀ i, IsTemperedConvolution (K i) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i j, ∂_{b i} (W j) = ∂_{b j} (W i) := by
  have hWU : ∀ i, W i = ∂_{b i} U := fun i => (hW i).unique (by
    rw [← hK i]; exact hU.lineDerivOp_left (b i))
  refine ⟨?_, fun i j => by rw [hWU, hWU, lineDerivOp_lineDerivOp_comm]⟩
  simp only [hWU]
  rw [← TemperedDistribution.laplacian_eq_sum b]
  change (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] ((fun S : 𝓢'(V, ℂ) => -Δ S) U) = T
  rw [← Function.iterate_succ_apply]
  exact negLaplacian_iterate_eq_of_isTemperedConvolution hE hU

omit [Nontrivial V] in
/-- **`∂^{2l+1}E′ = δ` in components** for `E′ᵥ = ∂_vE`, `E` a fundamental solution of
`(−Δ)^{l+1}`: the scalar part `(−Δ)ˡ(−∑ᵢ∂_{bᵢ}E′_{bᵢ}) = δ` and `∂_uE′_v = ∂_vE′_u`. -/
theorem fundamental_odd_of_lineDerivOp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {l : ℕ} {E : 𝓢'(V, ℂ)} {K : V → 𝓢'(V, ℂ)}
    (hE : (fun S : 𝓢'(V, ℂ) => -Δ S)^[l + 1] E = TemperedDistribution.delta 0)
    (hK : ∀ v, ∂_{v} E = K v) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i} (K (b i))) = TemperedDistribution.delta 0 ∧
      ∀ u v : V, ∂_{u} (K v) = ∂_{v} (K u) := by
  refine ⟨?_, fun u v => by rw [← hK, ← hK, lineDerivOp_lineDerivOp_comm]⟩
  simp only [← hK]
  rw [← TemperedDistribution.laplacian_eq_sum b]
  change (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] ((fun S : 𝓢'(V, ℂ) => -Δ S) E) = _
  rw [← Function.iterate_succ_apply]
  exact hE

/-- **[Bra24c, Definition 34], `n = 2l + 1`**, the convolution with the vector kernel read in
components as in [BDKDE06] (`utConv`, `uuConv`): `∂^{2l+1}(E_{2l+1} ∗ T) = T` for
`W = ∑ₖ eₖ(E_{2l+1,k} ∗ T)`, each `E_{2l+1,k} ∗ T` a genuine convolution, whenever `E_{2l+2} ∗ T` is
one too: the scalar part `(−Δ)ˡ(−∑ᵢ ∂_{bᵢ}Wᵢ) = T` and the bivector part `∂_{bᵢ}Wⱼ − ∂_{bⱼ}Wᵢ`
vanishes. -/
theorem fundamental_odd_isTemperedConvolution {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {l : ℕ} (hl : Odd (finrank ℝ V) ∨ 2 * (l + 1) < finrank ℝ V) {T U : 𝓢'(V, ℂ)} {W : ι → 𝓢'(V, ℂ)}
    (hU : IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - (l + 1 : ℕ)) *
      ((2 : ℂ) ^ (2 * (l + 1)) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + (l + 1 : ℕ)))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * (l + 1 : ℕ))) T U)
    (hW : ∀ i, IsTemperedConvolution ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
          uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1)) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i j, ∂_{b i} (W j) = ∂_{b j} (W i) :=
  negLaplacian_iterate_sum_eq_of_isTemperedConvolution b
    (fundamental_even_of_Gamma_ne_zero (l + 1) (Gamma_half_finrank_sub_ne_zero hl))
    (fun i => lineDerivOp_fundamental_even_succ (b i) hl) hU hW

end ClassicalAnalysis
