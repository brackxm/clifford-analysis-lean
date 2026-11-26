/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.LogFundamental

/-!
# The fundamental solutions with a logarithm of the Hilbert–Dirac powers, odd dimension

[BDeBDeS15, Proposition 2.2]: in odd dimension `m = 2r + 1`, the fundamental solutions of
`^{m+n}H = ∂^{m+n}H ∗ [·]` carry `ln r`, with the constants `pEven`, `pOdd` of Proposition 2.1
(`fundamental_even_dim_log`, `fundamental_even_dim_log_odd`).  With the Hilbert kernel
`𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` (`hilbertKernelStar`) and `∂^{2k} = (−Δ)ᵏ`:

* for `N = m + 2j` odd, `^N H ∗ F = ∑ᵢ 𝓗ᵢ ∗ (−∂ᵢ(−Δ)^{r+j}F)`, the scalar part of `∂^N H ∗ F`
  (the bivector part of `∂𝓗` vanishes, `lineDerivOp_hilbertKernelStar_comm`), symbol `(2π|ξ|)^N`;
* for `N = m + 2j + 1` even and a vector `F`, `^N H ∗ F` has the scalar part
  `−∑ᵢ 𝓗ᵢ ∗ (−Δ)^{r+j+1}Fᵢ` and the bivector part `𝓗ᵤ ∗ (−Δ)^{r+j+1}F_v − 𝓗_v ∗ (−Δ)^{r+j+1}Fᵤ`,
  symbol `iω(2π|ξ|)^N`.

The derivative in `s` at `s = 2j` of `∂_v(−Δ)ⁿT*_s = −2(4π)ⁿ(−s/2)_{n+1}U*_{s−2n−1}`, resp. at
`s = 2j + 1` of `(−Δ)ⁿU*_s = (4π)ⁿ((1 − s)/2)_n U*_{s−2n}`, gives
`∂_v(−Δ)^{r+j}F_{m+2j} = (−Δ)^{r+j+1}F_{m+2j+1,v} = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m,v}`, and
`∑ᵢ 𝓗ᵢ ∗ U*_{−m,i} = π^{(m+1)/2}/Γ((m + 1)/2) δ` is a genuine convolution
(`isTemperedConvolutionSum_hilbertKernelStar_uStar`).

* `negLaplacian_iterate_uStar` — `(−Δ)ⁿU*_s = (4π)ⁿ((1 − s)/2)_n U*_{s−2n}`
  (`ClassicalAnalysis/NormalizedRadial/Convolution.lean`);
* `tStar_lineDerivOp_negLaplacian_iterate` —
  `⟨T*_s, ∂_v(−Δ)ⁿφ⟩ = 2(4π)ⁿ(−s/2)_{n+1}⟨U*_{s−2n−1}, φ⟩`;
* `integral_log_mul_lineDerivOp_negLaplacian_iterate`,
  `integral_log_mul_inner_negLaplacian_iterate` — the logarithmic integrals;
* `hilbertDirac_fundamental_odd_dim_log`,
  `isTemperedConvolutionSum_hilbertDirac_fundamental_odd_dim` —
  **`F_{m+2j} = (p_{2j} ln r + q)T*_{2j}`**, any `q`;
* `hilbertPower_fundamental_odd_dim_log`,
  `isTemperedConvolutionSum_hilbertPower_fundamental_odd_dim`,
  `exists_isTemperedConvolution_hilbertPower_fundamental_odd_dim_comm` —
  **`F_{m+2j+1} = (p_{2j+1} ln r + q)U*_{2j+1}`**, any `q`, the scalar and bivector parts.

The pairings are written out, `⟨F_{m+2j}, χ⟩ = p N(2j)∫|x|^{2j} ln|x| χ + q⟨T*_{2j}, χ⟩`, on the
Schwartz functions `χ = ∂_v(−Δ)^{r+j}φ`, resp. `(−Δ)^{r+j+1}φ`: the Hilbert–Dirac powers enter
through the genuine convolution with `𝓗`, not through the function `^N H ∗ φ`, which is not a
Schwartz function.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- **`⟨T*_s, ∂_v(−Δ)ⁿφ⟩ = 2(4π)ⁿ(−s/2)_{n+1}⟨U*_{s−2n−1}, φ⟩_v`**: `∂_vT*_s = sU*_{s−1}` and
`negLaplacian_iterate_uStar`. -/
theorem tStar_lineDerivOp_negLaplacian_iterate (n : ℕ) (v : V) (s : ℂ) (φ : 𝓢(V, ℂ)) :
    tStar V s (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ)) =
      2 * (4 * π) ^ n * pochC (-s / 2) (n + 1) * uStar V v (s - 2 * n - 1) φ := by
  have h := congrArg (fun T : 𝓢'(V, ℂ) => T ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ))
    (lineDerivOp_tStar (V := V) v s)
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, smul_apply,
    smul_eq_mul] at h
  rw [show tStar V s (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ)) =
    -(s * uStar V v (s - 1) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ)) by rw [← h, neg_neg],
    uStar_negLaplacian_iterate, pochC_succ', show (1 - (s - 1)) / 2 = -s / 2 + 1 by ring,
    show s - 1 - 2 * (n : ℂ) = s - 2 * n - 1 by ring]
  ring

/-- `⟨T*_{2k}, ∂_v(−Δ)^{k+r}φ⟩ = 0`: `(−k)_{k+r+1} = 0`. -/
theorem tStar_two_mul_lineDerivOp_negLaplacian_iterate (k r : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    tStar V (2 * k) (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + r] φ)) = 0 := by
  rw [tStar_lineDerivOp_negLaplacian_iterate, show -(2 * (k : ℂ)) / 2 = -(k : ℂ) by ring,
    pochC_neg_natCast_eq_zero (by omega), mul_zero, zero_mul]

/-- **The logarithmic integral of `∂_v(−Δ)^{k+r}φ`**:
`N(2k)∫|x|^{2k} ln|x| ∂_v(−Δ)^{k+r}φ = −(4π)^{k+r}(−1)ᵏ k! r! ⟨U*_{−2r−1}, φ⟩_v`, the derivative in
`s` at `2k` of `tStar_lineDerivOp_negLaplacian_iterate`. -/
theorem integral_log_mul_lineDerivOp_negLaplacian_iterate (k r : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) * Complex.log ‖x‖ *
        (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + r] φ)) x =
      -(4 * π) ^ (k + r) * ((-1) ^ k * k.factorial * r.factorial) *
        uStar V v (-2 * r - 1) φ := by
  set n := k + r
  set ψ := ∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ)
  have hd := finrank_pos_real (V := V)
  have hk : -(finrank ℝ V : ℝ) < (2 * (k : ℂ)).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨c, hA⟩ := hasDerivAt_tStar_apply (V := V) ψ hk
  set R1 : ℂ → ℂ := fun s => ∏ j ∈ Finset.range k, ((j : ℂ) - s / 2)
  set R2 : ℂ → ℂ := fun s => ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - s / 2)
  have hP : ∀ s : ℂ, pochC (-s / 2) (n + 1) = R1 s * ((k : ℂ) - s / 2) * R2 s :=
    fun s => by
      rw [pochC_eq_prod_range, show ∏ j ∈ Finset.range (n + 1), (-s / 2 + j) =
        ∏ j ∈ Finset.range (n + 1), ((j : ℂ) - s / 2) from
          Finset.prod_congr rfl fun j _ => by ring,
        show n + 1 = k + 1 + r by omega]
      simp only [R1, R2]
      rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hAB : ∀ s : ℂ, tStar V s ψ = 2 * (4 * π) ^ n * (R1 s * ((k : ℂ) - s / 2) * R2 s) *
      uStar V v (s - 2 * n - 1) φ := fun s => by
    rw [tStar_lineDerivOp_negLaplacian_iterate, hP]
  have hR1 : DifferentiableAt ℂ R1 (2 * k) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      (differentiableAt_id.div_const 2)
  have hR2 : DifferentiableAt ℂ R2 (2 * k) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      (differentiableAt_id.div_const 2)
  have hL : HasDerivAt (fun s : ℂ => (k : ℂ) - s / 2) (-(1 / 2)) (2 * k) := by
    simpa using ((hasDerivAt_id (2 * (k : ℂ))).div_const 2).const_sub (k : ℂ)
  have hT := (differentiable_uStar (V := V) v φ).comp
    (differentiable_id.sub_const (2 * (n : ℂ) + 1))
  have hB := (((hR1.hasDerivAt.mul hL).mul hR2.hasDerivAt).const_mul
    (2 * (4 * π : ℂ) ^ n)).mul (hT (2 * k)).hasDerivAt
  have hA' : HasDerivAt (fun s => tStar V s ψ) _ (2 * (k : ℂ)) := hA
  rw [show (fun s => tStar V s ψ) = fun s => 2 * (4 * π) ^ n * (R1 s * ((k : ℂ) - s / 2) *
    R2 s) * uStar V v (s - (2 * n + 1)) φ from funext fun s => by
      rw [hAB, show s - 2 * (n : ℂ) - 1 = s - (2 * n + 1) by ring]] at hA'
  have hu := hA'.unique hB
  have h0 : ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) * ψ x = 0 := by
    have h1 := hAB (2 * k)
    rw [tStar_apply_of_lt hk, radialPowerFunctional_apply hk,
      show (k : ℂ) - 2 * k / 2 = 0 by ring, mul_zero, zero_mul, mul_zero, zero_mul] at h1
    have hN0 : radialNormalizer V (2 * k) ≠ 0 := by
      rw [radialNormalizer_two_mul]
      exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
        pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
    exact (mul_eq_zero.1 h1).resolve_left hN0
  rw [h0, mul_zero, zero_add] at hu
  rw [hu]
  simp only [Pi.mul_apply, Function.comp_apply, id, show (k : ℂ) - 2 * k / 2 = 0 by ring,
    mul_zero, zero_mul, add_zero, zero_add]
  have e1 : R1 (2 * k) = (-1) ^ k * k.factorial := by
    simp only [R1, show 2 * (k : ℂ) / 2 = k by ring]
    rw [show ∏ j ∈ Finset.range k, ((j : ℂ) - k) = pochC (-(k : ℂ)) k by
      rw [pochC_eq_prod_range]; exact Finset.prod_congr rfl fun j _ => by ring]
    exact pochC_neg_natCast_self k
  have e2 : R2 (2 * k) = r.factorial := by
    simp only [R2]
    rw [show ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - 2 * k / 2) =
      ∏ i ∈ Finset.range r, ((i + 1 : ℕ) : ℂ) from Finset.prod_congr rfl fun i _ => by
        push_cast; ring, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [e1, e2, show (2 * (k : ℂ)) - (2 * n + 1) = -2 * r - 1 by simp only [n]; push_cast; ring]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `Γ((m + 1)/2)/π^{(m+1)/2} = r!/π^{r+1}` for `m = 2r + 1`. -/
theorem hilbertConst_of_finrank_eq {r : ℕ} (hm : finrank ℝ V = 2 * r + 1) :
    hilbertConst V = r.factorial / (π : ℂ) ^ (r + 1) := by
  rw [hilbertConst, show ((finrank ℝ V : ℂ) + 1) / 2 = ((r : ℕ) : ℂ) + 1 by
      rw [hm]; push_cast; ring, Complex.Gamma_nat_eq_factorial, ← Nat.cast_add_one,
    Complex.cpow_natCast, div_eq_mul_inv]

/-- **[BDeBDeS15, Proposition 2.2], odd `m = 2r + 1`, `N = m + 2j` odd**: `F_{m+2j} = (p_{2j} ln r +
q)T*_{2j}`, `p_{2j} = pEven m j` the constant of Proposition 2.1, any `q`, has
`−∂_v(−Δ)^{r+j}F_{m+2j} = Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` in each direction `v`:
`⟨F_{m+2j}, ∂_v(−Δ)^{r+j}φ⟩ = Γ((m + 1)/2)/π^{(m+1)/2} ⟨U*_{−m}, φ⟩_v`, the pairing written out,
`p N(2j)∫|x|^{2j} ln|x| χ + q⟨T*_{2j}, χ⟩`. -/
theorem hilbertDirac_fundamental_odd_dim_log {r : ℕ} (hm : finrank ℝ V = 2 * r + 1) (j : ℕ)
    (q : ℂ) (v : V) (φ : 𝓢(V, ℂ)) :
    pEven (finrank ℝ V) j * (radialNormalizer V (2 * j) * ∫ x, (‖x‖ : ℂ) ^ (2 * j : ℂ) *
        Complex.log ‖x‖ * (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ)) x) +
      q * tStar V (2 * j) (∂_{v} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ)) =
        hilbertConst V * uStar V v (-(finrank ℝ V : ℂ)) φ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [tStar_two_mul_lineDerivOp_negLaplacian_iterate, mul_zero, add_zero,
    integral_log_mul_lineDerivOp_negLaplacian_iterate,
    show (-2 * (r : ℂ) - 1) = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring,
    hilbertConst_of_finrank_eq hm]
  generalize uStar V v (-(finrank ℝ V : ℂ)) φ = U
  rw [pEven, pZero, show finrank ℝ V - 1 = 2 * r by omega, show finrank ℝ V = 2 * r + 1 from hm]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have e : (-1 / (4 * (π : ℂ))) ^ j * (4 * π) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow, ← mul_pow, show -1 / (4 * (π : ℂ)) * (4 * π) * -1 = 1 by field_simp, one_pow]
  have e4 : (4 * (π : ℂ)) ^ r * π ^ (r + 1) = 2 ^ (2 * r) * π ^ (2 * r + 1) := by
    rw [mul_pow, mul_assoc, ← pow_add, show r + (r + 1) = 2 * r + 1 by ring, pow_mul]
    norm_num
  rw [pow_add]
  field_simp
  linear_combination (e4 * (-1 / (4 * (π : ℂ))) ^ j * (4 * π) ^ j * (-1) ^ j +
    2 ^ (2 * r) * π ^ (2 * r + 1) * e) * (r.factorial * U)

/-- **`∑ᵢ 𝓗ᵢ ∗ (Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m,i}) = δ`**, a genuine convolution: the scalar
part of `𝓗 ∗ 𝓗 = −δ` read with `𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`. -/
theorem isTemperedConvolutionSum_hilbertKernelStar_hilbertConst_smul_uStar {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i))
      (fun i => hilbertConst V • uStar V (b i) (-(finrank ℝ V : ℂ)))
      (TemperedDistribution.delta (0 : V)) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedConvolutionSum_hilbertKernelStar_uStar (V := V) b
    (s := -(finrank ℝ V : ℂ))
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)).smul_right (hilbertConst V)
  convert H using 1
  rw [tStar_neg_finrank_eq, smul_smul, smul_smul]
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hG' : Complex.Gamma (((finrank ℝ V : ℂ) + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hh := pi_cpow_ne_zero (1 / 2)
  rw [hilbertConst, pi_cpow_add_half,
    show -(-(finrank ℝ V : ℂ)) / 2 = (finrank ℝ V : ℂ) / 2 by ring,
    show (1 - -(finrank ℝ V : ℂ)) / 2 = ((finrank ℝ V : ℂ) + 1) / 2 by ring]
  conv_lhs => rw [← one_smul ℂ (TemperedDistribution.delta (0 : V))]
  congr 1
  field_simp

/-- **[BDeBDeS15, Proposition 2.2], odd `m = 2r + 1`, `N = m + 2j` odd, as a genuine convolution**:
`^N H ∗ F_{m+2j} = ∑ᵢ 𝓗ᵢ ∗ (−∂ᵢ(−Δ)^{r+j}F_{m+2j}) = δ` for
`F_{m+2j} = (p_{2j} ln r + q)T*_{2j}`, any `q`: every family `E` with
`⟨Eᵢ, φ⟩ = ⟨F_{m+2j}, ∂ᵢ(−Δ)^{r+j}φ⟩` (that is, `Eᵢ = −∂ᵢ(−Δ)^{r+j}F_{m+2j}`) has
`∑ᵢ 𝓗ᵢ ∗ Eᵢ = δ`; the symbol of `∑ᵢ 𝓗ᵢ ∗ (−∂ᵢ(−Δ)^{r+j}·)` is `(2π|ξ|)^N`. -/
theorem isTemperedConvolutionSum_hilbertDirac_fundamental_odd_dim {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hm : finrank ℝ V = 2 * r + 1) (j : ℕ) (q : ℂ)
    (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = pEven (finrank ℝ V) j * (radialNormalizer V (2 * j) *
        ∫ x, (‖x‖ : ℂ) ^ (2 * j : ℂ) * Complex.log ‖x‖ *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ)) x) +
      q * tStar V (2 * j) (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) := by
  have hE' : E = fun i => hilbertConst V • uStar V (b i) (-(finrank ℝ V : ℂ)) :=
    funext fun i => by
      ext φ
      rw [hE, hilbertDirac_fundamental_odd_dim_log hm, smul_apply, smul_eq_mul]
  rw [hE']
  exact isTemperedConvolutionSum_hilbertKernelStar_hilbertConst_smul_uStar b

/-- `⟨U*_{2k+1}, (−Δ)^{k+1+r}φ⟩_v = 0`: `(−k)_{k+1+r} = 0`. -/
theorem uStar_two_mul_add_one_negLaplacian_iterate (k r : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (2 * k + 1) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ) = 0 := by
  rw [uStar_negLaplacian_iterate, show (1 - (2 * (k : ℂ) + 1)) / 2 = -(k : ℂ) by ring,
    pochC_neg_natCast_eq_zero (by omega), mul_zero, zero_mul]

/-- **The logarithmic integral of `(−Δ)^{k+1+r}φ` against `⟨ω, v⟩`**:
`N(2k + 2)∫|x|^{2k+1} ln|x| ⟨ω, v⟩(−Δ)^{k+1+r}φ = −(4π)^{k+1+r}/2 (−1)ᵏ k! r! ⟨U*_{−2r−1}, φ⟩_v`,
the derivative in `s` at `2k + 1` of `uStar_negLaplacian_iterate`. -/
theorem integral_log_mul_inner_negLaplacian_iterate (k r : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ *
        (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ) x) =
      -(4 * π) ^ (k + 1 + r) / 2 * ((-1) ^ k * k.factorial * r.factorial) *
        uStar V v (-2 * r - 1) φ := by
  set n := k + 1 + r
  set ψ := (fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ
  have hd := finrank_pos_real (V := V)
  have hs0 : -(finrank ℝ V : ℝ) < (2 * (k : ℂ) + 1).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hA := hasDerivAt_uStar_apply v ψ hs0
  set R1 : ℂ → ℂ := fun s => ∏ j ∈ Finset.range k, ((j : ℂ) - (s - 1) / 2)
  set R2 : ℂ → ℂ := fun s => ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - (s - 1) / 2)
  have hP : ∀ s : ℂ, pochC ((1 - s) / 2) n = R1 s * ((k : ℂ) - (s - 1) / 2) * R2 s :=
    fun s => by
      rw [pochC_eq_prod_range, show ∏ j ∈ Finset.range n, ((1 - s) / 2 + j) =
        ∏ j ∈ Finset.range n, ((j : ℂ) - (s - 1) / 2) from
          Finset.prod_congr rfl fun j _ => by ring]
      simp only [n, R1, R2]
      rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hAB : ∀ s : ℂ, uStar V v s ψ = (4 * π) ^ n * (R1 s * ((k : ℂ) - (s - 1) / 2) * R2 s) *
      uStar V v (s - 2 * n) φ := fun s => by
    rw [uStar_negLaplacian_iterate, hP]
  have hR1 : DifferentiableAt ℂ R1 (2 * k + 1) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      ((differentiableAt_id.sub_const 1).div_const 2)
  have hR2 : DifferentiableAt ℂ R2 (2 * k + 1) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      ((differentiableAt_id.sub_const 1).div_const 2)
  have hL : HasDerivAt (fun s : ℂ => (k : ℂ) - (s - 1) / 2) (-(1 / 2)) (2 * k + 1) := by
    simpa using (((hasDerivAt_id (2 * (k : ℂ) + 1)).sub_const 1).div_const 2).const_sub (k : ℂ)
  have hT := (differentiable_uStar (V := V) v φ).comp (differentiable_id.sub_const (2 * (n : ℂ)))
  have hB := (((hR1.hasDerivAt.mul hL).mul hR2.hasDerivAt).const_mul ((4 * π : ℂ) ^ n)).mul
    (hT (2 * k + 1)).hasDerivAt
  rw [show (fun s => uStar V v s ψ) = fun s => (4 * π) ^ n * (R1 s * ((k : ℂ) - (s - 1) / 2) *
    R2 s) * uStar V v (s - 2 * n) φ from funext hAB] at hA
  have hu := hA.unique hB
  have hN0 : radialNormalizer V (2 * k + 1 + 1) ≠ 0 := by
    rw [show (2 * (k : ℂ) + 1 + 1) = 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      radialNormalizer_two_mul]
    exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
      pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
  have h0 : ∫ x, (‖x‖ : ℂ) ^ (2 * (k : ℂ) + 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x) = 0 := by
    have h1 := uStar_two_mul_add_one_negLaplacian_iterate (V := V) k r v φ
    rw [uStar_apply_of_lt _ hs0, radialDirFunctional_apply _ hs0] at h1
    rw [← (mul_eq_zero.1 h1).resolve_left hN0]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [h0, mul_zero, zero_add] at hu
  rw [hu]
  simp only [Pi.mul_apply, Function.comp_apply, id,
    show (k : ℂ) - (2 * k + 1 - 1) / 2 = 0 by ring, mul_zero, zero_mul, add_zero, zero_add]
  have e1 : R1 (2 * k + 1) = (-1) ^ k * k.factorial := by
    simp only [R1, show (2 * (k : ℂ) + 1 - 1) / 2 = k by ring]
    rw [show ∏ j ∈ Finset.range k, ((j : ℂ) - k) = pochC (-(k : ℂ)) k by
      rw [pochC_eq_prod_range]; exact Finset.prod_congr rfl fun j _ => by ring]
    exact pochC_neg_natCast_self k
  have e2 : R2 (2 * k + 1) = r.factorial := by
    simp only [R2]
    rw [show ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - (2 * k + 1 - 1) / 2) =
      ∏ i ∈ Finset.range r, ((i + 1 : ℕ) : ℂ) from Finset.prod_congr rfl fun i _ => by
        push_cast; ring, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [e1, e2, show (2 * (k : ℂ) + 1) - 2 * n = -2 * r - 1 by simp only [n]; push_cast; ring]
  ring

/-- **[BDeBDeS15, Proposition 2.2], odd `m = 2r + 1`, `N = m + 2j + 1` even**: `F_{m+2j+1} =
(p_{2j+1} ln r + q)U*_{2j+1}`, `p_{2j+1} = pOdd m j` the constant of Proposition 2.1, any `q`, has
`(−Δ)^{r+j+1}F_{m+2j+1} = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` in each direction `v`:
`⟨F_{m+2j+1}, (−Δ)^{r+j+1}φ⟩_v = −Γ((m + 1)/2)/π^{(m+1)/2} ⟨U*_{−m}, φ⟩_v`, the pairing written out,
`p N(2j + 2)∫|x|^{2j+1} ln|x| ⟨ω, v⟩χ + q⟨U*_{2j+1}, χ⟩_v`. -/
theorem hilbertPower_fundamental_odd_dim_log {r : ℕ} (hm : finrank ℝ V = 2 * r + 1) (j : ℕ)
    (q : ℂ) (v : V) (φ : 𝓢(V, ℂ)) :
    pOdd (finrank ℝ V) j * (radialNormalizer V (2 * j + 1 + 1) * ∫ x,
        (‖x‖ : ℂ) ^ (2 * j + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) x)) +
      q * uStar V v (2 * j + 1) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) =
        -(hilbertConst V * uStar V v (-(finrank ℝ V : ℂ)) φ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [uStar_two_mul_add_one_negLaplacian_iterate, mul_zero, add_zero,
    integral_log_mul_inner_negLaplacian_iterate,
    show (-2 * (r : ℂ) - 1) = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring,
    hilbertConst_of_finrank_eq hm]
  generalize uStar V v (-(finrank ℝ V : ℂ)) φ = U
  rw [pOdd, pZero, show finrank ℝ V - 1 = 2 * r by omega, show finrank ℝ V = 2 * r + 1 from hm]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have e : (-1 / (4 * (π : ℂ))) ^ j * (4 * π) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow, ← mul_pow, show -1 / (4 * (π : ℂ)) * (4 * π) * -1 = 1 by field_simp, one_pow]
  have e4 : (4 * (π : ℂ)) ^ r * π ^ (r + 1) = 2 ^ (2 * r) * π ^ (2 * r + 1) := by
    rw [mul_pow, mul_assoc, ← pow_add, show r + (r + 1) = 2 * r + 1 by ring, pow_mul]
    norm_num
  rw [show j + 1 + r = j + r + 1 by ring, pow_succ (-1 / (4 * (π : ℂ))) j, pow_add, pow_succ]
  field_simp
  linear_combination (-((4 * (π : ℂ)) ^ r * π ^ (r + 1)) * (4 * π * r.factorial * U)) * e -
    (4 * π * r.factorial * U) * e4

/-- **[BDeBDeS15, Proposition 2.2], odd `m = 2r + 1`, `N = m + 2j + 1` even, the scalar part as a
genuine convolution**: `^N H ∗ F_{m+2j+1} = −∑ᵢ 𝓗ᵢ ∗ (−Δ)^{r+j+1}F_{m+2j+1,i} = δ` for
`F_{m+2j+1} = (p_{2j+1} ln r + q)U*_{2j+1}`, any `q`: every family `E` with
`⟨Eᵢ, φ⟩ = −⟨F_{m+2j+1}, (−Δ)^{r+j+1}φ⟩ᵢ` (that is, `Eᵢ = −(−Δ)^{r+j+1}F_{m+2j+1,i}`) has
`∑ᵢ 𝓗ᵢ ∗ Eᵢ = δ`; the symbol of `𝓗(−Δ)^{N/2}` is `iω(2π|ξ|)^N`. -/
theorem isTemperedConvolutionSum_hilbertPower_fundamental_odd_dim {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hm : finrank ℝ V = 2 * r + 1) (j : ℕ) (q : ℂ)
    (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = -(pOdd (finrank ℝ V) j * (radialNormalizer V (2 * j + 1 + 1) *
        ∫ x, (‖x‖ : ℂ) ^ (2 * j + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) x)) +
      q * uStar V (b i) (2 * j + 1) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) := by
  have hE' : E = fun i => hilbertConst V • uStar V (b i) (-(finrank ℝ V : ℂ)) :=
    funext fun i => by
      ext φ
      rw [hE, hilbertPower_fundamental_odd_dim_log hm, neg_neg, smul_apply, smul_eq_mul]
  rw [hE']
  exact isTemperedConvolutionSum_hilbertKernelStar_hilbertConst_smul_uStar b

/-- **[BDeBDeS15, Proposition 2.2], odd `m = 2r + 1`, `N = m + 2j + 1` even, the bivector part**:
`𝓗ᵤ ∗ E_v = 𝓗_v ∗ Eᵤ`, both genuine convolutions, for `E_w = −(−Δ)^{r+j+1}F_{m+2j+1,w}`,
`F_{m+2j+1} = (p_{2j+1} ln r + q)U*_{2j+1}`, the pairing written out as in
`isTemperedConvolutionSum_hilbertPower_fundamental_odd_dim`. -/
theorem exists_isTemperedConvolution_hilbertPower_fundamental_odd_dim_comm {r : ℕ}
    (hm : finrank ℝ V = 2 * r + 1) (j : ℕ) (q : ℂ) (E : V → 𝓢'(V, ℂ))
    (hE : ∀ w (φ : 𝓢(V, ℂ)), E w φ = -(pOdd (finrank ℝ V) j * (radialNormalizer V (2 * j + 1 + 1) *
        ∫ x, (‖x‖ : ℂ) ^ (2 * j + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, w⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) x)) +
      q * uStar V w (2 * j + 1) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ))) (u v : V) :
    ∃ W, IsTemperedConvolution (hilbertKernelStar V u) (E v) W ∧
      IsTemperedConvolution (hilbertKernelStar V v) (E u) W := by
  have hd := finrank_pos_real (V := V)
  have hE' : ∀ w, E w = hilbertConst V • uStar V w (-(finrank ℝ V : ℂ)) := fun w => by
    ext φ
    rw [hE, hilbertPower_fundamental_odd_dim_log hm, neg_neg, smul_apply, smul_eq_mul]
  obtain ⟨W, h1, h2⟩ := exists_isTemperedConvolution_uStar_uStar_comm (V := V) u v
    (α := -(finrank ℝ V : ℂ)) (β := -(finrank ℝ V : ℂ))
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)
    (by simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]; linarith)
  refine ⟨hilbertConst V • (-hilbertConst V) • W, ?_, ?_⟩
  · rw [hE', hilbertKernelStar]; exact (h1.smul_left _).smul_right _
  · rw [hE', hilbertKernelStar]; exact (h2.smul_left _).smul_right _

end ClassicalAnalysis
