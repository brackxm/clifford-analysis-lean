/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.LogFourierTransform
public import ClassicalAnalysis.PotentialTheory.LogFundamental

/-!
# Convolution with the logarithmic fundamental solutions

[BDKDE04, §6.2] and [Bra24c, Definition 34] in even dimension `m = 2(j + 1)`: the fundamental
solutions of `∂ⁿ` with a logarithm as tempered distributions, `E_{m+2k} = (p_{2k} ln r + q_{2k})T*_{2k}`
and the vector kernel `E_{m+2k+1} = (p_{2k+1} ln r + q_{2k+1})U*_{2k+1}`, read in components, with the
constants (6.18) of `LogFundamental.lean`; `∂ⁿ(Eₙ ∗ T) = T` for genuine convolutions.

* `logFundamentalEven`, `logFundamentalOdd`, `logFundamentalEven_zero` — the kernels;
  `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r`;
* `negLaplacian_iterate_logFundamentalEven` — `∂^{m+2k}E_{m+2k} = (−Δ)^{m/2+k}E_{m+2k} = δ`;
* `lineDerivOp_logFundamentalEven_succ`, `lineDerivOp_logFundamentalEven_zero` — `E_{m+2k+1} = ∂E_{m+2k+2}`
  by the recurrence (6.19), and `E_{m−1} = ∂E_m`, `E_{m−1}` the kernel (39) of [Bra24c];
* `negLaplacian_iterate_eq_of_isTemperedConvolution_logFundamentalEven`,
  `logFundamentalOdd_isTemperedConvolution`, `fundamental_odd_top_isTemperedConvolution` —
  Definition 34 at `n = m + 2k`, `n = m + 2k + 1` and `n = m − 1`;
* `isTemperedConvolution_logFundamentalEven_delta`, `fundamental_logFundamentalOdd` — [Bra24c,
  p. 5319]: `Eₙ ∗ ∂ⁿδ = δ`, genuine, and `∂ⁿEₙ = δ` in components.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- **`∂_v ln r = N(0)⁻¹U*_{−1,v} = (2/a_d)U*_{−1,v}`** ([BDKDE04, §6.2], `neg_integral_log_mul_lineDerivOp`). -/
theorem lineDerivOp_logPowDist_zero (v : V) :
    ∂_{v} (logPowDist V 0) = (radialNormalizer V 0)⁻¹ • uStar V v (-1) := by
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, logPowDist_zero_apply, smul_apply,
    smul_eq_mul, neg_integral_log_mul_lineDerivOp, radialNormalizer, zero_add]
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  field_simp

/-! ## The logarithmic fundamental solutions, even dimension -/

variable (V) in
/-- **`E_{m+2k} = (p_{2k} ln r + q_{2k})T*_{2k}`** [BDKDE04, (6.17)], `m` even:
`p_{2k}N(2k) r^{2k} ln r + q_{2k}T*_{2k}`. -/
def logFundamentalEven (k : ℕ) : 𝓢'(V, ℂ) :=
  (pEven (finrank ℝ V) k * radialNormalizer V (2 * k)) • logPowDist V (2 * k) +
    qEven (finrank ℝ V) k • tStar V (2 * k)

variable (V) in
/-- **`E_{m+2k+1} = (p_{2k+1} ln r + q_{2k+1})U*_{2k+1}`** [BDKDE04, (6.16)], `m` even, in the
direction `v`: `p_{2k+1}N(2k + 2) r^{2k+1} ln r ⟨ω, v⟩ + q_{2k+1}U*_{2k+1,v}`. -/
def logFundamentalOdd (v : V) (k : ℕ) : 𝓢'(V, ℂ) :=
  (pOdd (finrank ℝ V) k * radialNormalizer V (2 * k + 1 + 1)) • logPowDirDist V v (2 * k + 1) +
    qOdd (finrank ℝ V) k • uStar V v (2 * k + 1)

/-- `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r`. -/
theorem logFundamentalEven_zero :
    logFundamentalEven V 0 = (-1 / (2 ^ (finrank ℝ V - 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma ((finrank ℝ V : ℂ) / 2))) • logPowDist V 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hP : (π : ℂ) ^ (finrank ℝ V) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_natCast]; ring_nf
  ext φ
  rw [logFundamentalEven, add_apply, smul_apply, smul_apply, (pEven_zero_qEven_zero _).2,
    smul_eq_mul, smul_eq_mul, zero_mul, add_zero, smul_apply, smul_eq_mul,
    (pEven_zero_qEven_zero _).1, radialNormalizer]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  congr 1
  rw [hP]
  field_simp

/-- **`∂^{m+2k}E_{m+2k} = δ`**, `m = 2(j + 1)`: `(−Δ)^{m/2+k}E_{m+2k} = δ`. -/
theorem negLaplacian_iterate_logFundamentalEven {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1))
    (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (logFundamentalEven V k) =
      TemperedDistribution.delta 0 := by
  ext φ
  rw [negLaplacian_iterate_apply, logFundamentalEven, add_apply, smul_apply, smul_apply,
    logPowDist_apply, TemperedDistribution.delta_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  have := fundamental_even_dim_log (V := V) hm k (qEven (finrank ℝ V) k) φ
  push_cast
  exact this

/-- **`E_{m+2k+1} = ∂E_{m+2k+2}`** in components, with the constants of [BDKDE04, (6.18)]:
`∂_v E_{m+2k+2} = E_{m+2k+1,v}`, by the recurrence (6.19). -/
theorem lineDerivOp_logFundamentalEven_succ (v : V) (k : ℕ) :
    ∂_{v} (logFundamentalEven V (k + 1)) = logFundamentalOdd V v k := by
  have hd := finrank_pos_real (V := V)
  have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have hN0 : radialNormalizer V ((2 * k + 1 + 1 : ℕ) : ℂ) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.natCast_re, Complex.natCast_re]; positivity)
  obtain ⟨hp, hq⟩ := pEven_qEven_succ (finrank ℝ V) k
  rw [logFundamentalEven, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
    LineDeriv.lineDerivOp_smul, h2, lineDerivOp_logPowDist_succ, lineDerivOp_tStar, logFundamentalOdd, hp, hq]
  ext ψ
  simp only [add_apply, smul_apply, smul_eq_mul]
  push_cast at hN0 ⊢
  have hk : (2 * (k : ℂ) + 1 + 1) ≠ 0 := by
    have : ((2 * k + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).succ_ne_zero
    exact_mod_cast this
  rw [show (2 * ((k : ℂ) + 1)) = 2 * k + 1 + 1 by ring,
    show (2 * (k : ℂ) + 1 + 1 - 1) = 2 * k + 1 by ring]
  field_simp
  ring

/-! ## Definition 34 with logarithmic kernels -/

/-- **`E_{m−1} = ∂E_m`** in components, `m = 2(j + 1)`: `∂_vE_m = E_{m−1,v}`,
`E_{m−1} = −Γ(m/2 − j)/(2^{2j+1}π^{m/2+j+1}) U*_{−m+2j+1}` the kernel (39) at `ℓ = j`. -/
theorem lineDerivOp_logFundamentalEven_zero {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (v : V) :
    ∂_{v} (logFundamentalEven V 0) =
      (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - j) *
        ((2 : ℂ) ^ (2 * j + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + j + 1))⁻¹)) •
          uStar V v (-(finrank ℝ V : ℂ) + 2 * j + 1) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 : (finrank ℝ V : ℂ) / 2 = ((j + 1 : ℕ) : ℂ) := by rw [hm]; push_cast; ring
  rw [logFundamentalEven_zero, LineDeriv.lineDerivOp_smul, lineDerivOp_logPowDist_zero, smul_smul,
    show -(finrank ℝ V : ℂ) + 2 * j + 1 = -1 by rw [hm]; push_cast; ring, radialNormalizer,
    zero_add, h2, show ((j + 1 : ℕ) : ℂ) - j = 1 by push_cast; ring, Complex.Gamma_one,
    Complex.cpow_natCast,
    show ((j + 1 : ℕ) : ℂ) + j + 1 = ((2 * j + 2 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
    hm, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  congr 1
  have hj : Complex.Gamma ((j + 1 : ℕ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  rw [show 2 * j + 2 = (j + 1) + (j + 1) by ring, pow_add]
  field_simp
  ring

/-- **[Bra24c, Definition 34], `n = m + 2k`, `m = 2(j + 1)`**: `∂^n(E_n ∗ T) = T` for a genuine
convolution `W = E_n ∗ T`, `E_n = (p_{2k} ln r + q_{2k})T*_{2k}` (`E_m` the multiple of `ln r`). -/
theorem negLaplacian_iterate_eq_of_isTemperedConvolution_logFundamentalEven {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) {T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution (logFundamentalEven V k) T W) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] W = T :=
  negLaplacian_iterate_eq_of_isTemperedConvolution (negLaplacian_iterate_logFundamentalEven hm k) h

/-- **[Bra24c, Definition 34], `n = m + 2k + 1`, `m = 2(j + 1)`**, in components:
`W = ∑ᵢeᵢ(E_{n,i} ∗ T)` with `E_n = (p_{2k+1} ln r + q_{2k+1})U*_{2k+1}`, given that
`E_{n+1} ∗ T` is genuine: `(−Δ)^{m/2+k}(−∑ᵢ∂ᵢWᵢ) = T`, `∂ᵢWⱼ = ∂ⱼWᵢ`. -/
theorem logFundamentalOdd_isTemperedConvolution {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ)
    {T U : 𝓢'(V, ℂ)} {W : ι → 𝓢'(V, ℂ)}
    (hU : IsTemperedConvolution (logFundamentalEven V (k + 1)) T U)
    (hW : ∀ i, IsTemperedConvolution (logFundamentalOdd V (b i) k) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i i', ∂_{b i} (W i') = ∂_{b i'} (W i) := by
  have hE := negLaplacian_iterate_logFundamentalEven (V := V) hm (k + 1)
  rw [show k + 1 + 1 + j = k + 1 + j + 1 by ring] at hE
  exact negLaplacian_iterate_sum_eq_of_isTemperedConvolution b hE
    (fun i => lineDerivOp_logFundamentalEven_succ (b i) k) hU hW

/-- **[Bra24c, Definition 34], `n = m − 1`, `m = 2(j + 1)`**, in components: `W = ∑ᵢeᵢ(E_{m−1,i} ∗ T)`,
given that `E_m ∗ T` is genuine, `E_m` the multiple of `ln r`: `(−Δ)ʲ(−∑ᵢ∂ᵢWᵢ) = T`,
`∂ᵢWⱼ = ∂ⱼWᵢ`. -/
theorem fundamental_odd_top_isTemperedConvolution {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) {T U : 𝓢'(V, ℂ)}
    {W : ι → 𝓢'(V, ℂ)} (hU : IsTemperedConvolution (logFundamentalEven V 0) T U)
    (hW : ∀ i, IsTemperedConvolution ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - j) *
        ((2 : ℂ) ^ (2 * j + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + j + 1))⁻¹)) •
          uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * j + 1)) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i i', ∂_{b i} (W i') = ∂_{b i'} (W i) := by
  have hE := negLaplacian_iterate_logFundamentalEven (V := V) hm 0
  rw [show 0 + 1 + j = j + 1 by ring] at hE
  exact negLaplacian_iterate_sum_eq_of_isTemperedConvolution b hE
    (fun i => lineDerivOp_logFundamentalEven_zero hm (b i)) hU hW

/-- **[Bra24c, p. 5319], `n = m + 2k`**: `E_n ∗ ∂ⁿδ = δ`, genuine, and `∂ⁿE_n = δ`. -/
theorem isTemperedConvolution_logFundamentalEven_delta {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1))
    (k : ℕ) :
    IsTemperedConvolution (logFundamentalEven V k)
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (TemperedDistribution.delta 0))
      (TemperedDistribution.delta 0) := by
  have := isTemperedConvolution_negLaplacian_iterate_delta (logFundamentalEven V k) (k + 1 + j)
  rwa [negLaplacian_iterate_logFundamentalEven hm k] at this

/-- **[Bra24c, p. 5319], `n = m + 2k + 1`**: `∂ⁿE_n = δ` in components, the scalar part
`(−Δ)^{m/2+k}(−∑ᵢ∂ᵢE_{n,i}) = δ` and `∂_uE_{n,v} = ∂_vE_{n,u}`. -/
theorem fundamental_logFundamentalOdd {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (-∑ i, ∂_{b i} (logFundamentalOdd V (b i) k)) =
        TemperedDistribution.delta 0 ∧
      ∀ u v : V, ∂_{u} (logFundamentalOdd V v k) = ∂_{v} (logFundamentalOdd V u k) := by
  have hE := negLaplacian_iterate_logFundamentalEven (V := V) hm (k + 1)
  rw [show k + 1 + 1 + j = k + 1 + j + 1 by ring] at hE
  exact fundamental_odd_of_lineDerivOp (K := fun v => logFundamentalOdd V v k) b hE
    fun v => lineDerivOp_logFundamentalEven_succ v k

end ClassicalAnalysis
