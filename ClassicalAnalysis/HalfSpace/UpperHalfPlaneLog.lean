/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialClosedForms
public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithm in the upper half-plane and its boundary values

Clifford-free.  [BDeBDeS14, §1]: the properties (i)–(v) of `ln z` in `ℂ₊` that the chain of
potentials generalizes.

* `differentiableOn_log_upperHalfPlane`, `arg_eq_pi_div_two_sub_arctan` — `ln z` holomorphic in
  `ℂ₊`, `arg z = π/2 − arctan(x/y)`;
* `integral_log_norm_mul_laplacian` — `Δ(ln|z|/(2π)) = δ` in `ℂ`;
* `hasDerivAt_log_upperHalfPlane`, `hasDerivAt_log_add_real`, `hasDerivAt_log_add_real_mul_I` —
  `d/dz ln z = ∂ₓ ln z = (−i∂_y) ln z = 1/z`;
* `hasDerivAt_log_norm_x`, …, `hasDerivAt_arg_y` — the Cauchy–Riemann system of `ln r`, `arg z`,
  with the Poisson kernel and its conjugate, `D(2 ln r) = D(2i arg z) = 1/z`;
* on the line `ℝ = EuclideanSpace ℝ (Fin 1)`, with `Pv 1/x = U*_{−1}`: the limit
  `1/z → Pv 1/x − iπδ` (`tendsto_integral_inv_upperHalfPlane`), `∂ ln|x| = Pv 1/x`
  (`neg_integral_log_mul_deriv_line`), and the Hilbert pairs `H[πδ] = Pv 1/x`,
  `H[Pv 1/x] = −πδ` as genuine convolutions, `H = (1/π)Pv 1/x ∗`
  (`isTemperedConvolution_hilbert_delta_line`, `isTemperedConvolution_hilbert_pv_line`), the
  printed `H[Pv 1/x] = πδ` refuted;
* on `ℝ`: `ln z → ln|x| + iπY(−x)` (`tendsto_integral_log_upperHalfPlane`) and `∂ₓ(πY(−x)) = −πδ`
  (`neg_integral_heaviside_mul_deriv`); in `ℂ`, `D(1/(πz)) = δ` (`neg_integral_inv_mul_conjCR`),
  from `∂_v ln|z| = ⟨z, v⟩/|z|²` and `Δ ln|z| = 2πδ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Complex
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

/-! ## (i)–(iv): holomorphy, the fundamental solution, the derivative, Cauchy–Riemann -/

/-- **`ln z` is holomorphic in `ℂ₊`.** -/
theorem differentiableOn_log_upperHalfPlane :
    DifferentiableOn ℂ Complex.log {z : ℂ | 0 < z.im} := fun _ hz =>
  (Complex.hasStrictDerivAt_log (Or.inr (ne_of_gt hz))).hasDerivAt.differentiableAt.differentiableWithinAt

/-- **`arg z = π/2 − arctan(x/y)`** for `y > 0`. -/
theorem arg_eq_pi_div_two_sub_arctan {z : ℂ} (hz : 0 < z.im) :
    Complex.arg z = π / 2 - Real.arctan (z.re / z.im) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Complex.arg_of_im_pos hz, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin]
  congr 2
  have h1 : 1 + (z.re / z.im) ^ 2 = (‖z‖ / z.im) ^ 2 := by
    rw [div_pow, div_pow, hsq]; field_simp; ring
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

/-- **(ii) `Δ(ln|z|/(2π)) = δ`** in `ℂ`: `∫ ln|z| Δφ = 2πφ(0)`. -/
theorem integral_log_norm_mul_laplacian (φ : 𝓢(ℂ, ℂ)) :
    ∫ z, Complex.log ‖z‖ * (Δ φ) z = 2 * π * φ 0 := by
  have h := fundamental_even_dim_m (V := ℂ) (j := 0) (by simp) φ
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, zero_add, Function.iterate_one] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 : ∫ z, Complex.log ‖z‖ * (-Δ φ) z = -∫ z, Complex.log ‖z‖ * (Δ φ) z := by
    rw [← integral_neg]; congr 1; funext z; simp [mul_neg]
  rw [h2] at h
  norm_num at h
  field_simp at h
  linear_combination h

/-- **(iii) `d/dz ln z = 1/z`** in `ℂ₊`. -/
theorem hasDerivAt_log_upperHalfPlane {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt Complex.log z⁻¹ z :=
  (Complex.hasStrictDerivAt_log (Or.inr (ne_of_gt hz))).hasDerivAt

/-- **`∂ₓ ln z = 1/z`** in `ℂ₊`. -/
theorem hasDerivAt_log_add_real {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun t : ℝ => Complex.log (z + t)) z⁻¹ 0 := by
  have h1 := (hasDerivAt_log_upperHalfPlane (z := z + id ((0 : ℝ) : ℂ)) (by simpa using hz)).comp
    ((0 : ℝ) : ℂ) ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_add z)
  simpa using h1.comp_ofReal

/-- **`(−i∂_y) ln z = 1/z`** in `ℂ₊`. -/
theorem hasDerivAt_log_add_real_mul_I {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun t : ℝ => Complex.log (z + t * I)) (I * z⁻¹) 0 := by
  have h1 := (hasDerivAt_log_upperHalfPlane (z := z + id ((0 : ℝ) : ℂ) * I)
    (by simpa using hz)).comp ((0 : ℝ) : ℂ) (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const I).const_add z)
  simpa [mul_comm] using h1.comp_ofReal

/-- **(iv) `∂ₓ ln r = x/(x² + y²)`**. -/
theorem hasDerivAt_log_norm_x (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log √(x ^ 2 + y ^ 2)) (x / (x ^ 2 + y ^ 2)) x := by
  have hu : 0 < x ^ 2 + y ^ 2 := by positivity
  have h := (((hasDerivAt_pow 2 x).add_const (y ^ 2)).sqrt hu.ne').log
    (Real.sqrt_pos.2 hu).ne'
  convert h using 1
  have := Real.sqrt_pos.2 hu
  have hsq := Real.sq_sqrt hu.le
  field_simp
  rw [hsq]; ring

/-- **`∂_y ln r = y/(x² + y²)`**. -/
theorem hasDerivAt_log_norm_y {x : ℝ} (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log √(x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) y := by
  have hu : 0 < x ^ 2 + y ^ 2 := by positivity
  have h := (((hasDerivAt_pow 2 y).const_add (x ^ 2)).sqrt hu.ne').log
    (Real.sqrt_pos.2 hu).ne'
  convert h using 1
  have := Real.sqrt_pos.2 hu
  have hsq := Real.sq_sqrt hu.le
  field_simp
  rw [hsq]; ring

/-- **`∂ₓ arg z = −y/(x² + y²)`**, `arg z = π/2 − arctan(x/y)`. -/
theorem hasDerivAt_arg_x (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ => π / 2 - Real.arctan (x / y)) (-(y / (x ^ 2 + y ^ 2))) x := by
  have h := ((hasDerivAt_id' x).div_const y).arctan.const_sub (π / 2)
  convert h using 1
  field_simp
  ring_nf

/-- **`∂_y arg z = x/(x² + y²)`**. -/
theorem hasDerivAt_arg_y {x : ℝ} (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => π / 2 - Real.arctan (x / y)) (x / (x ^ 2 + y ^ 2)) y := by
  have h := ((hasDerivAt_const y x).div (hasDerivAt_id' y) hy).arctan.const_sub (π / 2)
  convert h using 1
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **`D(2 ln r) = D(2i arg z) = 1/z`**, `D = ½(∂ₓ − i∂_y)`: `½(2x/r² − i·2y/r²) =
½(2i(−y/r²) − i·2i·x/r²) = 1/z`. -/
theorem conjCR_log_norm_eq_inv {x y : ℝ} (hy : y ≠ 0) :
    (1 / 2 : ℂ) * (2 * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * (2 * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) =
        ((x : ℂ) + y * I)⁻¹ ∧
      (1 / 2 : ℂ) * (2 * I * ((-(y / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) -
        I * (2 * I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) = ((x : ℂ) + y * I)⁻¹ := by
  have hu : (x : ℂ) + y * I ≠ 0 := fun h => hy (by simpa using congrArg Complex.im h)
  have hr : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) = ((x : ℂ) + y * I) * ((x : ℂ) - y * I) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hr0 : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hinv : ((x : ℂ) - y * I) * (((x ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) = ((x : ℂ) + y * I)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast
    field_simp
    linear_combination (-(y : ℂ) ^ 2) * I_sq
  rw [← hinv]
  push_cast
  constructor
  · field_simp
  · field_simp
    linear_combination (-(x : ℂ)) * I_sq

/-! ## (v): the boundary values on the line -/

set_option hygiene false in
local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-- `Pv 1/x`: the normalized `U*_{−1}` of the line. -/
abbrev pvInvLine : 𝓢'(𝔼₁, ℂ) := uStar 𝔼₁ (EuclideanSpace.single 0 1) (-1)

/-- `b_{−1} = −(1/π) Pv 1/x` on the line. -/
theorem chainDistB_neg_one_line : chainDistB (m := 1) (-1) 0 0 = (-(1 / π : ℂ)) • pvInvLine := by
  rw [chainDistB_zero_eq_uStar (by norm_num)]
  congr 1
  · rw [radialNormalizer]
    simp only [finrank_euclideanSpace_fin]
    norm_num
  · norm_num

/-- `‖x‖² = x₀²` on the line. -/
theorem norm_sq_line (x : 𝔼₁) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs]

/-- **`1/z → Pv 1/x − iπδ`** as `y → 0+`, against Schwartz functions. -/
theorem tendsto_integral_inv_upperHalfPlane (φ : 𝓢(𝔼₁, ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : 𝔼₁, (((x 0 : ℂ) + y * I)⁻¹) * φ x) (𝓝[>] 0)
      (𝓝 (pvInvLine φ - π * I * φ 0)) := by
  have hPA := isPowerSymbol_chainA (m := 1) (k := -1) (by norm_num) le_rfl
  have hPB := isPowerSymbol_chainB (m := 1) (k := -1) (by norm_num) le_rfl 0
  have hA := tendsto_integral_halfSpaceExt_mul hPA φ
  have hB := tendsto_integral_halfSpaceExt_mul hPB φ
  rw [← chainDistA, chainDistA_neg_one_zero_eq_delta one_pos, TemperedDistribution.delta_apply]
    at hA
  rw [← chainDistB, chainDistB_neg_one_line] at hB
  have hlim := (hB.const_mul (-(π : ℂ))).sub (hA.const_mul ((π : ℂ) * I))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show pvInvLine φ - π * I * φ 0 = -(π : ℂ) * (((-(1 / π : ℂ)) • pvInvLine) φ) -
    (π * I) * φ 0 by simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have iA := (isFunctionDist_symbolDist_halfSpaceExt hPA hy).integrable φ
  have iB := (isFunctionDist_symbolDist_halfSpaceExt hPB hy).integrable φ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (iB.const_mul _) (iA.const_mul _)]
  have hy' : (0 : ℝ) < y := hy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have eA : halfSpaceExt (fun ξ : 𝔼₁ => expC 0 ξ * chainSymbol (-1) ξ) (x, y) =
      chainKernelA (-1) (x, y) := by
    simp only [chainKernelA, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have eB : halfSpaceExt (fun ξ : 𝔼₁ => expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ))
      (x, y) = chainKernelB (-1) 0 (x, y) := by
    simp only [chainKernelB, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hx2 := norm_sq_line x
  have hu : 0 < y ^ 2 + x 0 ^ 2 := by positivity
  have hz : (x 0 : ℂ) + y * I ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  rw [eA, eB, chainKernelA_neg_one hy, chainKernelB_neg_one hy, halfSpacePoisson_eq_rpow,
    halfSpaceConjPoisson, hx2]
  simp only [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one,
    Real.rpow_neg_one, Real.Gamma_one]
  have hr0 : (y : ℂ) ^ 2 + (x 0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hu.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The Fourier symbol of `b_{−1}` on the line, `iξ/|ξ|`. -/
theorem isFunctionDist_fourier_chainDistB_neg_one_line :
    IsFunctionDist (𝓕 (chainDistB (m := 1) (-1) 0 0))
      (fun ξ : 𝔼₁ => expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ)) :=
  isFunctionDist_fourier_chainDistB (by norm_num) le_rfl 0

/-- `(iξ/|ξ|)² = −1` for `ξ ≠ 0`. -/
theorem chainSymbol_line_sq {ξ : 𝔼₁} (hξ : ξ ≠ 0) :
    (expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ)) ^ 2 = -1 := by
  have hn := norm_pos_iff.2 hξ
  have h2 := norm_sq_line ξ
  rw [chainSymbol_neg_one, rieszCoordSymbol_apply]
  simp only [expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have : ((ξ 0 / ‖ξ‖ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, div_pow, ← h2, div_self (by positivity), Complex.ofReal_one]
  linear_combination (-1 : ℂ) * this + ((ξ 0 / ‖ξ‖ : ℝ) : ℂ) ^ 2 * I_sq

/-- `|iξ/|ξ|| ≤ 1`. -/
theorem norm_chainSymbol_line_le (ξ : 𝔼₁) :
    ‖expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ)‖ ≤ 1 := by
  rw [chainSymbol_neg_one, rieszCoordSymbol_apply]
  simp only [expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, norm_neg,
    norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn := norm_pos_iff.2 hξ
    rw [abs_div, abs_norm, div_le_one hn]
    have h2 := norm_sq_line ξ
    nlinarith [abs_nonneg (ξ 0), sq_abs (ξ 0)]

/-- `Pv 1/x = −π b_{−1}`. -/
theorem pvInvLine_eq : pvInvLine = (-(π : ℂ)) • chainDistB (m := 1) (-1) 0 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [chainDistB_neg_one_line, smul_smul]
  field_simp
  simp

/-- **`H[Pv 1/x] = −πδ`**, `H = (1/π)Pv 1/x ∗`, a genuine convolution. -/
theorem isTemperedConvolution_hilbert_pv_line :
    IsTemperedConvolution ((1 / π : ℂ) • pvInvLine) pvInvLine
      ((-(π : ℂ)) • TemperedDistribution.delta (0 : 𝔼₁)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hg := isFunctionDist_fourier_chainDistB_neg_one_line
  have hm := hg.locallyIntegrable.aestronglyMeasurable
  rw [pvInvLine_eq, smul_smul]
  unfold IsTemperedConvolution
  simp only [FourierTransform.fourier_smul]
  refine isTemperedProduct_of_functions (hg.smul _) (hg.smul _)
    (fun φ => φ.integrable.bdd_mul ((hm.const_mul _).mul (hm.const_mul _)) (c := π)
      (Eventually.of_forall fun ξ => ?_)) ?_
  · have h1 := norm_chainSymbol_line_le ξ
    have h0 := norm_nonneg (expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ))
    have c1 : ‖(1 / π : ℂ)‖ * ‖(-π : ℂ)‖ = 1 := by
      rw [← norm_mul, show (1 / π * -π : ℂ) = -1 by field_simp]; simp
    have c2 : ‖(-π : ℂ)‖ = π := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pi_pos]
    rw [norm_mul, norm_mul, norm_mul, norm_mul (-(π : ℂ)), c1, c2]
    nlinarith [mul_le_mul h1 h1 h0 zero_le_one, pi_pos]
  · refine (isFunctionDist_fourier_delta_zero.smul _).congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have := chainSymbol_line_sq hξ
    show _ = _
    field_simp
    linear_combination -this

/-- **`H[πδ] = Pv 1/x`**, a genuine convolution. -/
theorem isTemperedConvolution_hilbert_delta_line :
    IsTemperedConvolution ((1 / π : ℂ) • pvInvLine)
      ((π : ℂ) • TemperedDistribution.delta (0 : 𝔼₁)) pvInvLine := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hg := isFunctionDist_fourier_chainDistB_neg_one_line
  have hm := hg.locallyIntegrable.aestronglyMeasurable
  rw [pvInvLine_eq, smul_smul]
  unfold IsTemperedConvolution
  simp only [FourierTransform.fourier_smul]
  refine isTemperedProduct_of_functions (hg.smul _) (isFunctionDist_fourier_delta_zero.smul _)
    (fun φ => φ.integrable.bdd_mul ((hm.const_mul _).mul aestronglyMeasurable_const) (c := π)
      (Eventually.of_forall fun ξ => ?_)) ?_
  · have h1 := norm_chainSymbol_line_le ξ
    have h0 := norm_nonneg (expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ))
    have c1 : ‖(1 / π : ℂ)‖ * ‖(-π : ℂ)‖ = 1 := by
      rw [← norm_mul, show (1 / π * -π : ℂ) = -1 by field_simp]; simp
    have c2 : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
    rw [norm_mul, norm_mul, norm_mul, norm_mul (π : ℂ) 1, norm_one, mul_one, c1,
      c2]
    nlinarith [pi_pos]
  · refine (hg.smul _).congr_ae (Eventually.of_forall fun ξ => ?_)
    show _ = _
    field_simp

theorem pvInvLine_ne_zero : pvInvLine ≠ 0 := fun h => by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh : chainDistB (m := 1) (-1) 0 0 = 0 := by
    rw [pvInvLine_eq] at h; exact (smul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hπ)
  have hg := isFunctionDist_fourier_chainDistB_neg_one_line
  have h0 : 𝓕 (0 : 𝓢'(𝔼₁, ℂ)) = 0 := by
    simp
  rw [hh, h0] at hg
  have hz : IsFunctionDist (0 : 𝓢'(𝔼₁, ℂ)) fun _ => (0 : ℂ) := fun φ => by
    refine ⟨?_, ?_⟩ <;> simp
  obtain ⟨ξ, hξ, hξ0⟩ := ((hg.ae_eq hz).and (Measure.ae_ne volume 0)).exists
  have := chainSymbol_line_sq hξ0
  simp only at hξ
  rw [hξ] at this
  norm_num at this

/-- **The printed `H[Pv 1/x] = πδ` fails**: the convolution is `−πδ`. -/
theorem not_isTemperedConvolution_hilbert_pv_line_printed :
    ¬ IsTemperedConvolution ((1 / π : ℂ) • pvInvLine) pvInvLine
      ((π : ℂ) • TemperedDistribution.delta (0 : 𝔼₁)) := fun h => by
  have := IsTemperedConvolution.unique h isTemperedConvolution_hilbert_pv_line
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h3 := congrArg (fun T : 𝓢'(𝔼₁, ℂ) => T (bumpSchwartz 𝔼₁ 0)) this
  simp only [FunLike.coe_smul, Pi.smul_apply, TemperedDistribution.delta_apply,
    bumpSchwartz_eq_one (show (0 : 𝔼₁) ∈ Metric.ball 0 (1 / 2) by simp), smul_eq_mul,
    mul_one] at h3
  exact hπ (by linear_combination h3 / 2)

/-- **The printed `H[πY(−x)] = ln|x|`, read through the derivative, fails**: `∂(πY(−x)) = −πδ`,
`∂ ln|x| = Pv 1/x`, and `H[−πδ] = −Pv 1/x`. -/
theorem not_isTemperedConvolution_hilbert_heaviside_line_printed :
    ¬ IsTemperedConvolution ((1 / π : ℂ) • pvInvLine)
      ((-(π : ℂ)) • TemperedDistribution.delta (0 : 𝔼₁)) pvInvLine := fun h => by
  have h' := isTemperedConvolution_hilbert_delta_line.smul_right (-1)
  rw [smul_smul, neg_one_mul] at h'
  have := IsTemperedConvolution.unique h h'
  refine pvInvLine_ne_zero (ContinuousLinearMap.ext fun φ => ?_)
  have h3 := congrArg (fun T : 𝓢'(𝔼₁, ℂ) => T φ) this
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
  show pvInvLine φ = 0
  linear_combination h3 / 2

/-- **`∂ ln|x| = Pv 1/x`** on the line: `−∫ ln|x| φ′ = ⟨Pv 1/x, φ⟩`. -/
theorem neg_integral_log_mul_deriv_line (φ : 𝓢(𝔼₁, ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : 𝔼₁)} φ) x =
      pvInvLine φ := by
  rw [neg_integral_log_mul_lineDerivOp, finrank_euclideanSpace_fin, Nat.cast_one,
    show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Complex.ofReal_cpow pi_pos.le]
  have : (π : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  field_simp

/-- **`t Pv 1/t = 1`** on the line: `⟨Pv 1/x, x φ⟩ = ∫ φ`. -/
theorem pvInvLine_coord_smul (φ : 𝓢(𝔼₁, ℂ)) :
    pvInvLine (SchwartzMap.smulLeftCLM ℂ (fun x : 𝔼₁ => (x 0 : ℂ)) φ) = ∫ x, φ x := by
  have hg : Function.HasTemperateGrowth (fun x : 𝔼₁ => (x 0 : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 1))).hasTemperateGrowth
  set ψ := SchwartzMap.smulLeftCLM ℂ (fun x : 𝔼₁ => (x 0 : ℂ)) φ
  have hψ : ∀ x, ψ x = (x 0 : ℂ) * φ x := fun x => by
    simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  have h1 := tendsto_integral_inv_upperHalfPlane ψ
  rw [hψ, show ((0 : 𝔼₁) 0 : ℂ) = 0 by simp, zero_mul, mul_zero, sub_zero] at h1
  have hz : ∀ (x : 𝔼₁) {y : ℝ}, 0 < y → (x 0 : ℂ) + y * I ≠ 0 := fun x y hy h =>
    hy.ne' (by simpa using congrArg Complex.im h)
  have h2 : Tendsto (fun y : ℝ => ∫ x : 𝔼₁, ((x 0 : ℂ) + y * I)⁻¹ * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖) ?_ ?_
      φ.integrable.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (((continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous)).add
        continuous_const).inv₀ fun x => hz x hy).mul ψ.continuous |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine Eventually.of_forall fun x => ?_
      rw [hψ, ← mul_assoc, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (hz x hy))]
      have := Complex.abs_re_le_norm ((x 0 : ℂ) + y * I)
      simpa using this
    · filter_upwards [Measure.ae_ne volume (0 : 𝔼₁)] with x hx
      have hx0 : (x 0 : ℂ) ≠ 0 := fun h => hx (by
        have h2 := norm_sq_line x
        rw [show x 0 = 0 by exact_mod_cast h] at h2
        simpa using h2)
      have hc : ContinuousAt (fun y : ℝ => ((x 0 : ℂ) + y * I)⁻¹ * ψ x) 0 :=
        ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt.inv₀
          (by simpa using hx0)).mul continuousAt_const
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hψ x, ofReal_zero, zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul,
        ← hψ x] at h
  exact tendsto_nhds_unique h1 h2

/-! ## (v): the logarithm and the Heaviside function on the real line -/

/-- A Schwartz function on the line tends to `0` at `−∞`. -/
theorem tendsto_atBot_schwartz (φ : 𝓢(ℝ, ℂ)) : Tendsto φ atBot (𝓝 0) :=
  φ.tendsto_cocompact.mono_left atBot_le_cocompact

/-- **`∂ₓ(πY(−x)) = −πδ`**: `−∫ πY(−x) φ′ = −πφ(0)`. -/
theorem neg_integral_heaviside_mul_deriv (φ : 𝓢(ℝ, ℂ)) :
    -∫ x : ℝ, (if x < 0 then (π : ℂ) else 0) * deriv φ x = -(π : ℂ) * φ 0 := by
  have hd : Integrable (deriv φ) := by
    have := (SchwartzMap.derivCLM ℝ ℂ φ).integrable (μ := volume)
    rwa [show ⇑(SchwartzMap.derivCLM ℝ ℂ φ) = deriv φ from
      funext (SchwartzMap.derivCLM_apply ℝ φ)] at this
  have hI : ∫ x in Iic (0 : ℝ), deriv φ x = φ 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto φ.continuous.continuousWithinAt
      (fun x _ => (φ.differentiableAt).hasDerivAt) hd.integrableOn (tendsto_atBot_schwartz φ)
  have h1 : (fun x : ℝ => (if x < 0 then (π : ℂ) else 0) * deriv φ x) =
      (Iio (0 : ℝ)).indicator (fun x => (π : ℂ) * deriv φ x) := by
    funext x; by_cases hx : x < 0 <;> simp [Set.indicator, hx]
  rw [h1, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_const_mul, hI]
  ring

/-- **`ln z → ln|x| + iπY(−x)`** as `y → 0+`, against Schwartz functions on the line. -/
theorem tendsto_integral_log_upperHalfPlane (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, Complex.log (x + y * I) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (π : ℂ) * I else 0) * φ x)) := by
  have hslit : ∀ x y : ℝ, 0 < y → (x : ℂ) + y * I ∈ slitPlane := fun x y hy =>
    Or.inr (by simp [hy.ne'])
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * ‖φ x‖) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((Continuous.clog (by fun_prop) fun x => hslit x y hy).mul
      φ.continuous).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    have hax : 0 < |x| := abs_pos.2 hx
    set z : ℂ := x + y * I
    have hz1 : |x| ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z; simpa [z] using this
    have hz2 : ‖z‖ ≤ |x| + 1 := by
      calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ ≤ |x| + 1 := by simp [abs_of_pos hy.1, hy.2.le]
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hax hz1
    have hl1 : Real.log |x| ≤ Real.log ‖z‖ := Real.log_le_log hax hz1
    have hl2 : Real.log ‖z‖ ≤ |x| := by
      have := Real.log_le_sub_one_of_pos hzpos; linarith
    have hla := abs_log_le_two_mul_rpow_add _ hax.le
    have hlog : ‖Complex.log z‖ ≤ 2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
      have := Complex.abs_arg_le_pi z
      have hr : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg x) _
      have hab := abs_le.1 hla
      have : |Real.log ‖z‖| ≤ 2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| := by
        rw [abs_le]; constructor <;> linarith [hab.1, abs_nonneg x]
      linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
  · have hA := (integrable_norm_rpow_mul_schwartz φ (σ := -(1 / 2 : ℝ)) (by simp; norm_num))
    have hB := (integrable_norm_rpow_mul_schwartz φ (σ := 1) (by simp))
    refine (((hA.const_mul 2).add (hB.const_mul 2)).add (φ.integrable.norm.const_mul π)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, Real.rpow_one]
    ring
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    refine Tendsto.mul_const _ ?_
    have hcont : Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun y : ℝ => (x : ℂ) + y * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hlim := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := (x : ℂ)) (by simpa using hneg) (by simp)
      have h2 : Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hcont, by
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp [le_of_lt hy]⟩
      have hv : (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (π : ℂ) * I else 0) =
          ((Real.log ‖(x : ℂ)‖ : ℝ) : ℂ) + π * I := by
        simp only [hneg, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      rw [hv]; exact hlim.comp h2
    · have hlim := (continuousAt_clog (x := (x : ℂ)) (Or.inl (by simpa using hpos))).tendsto
      have hv : (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (π : ℂ) * I else 0) =
          Complex.log (x : ℂ) := by
        simp only [not_lt.2 hpos.le, ↓reduceIte, add_zero, abs_of_pos hpos]
        rw [Complex.ofReal_log hpos.le]
      rw [hv]; exact hlim.comp hcont

/-! ## (iii): `D(1/(πz)) = δ` -/

/-- `ln|z| ψ` is integrable for a Schwartz `ψ` on `ℂ`. -/
theorem integrable_log_norm_mul_schwartz (ψ : 𝓢(ℂ, ℂ)) :
    Integrable fun z : ℂ => Complex.log ‖z‖ * ψ z := by
  have hA := integrable_norm_rpow_mul_schwartz ψ (σ := -(1 / 2 : ℝ)) (by simp; norm_num)
  have hB := integrable_norm_rpow_mul_schwartz ψ (σ := 1) (by simp; norm_num)
  refine ((hA.const_mul 2).add hB).mono'
    (((Complex.measurable_log.comp (Complex.measurable_ofReal.comp measurable_norm)).mul
      ψ.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, ← Complex.ofReal_log (norm_nonneg z), Complex.norm_real, Real.norm_eq_abs]
  simp only [Pi.add_apply, Real.rpow_one]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have := abs_log_le_two_mul_rpow_add _ (norm_nonneg z)
    have := norm_nonneg (ψ z)
    nlinarith

/-- The kernel `⟨z, v⟩/|z|²` of `U*_{−1}` in `ℂ`. -/
abbrev planeKernel (v : ℂ) (z : ℂ) : ℂ := (‖z‖ : ℂ) ^ (-1 : ℂ) * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ)

theorem integrable_planeKernel_mul (v : ℂ) (ψ : 𝓢(ℂ, ℂ)) :
    Integrable fun z => planeKernel v z * ψ z := by
  have h := isFunctionDist_uStar (V := ℂ) v (s := -1) (by simp)
  have h2 := (h ψ).1
  have hN : radialNormalizer ℂ (-1 + 1) = π := by
    rw [radialNormalizer, Complex.finrank_real_complex]
    norm_num
  rw [hN] at h2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simpa [mul_assoc, hπ] using h2.const_mul (π⁻¹ : ℂ)

/-- **`∂_v ln|z| = ⟨z, v⟩/|z|²`** in `ℂ`: `−∫ ln|z| ∂_vψ = ∫ (⟨z, v⟩/|z|²) ψ`. -/
theorem neg_integral_log_mul_lineDerivOp_plane (v : ℂ) (ψ : 𝓢(ℂ, ℂ)) :
    -∫ z, Complex.log ‖z‖ * (∂_{v} ψ) z = ∫ z, planeKernel v z * ψ z := by
  rw [neg_integral_log_mul_lineDerivOp, ((isFunctionDist_uStar (V := ℂ) v (s := -1)
    (by simp)) ψ).2, Complex.finrank_real_complex]
  have hN : radialNormalizer ℂ (-1 + 1) = π := by
    rw [radialNormalizer, Complex.finrank_real_complex]
    norm_num
  rw [hN, ← integral_const_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hc : (2 / (2 * (π : ℂ) ^ (((2 : ℕ) : ℂ) / 2) / Complex.Gamma (((2 : ℕ) : ℂ) / 2))) * π = 1 := by
    rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one, Complex.Gamma_one]
    field_simp
  congr 1; funext z
  simp only [planeKernel]
  linear_combination ((‖z‖ : ℂ) ^ (-1 : ℂ) * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ) * ψ z) * hc

/-- `1/z = ⟨z, 1⟩/|z|² − i⟨z, i⟩/|z|²`. -/
theorem inv_eq_planeKernel (z : ℂ) : z⁻¹ = planeKernel 1 z - I * planeKernel I z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [planeKernel]
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, z = a + b * I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  have hre : ((a : ℂ) + b * I).re = a := by simp
  have him : ((a : ℂ) + b * I).im = b := by simp
  have hn : (‖(a : ℂ) + b * I‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz).ne'
  have hz2 : (‖(a : ℂ) + b * I‖ : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, hre, him]; push_cast; ring
  have h1 : ⟪(a : ℂ) + b * I, (1 : ℂ)⟫_ℝ = a := by simp [Complex.inner]
  have h2 : ⟪(a : ℂ) + b * I, I⟫_ℝ = b := by simp [Complex.inner]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  simp only [planeKernel, Complex.cpow_neg_one, h1, h2]
  push_cast
  field_simp
  rw [hz2]
  linear_combination (-(b : ℂ) ^ 2) * I_sq

/-- **(iii) `D(1/(πz)) = δ`**, `D = ½(∂ₓ + i∂_y)`: `−∫ (1/(πz)) Dφ = φ(0)`. -/
theorem neg_integral_inv_mul_conjCR (φ : 𝓢(ℂ, ℂ)) :
    -∫ z : ℂ, (1 / (π * z)) * ((1 / 2 : ℂ) * ((∂_{(1 : ℂ)} φ) z + I * (∂_{I} φ) z)) = φ 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hL := integral_log_norm_mul_laplacian φ
  rw [SchwartzMap.laplacian_eq_sum Complex.orthonormalBasisOneI] at hL
  simp only [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_apply, mul_add] at hL
  rw [integral_add (integrable_log_norm_mul_schwartz _) (integrable_log_norm_mul_schwartz _)] at hL
  have h11 := neg_integral_log_mul_lineDerivOp_plane 1 (∂_{(1 : ℂ)} φ)
  have hII := neg_integral_log_mul_lineDerivOp_plane I (∂_{I} φ)
  have h1I := neg_integral_log_mul_lineDerivOp_plane 1 (∂_{I} φ)
  have hI1 := neg_integral_log_mul_lineDerivOp_plane I (∂_{(1 : ℂ)} φ)
  rw [lineDerivOp_lineDerivOp_comm_schwartz] at hI1
  have i1 := integrable_planeKernel_mul 1 (∂_{(1 : ℂ)} φ)
  have i2 := integrable_planeKernel_mul I (∂_{I} φ)
  have i3 := integrable_planeKernel_mul 1 (∂_{I} φ)
  have i4 := integrable_planeKernel_mul I (∂_{(1 : ℂ)} φ)
  have key : ∫ z : ℂ, z⁻¹ * ((∂_{(1 : ℂ)} φ) z + I * (∂_{I} φ) z) =
      (∫ z, planeKernel 1 z * (∂_{(1 : ℂ)} φ) z) + (∫ z, planeKernel I z * (∂_{I} φ) z) +
        I * ((∫ z, planeKernel 1 z * (∂_{I} φ) z) - ∫ z, planeKernel I z * (∂_{(1 : ℂ)} φ) z) := by
    have h := integral_add (i1.add i2) ((i3.sub i4).const_mul I)
    simp only [Pi.add_apply, Pi.sub_apply] at h
    rw [integral_add i1 i2, integral_const_mul, integral_sub i3 i4] at h
    rw [← h]
    congr 1; funext z
    rw [inv_eq_planeKernel]
    linear_combination (-(planeKernel I z * (∂_{I} φ) z)) * I_sq
  have hrew : (fun z : ℂ => (1 / (π * z)) * ((1 / 2 : ℂ) * ((∂_{(1 : ℂ)} φ) z + I * (∂_{I} φ) z))) =
      fun z => (1 / (2 * π) : ℂ) * (z⁻¹ * ((∂_{(1 : ℂ)} φ) z + I * (∂_{I} φ) z)) := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
  rw [hrew, integral_const_mul, key, ← h11, ← hII, ← h1I, ← hI1]
  have h2π : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hπ
  field_simp
  linear_combination hL

end ClassicalAnalysis
