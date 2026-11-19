/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HermiteFilterCliffordExpansion

/-!
# The Proposition of [BDeSS03, §5]: its proof, and the printed constants

The Proposition of [BDeSS03, §5] (p. 11) states, for `S_k ∈ 𝓗(k)`,
`S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ/(2π^{(m−1)/2}) A_{m−1} Γ((m−1)/2) S_k(x) e^{−|x|²/2}`,
`A_{m−1}` the area of `S^{m−1}` (`(sphereMeasure m).real univ`). With
`A_{m−1} = 2π^{m/2}/Γ(m/2)` the constant is `(−1)ᵏ √π Γ((m−1)/2)/Γ(m/2)`, `2(−1)ᵏ` for `m = 3`;
the true constant is `(−1)ᵏ` (Hobson's formula, `scalarPolynomialDiffOp_gaussian_of_harmonic`).
The proof goes through the Fourier transform `F̂(y) = ∫ e^{−i⟨x, y⟩} F(x) dx`; its last display
`F̂[S_k V](y) = (−i)ᵏ 2^{m/2−1} √π A_{m−1} Γ((m−1)/2) S_k(y) V(y)` carries the same factor: the
Funk–Hecke formula has the area `A_{m−2}` of `S^{m−2}` where the proof writes `A_{m−1}`, and with
`A_{m−2}` the constant is `(2π)^{m/2}` — Hecke's identity. The intermediate Funk–Hecke and Bessel
displays are steps of that computation and are not restated; the end points are proved here.

## Main results

* `printedHermiteFourierConstant`, `printedHermiteFourierConstant_three` — the printed constant,
  `= 2` at
  `m = 3`; `not_forall_scalarPolynomialDiffOp_gaussian_printed` — **the printed Proposition is false**
  (`m = 3`, `S_0 = 1`, `x = 0`);
* `integral_cexp_mul_polyEval_gaussian` — the corrected last display
  `F̂[S_k V](y) = (−i)ᵏ (2π)^{m/2} S_k(y) V(y)`, from the Hecke identity;
  `not_forall_integral_cexp_mul_polyEval_gaussian_printed` — **the printed display is false**;
* `integral_cexp_mul_gaussian`, `integral_cexp_mul_coord_gaussian_eq_I_mul_lineDeriv` —
  `F̂[V] = (2π)^{m/2} V` and `F̂[xⱼ V] = i ∂_{yⱼ} F̂[V]`, the first display componentwise;
* `integral_cexp_mul_polyEval_gaussian_eq_scalarPolynomialDiffOp` —
  `F̂[S_k V](y) = iᵏ (2π)^{m/2} S_k(∂_y) V(y)`, and `scalarPolynomialDiffOp_eq_integral_cexp`;
* `dimLegendrePolynomial`, `dimLegendrePolynomial_eq`, `eval_one_dimLegendrePolynomial` — the
  Legendre polynomial of degree `k` in `ℝᵐ`, `P_k = C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)`, and
  `P_k = k!(m−3)!/(k+m−3)! C_k^{(m−2)/2}`, `m ≥ 3`;
* `not_forall_gaussianDirectionalTerm_smoothRightDirac_printed`, `not_forall_gaussianDirectionalTerm_cliffordHermiteFactorBar_printed`,
  `not_forall_gaussianDirectionalTerm_inv_smul_printed`, `not_forall_hermiteFilterMulti_printed` — the expansions of
  pp. 12–14 with the printed constant `A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2})` are false, witnessed by
  `k = 0`, `Z_{0,0} = 1`; the corrected forms (constant `1`) are in
  `Spherical/HermiteFilterCliffordExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

open ClassicalAnalysis Finset Real MeasureTheory

namespace CliffordAnalysis

/-! ### The printed constant -/

/-- The constant `A_{m−1} Γ((m−1)/2)/(2π^{(m−1)/2})` of the Proposition of [BDeSS03, §5], p. 11,
`A_{m−1}` the area of `S^{m−1}`. -/
def printedHermiteFourierConstant (m : ℕ) : ℝ :=
  (sphereMeasure m).real Set.univ * Real.Gamma (((m : ℝ) - 1) / 2) /
    (2 * π ^ (((m : ℝ) - 1) / 2))

@[deprecated (since := "2026-11-18")] alias bdessPropositionConstant :=
  printedHermiteFourierConstant

/-- At `m = 3` the printed constant is `2`, not `1`. -/
theorem printedHermiteFourierConstant_three : printedHermiteFourierConstant 3 = 2 := by
  rw [printedHermiteFourierConstant, sphereMeasure_real_univ_three]
  norm_num [Real.Gamma_one]
  field_simp
  ring

@[deprecated (since := "2026-11-18")] alias bdessPropositionConstant_three :=
  printedHermiteFourierConstant_three

/-- **The printed Proposition is false** [BDeSS03, §5], p. 11:
`S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ/(2π^{(m−1)/2}) A_{m−1} Γ((m−1)/2) S_k(x) e^{−|x|²/2}` fails at
`m = 3`, `k = 0`, `S_0 = 1`, `x = 0`, where it reads `1 = 2`. -/
theorem not_forall_scalarPolynomialDiffOp_gaussian_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ (k : ℕ) (S : MvPolynomial (Fin m) ℝ),
    S.IsHomogeneous k → ScalarHarmonic S → ∀ x : EuclideanPoint m,
      scalarPolynomialDiffOp S gaussian x =
        (-1) ^ k / (2 * π ^ (((m : ℝ) - 1) / 2)) * (sphereMeasure m).real Set.univ *
          Real.Gamma (((m : ℝ) - 1) / 2) * MvPolynomial.eval x S * gaussian x := by
  intro h
  have hS : (1 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  have hH : ScalarHarmonic (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]
    simp
  have h1 := h 3 (by norm_num) 0 1 hS hH 0
  rw [scalarPolynomialDiffOp_gaussian_of_harmonic hS hH] at h1
  have h2 : (-1 : ℝ) ^ 0 / (2 * π ^ ((((3 : ℕ) : ℝ) - 1) / 2)) * (sphereMeasure 3).real Set.univ *
      Real.Gamma ((((3 : ℕ) : ℝ) - 1) / 2) = printedHermiteFourierConstant 3 := by
    rw [printedHermiteFourierConstant]
    ring
  have hg : gaussian (0 : EuclideanPoint 3) = 1 := by simp [gaussian, euclideanNormSq]
  rw [h2, printedHermiteFourierConstant_three, hg] at h1
  norm_num at h1

/-! ### The Legendre polynomials of `ℝᵐ` -/

/-- The Legendre polynomial of degree `k` in `ℝᵐ`, normalized by `P_k(1) = 1`:
`P_k = C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)`. -/
def dimLegendrePolynomial (m k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1)⁻¹ *
    gegenbauerPolynomial (((m : ℝ) - 2) / 2) k

/-- `C_k^{(m−2)/2}(1) = (k+m−3)!/(k!(m−3)!)` for `m ≥ 3`. -/
theorem gegenbauerPolynomial_eval_one_eq {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1 =
      ((k + m - 3).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 3).factorial : ℝ)) := by
  rw [gegenbauerPolynomial_eval_one]
  have h2 : 2 * (((m : ℝ) - 2) / 2) = ((m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h2, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_descFactorial]
  have hd := Nat.factorial_mul_descFactorial (n := m - 2 + k - 1) (k := k) (by omega)
  rw [show m - 2 + k - 1 - k = m - 3 by omega, show m - 2 + k - 1 = k + m - 3 by omega] at hd
  rw [show m - 2 + k - 1 = k + m - 3 by omega, ← hd]
  push_cast
  have : ((m - 3).factorial : ℝ) ≠ 0 := by positivity
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The Legendre polynomials as Gegenbauer polynomials** [BDeSS03, §5], p. 12:
`P_k(t) = k!(m−3)!/(k+m−3)! C_k^{(m−2)/2}(t)`, `m ≥ 3`. -/
theorem dimLegendrePolynomial_eq {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    dimLegendrePolynomial m k = Polynomial.C ((k.factorial : ℝ) * ((m - 3).factorial : ℝ) /
      ((k + m - 3).factorial : ℝ)) * gegenbauerPolynomial (((m : ℝ) - 2) / 2) k := by
  rw [dimLegendrePolynomial, gegenbauerPolynomial_eval_one_eq hm, inv_div]

/-- `P_k(1) = 1`, `m ≥ 3`. -/
theorem eval_one_dimLegendrePolynomial {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (dimLegendrePolynomial m k).eval 1 = 1 := by
  rw [dimLegendrePolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    inv_mul_cancel₀ (by rw [gegenbauerPolynomial_eval_one_eq hm]; positivity)]

/-! ### The Fourier transform of `S_k V` -/

section Fourier

variable {d : ℕ}

/-- **The Fourier transform of `S_k V`**, the corrected last display of the proof of the
Proposition [BDeSS03, §5], p. 12: `∫ e^{−i⟨x, y⟩} S_k(x) e^{−|x|²/2} dx =
(−i)ᵏ (2π)^{m/2} S_k(y) e^{−|y|²/2}` for `S_k` harmonic and homogeneous of degree `k`. This is
the Hecke identity; the source has `2^{m/2−1} √π A_{m−1} Γ((m−1)/2)` for `(2π)^{m/2}`
(`not_forall_integral_cexp_mul_polyEval_gaussian_printed`). -/
theorem integral_cexp_mul_polyEval_gaussian (hd : 0 < d) {k : ℕ} {S : MvPolynomial (Fin d) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) := by
  set f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x => ((polyEval S x : ℝ) : ℂ))
      (SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartz (EuclideanSpace ℝ (Fin d))))
  have hg : (fun x : EuclideanSpace ℝ (Fin d) => ((polyEval S x : ℝ) : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_eval_comp (EuclideanSpace ℝ (Fin d)) (fun i => EuclideanSpace.proj i) S
  have hf : ∀ x, f x = ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    simp only [f]
    rw [SchwartzMap.smulLeftCLM_apply_apply hg,
      SchwartzMap.postcompCLM_apply, gaussianSchwartz_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have hU := unitaryFourier_polyEval_mul_gaussian hd hS hH f hf y
  rw [unitaryFourier_apply, finrank_euclideanSpace_fin, Complex.real_smul, hf y] at hU
  have hint : ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
      ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
        ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) • f x := by
    congr 1
    funext x
    rw [hf x, smul_eq_mul]
  rw [hint]
  have hc : ((2 * π) ^ (-(d : ℝ) / 2) : ℝ) * ((2 * π) ^ ((d : ℝ) / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
  have hc' : (((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hc
  calc ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) • f x
      = (((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) • f x := by rw [hc', one_mul]
    _ = _ := by rw [mul_comm (((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ), mul_assoc, hU]; ring

/-- **The Fourier transform of the Gaussian** [BDeSS03, §5], p. 11:
`∫ e^{−i⟨x, y⟩} e^{−|x|²/2} dx = (2π)^{m/2} e^{−|y|²/2}`. -/
theorem integral_cexp_mul_gaussian (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) := by
  have hH : ScalarHarmonic (1 : MvPolynomial (Fin d) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]; simp
  have h := integral_cexp_mul_polyEval_gaussian hd (MvPolynomial.isHomogeneous_one _ _) hH y
  simpa [polyEval] using h

/-- `y ↦ (2π)^{m/2} e^{−|y|²/2}` has the partial derivative `−yⱼ (2π)^{m/2} e^{−|y|²/2}`. -/
theorem lineDeriv_ofReal_mul_exp_neg_norm_sq (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
        ((c : ℝ) : ℂ) * ((Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ)) y (EuclideanSpace.single j 1) =
      ((-(y j) * (c * Real.exp (-(‖y‖ ^ 2) / 2)) : ℝ) : ℂ) := by
  have hn : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2)
      (2 * y j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add y
    have h2 := (hasStrictFDerivAt_norm_sq
      (y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    convert h3 using 1
    · rfl
    rw [zero_smul, add_zero, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]
    simp [two_smul]
    ring
  have he : HasDerivAt (fun t : ℝ => (((c * Real.exp
      (-(‖y + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) / 2)) : ℝ) : ℂ))
        (((c * (Real.exp (-(‖y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) / 2) *
          (-(2 * y j) / 2))) : ℝ) : ℂ) 0 :=
    ((hn.neg.div_const 2).exp.const_mul c).ofReal_comp
  unfold lineDeriv
  have hfun : (fun t : ℝ => ((c : ℝ) : ℂ) *
      ((Real.exp (-(‖y + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) / 2) : ℝ) : ℂ)) =
        fun t => (((c * Real.exp (-(‖y + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) / 2)) : ℝ) :
          ℂ) := by
    funext t; push_cast; ring
  rw [hfun, he.deriv]
  simp only [zero_smul, add_zero]
  push_cast
  ring

/-- **The first display of the proof of the Proposition** [BDeSS03, §5], p. 11, componentwise:
`(xⱼ V)^(y) = i ∂_{yⱼ} V̂(y)`, i.e. `(x V)^ = i ∂_y V̂`. -/
theorem integral_cexp_mul_coord_gaussian_eq_I_mul_lineDeriv (hd : 0 < d) (j : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((x j * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      Complex.I * lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
        ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) y (EuclideanSpace.single j 1) := by
  have hH : ScalarHarmonic (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  have h := integral_cexp_mul_polyEval_gaussian hd (MvPolynomial.isHomogeneous_X ℝ j) hH y
  simp only [polyEval, MvPolynomial.eval_X] at h
  rw [h]
  simp_rw [integral_cexp_mul_gaussian hd]
  rw [lineDeriv_ofReal_mul_exp_neg_norm_sq]
  push_cast
  ring_nf

/-- `S(∂)V` read at a point of `EuclideanSpace`. -/
theorem scalarPolynomialDiffOp_gaussian_ofLp {k : ℕ} {S : MvPolynomial (Fin d) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin d)) :
    scalarPolynomialDiffOp S gaussian (WithLp.ofLp y) =
      (-1) ^ k * (polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2)) := by
  rw [scalarPolynomialDiffOp_gaussian_of_harmonic hS hH, gaussian, EuclideanSpace.real_norm_sq_eq]
  rw [mul_assoc]
  rfl

/-- **The second display of the proof of the Proposition** [BDeSS03, §5], p. 11:
`(S_k V)^(y) = iᵏ (2π)^{m/2} S_k(∂_y) V(y)`. -/
theorem integral_cexp_mul_polyEval_gaussian_eq_scalarPolynomialDiffOp (hd : 0 < d) {k : ℕ}
    {S : MvPolynomial (Fin d) ℝ} (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      Complex.I ^ k * (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((scalarPolynomialDiffOp S gaussian (WithLp.ofLp y) : ℝ) : ℂ) := by
  rw [integral_cexp_mul_polyEval_gaussian hd hS hH, scalarPolynomialDiffOp_gaussian_ofLp hS hH,
    neg_pow]
  push_cast
  ring

/-- **The third display of the proof of the Proposition** [BDeSS03, §5], p. 11:
`S_k(∂_y) V(y) = 1/(iᵏ (2π)^{m/2}) (S_k V)^(y)`. -/
theorem scalarPolynomialDiffOp_eq_integral_cexp (hd : 0 < d) {k : ℕ}
    {S : MvPolynomial (Fin d) ℝ} (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S)
    (y : EuclideanSpace ℝ (Fin d)) :
    ((scalarPolynomialDiffOp S gaussian (WithLp.ofLp y) : ℝ) : ℂ) =
      1 / (Complex.I ^ k * (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
  rw [integral_cexp_mul_polyEval_gaussian_eq_scalarPolynomialDiffOp hd hS hH]
  have h1 : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h2 : (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp

/-- **The printed last display of the proof is false** [BDeSS03, §5], p. 12:
`∫ e^{−i⟨x, y⟩} S_k(x) V(x) dx = (−i)ᵏ 2^{m/2−1} √π A_{m−1} Γ((m−1)/2) S_k(y) V(y)` fails at
`m = 3`, `k = 0`, `S_0 = 1`, `y = 0`, where it reads `(2π)^{3/2} = 4√2 π^{3/2}`. -/
theorem not_forall_integral_cexp_mul_polyEval_gaussian_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ (k : ℕ) (S : MvPolynomial (Fin m) ℝ),
    S.IsHomogeneous k → ScalarHarmonic S → ∀ y : EuclideanSpace ℝ (Fin m),
      ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
        (-Complex.I) ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * (sphereMeasure m).real Set.univ *
          Real.Gamma (((m : ℝ) - 1) / 2) : ℝ) : ℂ) *
            ((polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) := by
  intro h
  have hH : ScalarHarmonic (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]; simp
  have h1 := h 3 (by norm_num) 0 1 (MvPolynomial.isHomogeneous_one _ _) hH 0
  rw [integral_cexp_mul_polyEval_gaussian (by norm_num) (MvPolynomial.isHomogeneous_one _ _) hH]
    at h1
  simp only [pow_zero, one_mul, polyEval, map_one, norm_zero] at h1
  have h2 := mul_right_cancel₀ (by simp) h1
  have h3 : (2 * π) ^ (((3 : ℕ) : ℝ) / 2) = 2 ^ ((3 : ℕ) / 2 - 1 : ℝ) * √π *
      (sphereMeasure 3).real Set.univ * Real.Gamma ((((3 : ℕ) : ℝ) - 1) / 2) := by
    exact_mod_cast h2
  rw [sphereMeasure_real_univ_three] at h3
  norm_num [Real.Gamma_one] at h3
  have e1 : (2 * π) ^ ((3 : ℝ) / 2) = 2 * π * (√2 * √π) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have e2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := by
    rw [← Real.sqrt_eq_rpow]
  rw [e1, e2] at h3
  have : 0 < √2 * √π * π := by have := pi_pos; positivity
  nlinarith

end Fourier


/-! ### The printed expansions -/

/-- The witness `Z_{0,0} = 1`: `(1/0!)⟨u, x⟩⁰ = u⁰ · 1 · x⁰`. -/
theorem zonal_decomposition_zero {m : ℕ} (u x : EuclideanPoint m) :
    (((0 : ℕ).factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ 0) • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (0 + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialRealize m ((fun _ => CliffordPolynomial.ofClifford 1) s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s := by
  simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-- The constant `1` is right monogenic. -/
theorem polynomialRightMonogenic_ofClifford_one {m : ℕ} :
    PolynomialRightMonogenic (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) := by
  have h : polynomialReverse (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      CliffordPolynomial.ofClifford 1 := by
    rw [CliffordPolynomial.ofClifford, polynomialReverse_tmul, CliffordAlgebra.reverse.map_one]
  rw [← h, polynomialRightMonogenic_polynomialReverse_iff]
  exact polynomialDirac_ofClifford 1

/-- `F_0(u; x) = V(x)`. -/
theorem gaussianDirectionalTerm_zero {m : ℕ} (u x : EuclideanPoint m) :
    gaussianDirectionalTerm 0 u x = gaussian x := by
  simp [gaussianDirectionalTerm]

/-- `∂⁰ f = f`. -/
theorem smoothPartialMulti_zero {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialMulti (0 : Fin m → ℕ) f = f := by
  rw [smoothPartialMulti_eq_multiIndexIterate, ClassicalAnalysis.multiIndexIterate_zero]

/-- `V(0) = 1`. -/
theorem gaussian_zero {m : ℕ} : gaussian (0 : EuclideanPoint m) = 1 := by
  simp [gaussian, euclideanNormSq]

/-- Equal real multiples of `1` in `ℝ_{0,m}` have equal coefficients. -/
theorem eq_of_smul_one_eq {m : ℕ} {a b : ℝ}
    (h : a • (1 : EuclideanCliffordAlgebra m) = b • (1 : EuclideanCliffordAlgebra m)) : a = b := by
  have := congrArg (cliffordScalarCoord m) h
  simpa [map_smul, cliffordScalarCoord_one] using this

/-- **The printed expansion of p. 12 is false** [BDeSS03, §5]:
`F_k(u; x) = A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2}) ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ` fails at
`m = 3`, `k = 0`, `Z_{0,0} = 1`, `x = 0`; the constant is `1`
(`gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian`). -/
theorem not_forall_gaussianDirectionalTerm_smoothRightDirac_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ x : EuclideanPoint m,
        gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFourierConstant m • ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
              smoothRightDirac^[s] (fun y => cliffordPolynomialRealize m (Z s) y *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 := ⟨3, rfl⟩
  have h1 := h m (by omega) 0 0 (fun _ => CliffordPolynomial.ofClifford 1)
    (zonal_decomposition_zero 0)
    (fun _ _ => by rw [Nat.zero_sub]; exact CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (fun _ _ => polynomialRightMonogenic_ofClifford_one) 0
  simp only [gaussianDirectionalTerm_zero, gaussian_zero,
    zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Function.iterate_zero, id,
    one_mul, one_smul, tsub_zero] at h1
  simp only [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul,
    mul_one] at h1
  have hc := eq_of_smul_one_eq (m := m) (a := 1) (b := printedHermiteFourierConstant m)
    (by rw [one_smul]; exact h1)
  subst hm
  rw [printedHermiteFourierConstant_three] at hc
  norm_num at hc

/-- **The printed decomposition of p. 13 is false** [BDeSS03, §5]:
`F_k(u; x) = A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2}) ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`
fails at `m = 3`, `k = 0`, `Z_{0,0} = 1`, `x = 0`; the constant is `1`
(`gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar`). -/
theorem not_forall_gaussianDirectionalTerm_cliffordHermiteFactorBar_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ x : EuclideanPoint m,
        gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFourierConstant m • ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
              cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) x *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 := ⟨3, rfl⟩
  have h1 := h m (by omega) 0 0 (fun _ => CliffordPolynomial.ofClifford 1)
    (zonal_decomposition_zero 0)
    (fun _ _ => by rw [Nat.zero_sub]; exact CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (fun _ _ => polynomialRightMonogenic_ofClifford_one) 0
  simp only [gaussianDirectionalTerm_zero, gaussian_zero,
    zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, one_smul, tsub_zero,
    cliffordHermiteFactorBar, cliffordHermiteRadial_index_zero, map_one, mul_one] at h1
  rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul] at h1
  have hc := eq_of_smul_one_eq (m := m) (a := 1) (b := printedHermiteFourierConstant m)
    (by rw [one_smul]; exact h1)
  subst hm
  rw [printedHermiteFourierConstant_three] at hc
  norm_num at hc

/-- **The printed rescaled decomposition of p. 13 is false** [BDeSS03, §5]:
`F_k(u; x/σ) = A_{m−1}Γ((m−1)/2)/(σᵏ 2π^{(m−1)/2}) ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x)
H̄_{s,k−s}(x/σ) V^σ(x)` fails at `m = 3`, `k = 0`, `Z_{0,0} = 1`, `σ = 1`, `x = 0`; the constant is
`1` (`gaussianDirectionalTerm_inv_smul_eq_sum`). -/
theorem not_forall_gaussianDirectionalTerm_inv_smul_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ σ : ℝ, 0 < σ →
        ∀ x : EuclideanPoint m,
          gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
            (printedHermiteFourierConstant m / σ ^ k) • ∑ s ∈ range (k + 1),
              ((-1 : ℝ) ^ (k - s) * σ ^ s) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
                cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
                  algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 := ⟨3, rfl⟩
  have h1 := h m (by omega) 0 0 (fun _ => CliffordPolynomial.ofClifford 1)
    (zonal_decomposition_zero 0)
    (fun _ _ => by rw [Nat.zero_sub]; exact CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (fun _ _ => polynomialRightMonogenic_ofClifford_one) 1 one_pos 0
  simp only [smul_zero, gaussianDirectionalTerm_zero, gaussian_zero,
    zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, one_smul, tsub_zero,
    cliffordHermiteFactorBar, cliffordHermiteRadial_index_zero, map_one, mul_one, div_one] at h1
  rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul] at h1
  have hc := eq_of_smul_one_eq (m := m) (a := 1) (b := printedHermiteFourierConstant m)
    (by rw [one_smul]; exact h1)
  subst hm
  rw [printedHermiteFourierConstant_three] at hc
  norm_num at hc

/-- The printed constant of the final formula of [BDeSS03, §5], p. 14:
`A_{m−1}Γ((m−1)/2)/(π^{m−1/2} 2^{m/2+1} σ^{m+i})`. -/
def printedHermiteFilterConstant (m : ℕ) (σ : ℝ) (i : ℕ) : ℝ :=
  (sphereMeasure m).real Set.univ * Real.Gamma (((m : ℝ) - 1) / 2) /
    (π ^ ((m : ℝ) - 1 / 2) * 2 ^ ((m : ℝ) / 2 + 1) * σ ^ (m + i))

@[deprecated (since := "2026-11-18")] alias bdessFilterConstant := printedHermiteFilterConstant

/-- At `m = 3`, `σ = 1`, `i = 0` the printed constant is `2/(2π)^{3/2}`, twice the true one. -/
theorem printedHermiteFilterConstant_three :
    printedHermiteFilterConstant 3 1 0 = 2 * (1 / ((2 * π) ^ ((3 : ℕ) / 2 : ℝ) * 1 ^ (3 + 0))) := by
  rw [printedHermiteFilterConstant, sphereMeasure_real_univ_three]
  norm_num [Real.Gamma_one]
  have e1 : (2 * π) ^ ((3 : ℝ) / 2) = 2 * π * (√2 * √π) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have e2 : π ^ ((5 : ℝ) / 2) = π ^ 2 * √π := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add pi_pos,
      ← Real.sqrt_eq_rpow]
    norm_num
  have e3 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * √2 := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [e1, e2, e3]
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have : 0 < √2 := by positivity
  field_simp

@[deprecated (since := "2026-11-18")] alias bdessFilterConstant_three :=
  printedHermiteFilterConstant_three

/-- **The printed final formula of p. 14 is false** [BDeSS03, §5]:
`D_α^{√2σ}(x) = A_{m−1}Γ((m−1)/2)/(π^{m−1/2} 2^{m/2+1} σ^{m+i₁}) (α!)^{−1/2}
∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ) V^σ(x)` fails at `m = 3`, `σ = 1`,
`α = 0`, `Z_{0,0} = 1`, `x = 0`, where the printed constant is twice the true
`1/((2π)^{m/2} σ^{m+i₁})` (`hermiteFilterMulti_smul_one_eq_sum`). -/
theorem not_forall_hermiteFilterMulti_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ σ : ℝ, 0 < σ → ∀ (α : Fin m → ℕ) (i : ℕ),
    ∑ j, α j = i → ∀ Z : EuclideanPoint m → ℕ → CliffordPolynomial m,
      (∀ u x : EuclideanPoint m, ((i.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ i) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (i + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            cliffordPolynomialRealize m (Z u s) x *
              CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ u, ∀ s ∈ range (i + 1), Z u s ∈ homogeneousCliffordSubmodule m (i - s)) →
      (∀ u, ∀ s ∈ range (i + 1), PolynomialRightMonogenic (Z u s)) → ∀ x : EuclideanPoint m,
      (∀ s ∈ range (i + 1), CliffordSmooth fun u =>
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          cliffordPolynomialRealize m (Z u s) x) →
      ∀ v : EuclideanPoint m,
        hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFilterConstant m σ i • (1 / √(∏ j, ((α j).factorial : ℝ))) •
            ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
              (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
                cliffordPolynomialRealize m (Z u s) x) v *
                  cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                    algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 := ⟨3, rfl⟩
  have hZ := fun u => zonal_decomposition_zero (m := m) u
  have hhom : ∀ (u : EuclideanPoint m), ∀ s ∈ range (0 + 1),
      (fun (_ : EuclideanPoint m) (_ : ℕ) => CliffordPolynomial.ofClifford
        (1 : EuclideanCliffordAlgebra m)) u s ∈ homogeneousCliffordSubmodule m (0 - s) :=
    fun _ s _ => by
      rw [Nat.zero_sub]
      exact CliffordPolynomial.ofClifford_mem_degree_zero 1
  have hmono : ∀ (u : EuclideanPoint m), ∀ s ∈ range (0 + 1), PolynomialRightMonogenic
      ((fun (_ : EuclideanPoint m) (_ : ℕ) => CliffordPolynomial.ofClifford
        (1 : EuclideanCliffordAlgebra m)) u s) :=
    fun _ _ _ => polynomialRightMonogenic_ofClifford_one
  have hsm : ∀ s ∈ range (0 + 1), CliffordSmooth fun u : EuclideanPoint m =>
      CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialRealize m ((fun (_ : EuclideanPoint m) (_ : ℕ) =>
          CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) u s) 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [show s = 0 by omega]
    convert cliffordSmooth_const (n := m) 1 using 1
    funext u
    rw [pow_zero, one_mul, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one,
      one_smul]
  have h1 := h m (by omega) 1 one_pos 0 0 (by simp) _ hZ hhom hmono 0 hsm 0
  have h2 := hermiteFilterMulti_smul_one_eq_sum one_pos (0 : Fin m → ℕ) (by simp) hZ hhom hmono 0
    hsm 0
  rw [h2] at h1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero, mul_one,
    one_smul, smoothPartialMulti_zero, cliffordHermiteFactorBar, cliffordHermiteRadial_index_zero,
    smul_zero, gaussian_zero, map_one, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, Real.sqrt_one, div_one, one_pow, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul] at h1
  have hc := eq_of_smul_one_eq h1
  subst hm
  rw [printedHermiteFilterConstant_three] at hc
  have : 0 < (2 * π) ^ ((3 : ℕ) / 2 : ℝ) := by positivity
  rw [one_pow, mul_one] at hc
  have : 0 < 1 / (2 * π) ^ ((3 : ℕ) / 2 : ℝ) := by positivity
  linarith

end CliffordAnalysis
