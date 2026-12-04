/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteWavelet

/-!
# The admissibility constant of the generalized Clifford–Hermite wavelets

[BDeSS09b, §5.2.4] gives the admissibility constant of the generalized Clifford–Hermite continuous wavelet
transform of [BS01b] in closed form,
`C_{n,k} = (2π)ᵐ (n + k − 1)!/2 ∫_{S^{m−1}} |P_k(η)|² dS(η)`.  The library's constant is
`cliffordSpinAdmissibility m ψ = ∫ |ψ̂(u)|²/|u|ᵐ du` (the Haar measure of `Spin(m)` normalized to the
area of `S^{m−1}`), and with `ψ̂_{n,k}(u) = (2π)^{m/2} (−i)^{n+k} e^{−|u|²/2} uⁿ P_k(u)` the integral
separates in polar coordinates.

## Main results

* `cliffordSpinAdmissibility_genCliffordHermiteWaveletSchwartz_eq` — **the closed form of `C_{n,k}`**
  for `n + k ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- `|c a|² = c^{2} |a|²` for a real `c`. -/
theorem norm_cliffordC_smul_sq (c : ℝ) (a : EuclideanCliffordAlgebra m) :
    ‖cliffordC m (c • a)‖ ^ 2 = c ^ 2 * ‖cliffordC m a‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **[BDeSS09b, §5.2.4]**, the admissibility constant of the generalized Clifford–Hermite wavelets,
`C_{n,k} = (2π)ᵐ (n + k − 1)!/2 ∫_{S^{m−1}} |P_k(η)|² dS(η)`, for `n + k ≥ 1`. -/
theorem cliffordSpinAdmissibility_genCliffordHermiteWaveletSchwartz_eq (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    {n : ℕ} (h : 1 ≤ n + k) :
    cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k n) =
      (2 * π) ^ m * (n + k - 1).factorial / 2 *
        ∫ ω, ‖cliffordC m (cliffordPolynomialRealize m P (euclideanSpaceEquiv m ω))‖ ^ 2 ∂sphereMeasure m := by
  set g : ℝ → ℝ := fun r => (2 * π) ^ m * Real.exp (-r ^ 2) * r ^ (2 * n) / r ^ m with hg
  set f : EuclideanPoint m → ℝ := fun x => ‖cliffordC m (cliffordPolynomialRealize m P x)‖ ^ 2 with hf
  have hpt : ∀ u : EuclideanSpace ℝ (Fin m),
      ‖cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u‖ ^ 2 / ‖u‖ ^ m =
        g (euclideanNorm (euclideanSpaceEquiv m u)) • f (euclideanSpaceEquiv m u) := by
    intro u
    have he : euclideanSpaceEquiv m u = WithLp.ofLp u := rfl
    have hc : ‖(((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
        (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ))‖ ^ 2 =
        (2 * π) ^ m * Real.exp (-‖u‖ ^ 2) := by
      have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      have he2 : Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) ^ 2 = Real.exp (-‖u‖ ^ 2) := by
        rw [← Real.exp_nat_mul, norm_sq_eq_euclideanNormSq_ofLp]; congr 1; push_cast; ring
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow,
        h2, he2]
    rw [cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm hm, norm_smul, mul_pow, hc,
      norm_sq_cliffordC_ι_pow_mul, euclideanNorm_euclideanSpaceEquiv, hg, hf, he, smul_eq_mul,
      ← norm_sq_eq_euclideanNormSq_ofLp, ← pow_mul, mul_comm 2 n]
    ring
  have hhom : ∀ ω : unitSphere m, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv m ω) = r ^ (2 * k) • f (euclideanSpaceEquiv m ω) := by
    intro ω r _
    simp only [hf]
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, norm_cliffordC_smul_sq, smul_eq_mul, pow_mul,
      ← pow_mul, ← pow_mul, mul_comm k 2]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (m - 1 + 2 * k) * g r = (2 * π) ^ m * (n + k - 1).factorial / 2 := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ), r ^ (m - 1 + 2 * k) * g r =
        (2 * π) ^ m * (r ^ ((2 * (n + k) - 1 : ℕ) : ℝ) * Real.exp (-1 * r ^ (2 : ℝ))) := by
      intro r hr
      have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
      have hpow : r ^ (m - 1 + 2 * k) * r ^ (2 * n) = r ^ (2 * (n + k) - 1) * r ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hg, Real.rpow_natCast, Real.rpow_two, neg_one_mul]
      field_simp
      linear_combination hpow
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by
        have : (0 : ℝ) ≤ ((2 * (n + k) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith) one_pos, Real.one_rpow, one_mul]
    have hq : (((2 * (n + k) - 1 : ℕ) : ℝ) + 1) / 2 = ((n + k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h]; push_cast; ring
    rw [hq, Real.Gamma_nat_eq_factorial]
    ring
  rw [cliffordSpinAdmissibility_eq_cliffordHat, funext hpt,
    integral_euclideanSpaceEquiv (fun x => g (euclideanNorm x) • f x),
    integral_radial_smul_homogeneous hm g f (2 * k) hhom, hrad, smul_eq_mul]

end CliffordAnalysis
