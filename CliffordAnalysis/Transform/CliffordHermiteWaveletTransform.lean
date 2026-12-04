/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletL2
public import CliffordAnalysis.Spherical.CliffordHermiteReconstruction

/-!
# The Clifford–Hermite continuous wavelet transform

The Clifford–Hermite wavelets `ψ_n(x) = e^{−|x|²/2} H_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}` of [BS00, §2.4]
(`Spherical/CliffordHermiteWavelet.lean`) as mother wavelets of the continuous wavelet transform of
`Transform/CliffordWaveletTransform.lean`, in the coordinates `ℂ_m` (`cliffordHermiteWaveletC`):

* `cliffordHat_cliffordHermiteWaveletC` — `ψ̂_n(u) = (2π)^{m/2} (−i)ⁿ uⁿ e^{−|u|²/2}`;
* `cliffordWaveletHatKernel_cliffordHermiteWaveletC` — `ψ̂_n(u) ψ̂_n(u)† = (2π)ᵐ |u|^{2n} e^{−|u|²}`, a
  real scalar;
* `cliffordWaveletAdmissible_cliffordHermiteWaveletC` — **`ψ_n` is admissible**, `n ≥ 1`, with the
  constant `C_n = (2π)ᵐ (n − 1)!/2` (`cliffordHermiteAdmissibility_eq`);
* `cliffordHermiteWaveletC_admissibility_chain` — the source's chain
  `∫₀^∞ |ψ̂_n(a u)|² da/a = ∫₀^∞ |ψ̂_n(r ω)|² dr/r = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = C_n`, `u = |u| ω ≠ 0`.

The Parseval formula, the isometry onto its image in `L²(ℝ₊ × ℝᵐ, C_n^{−1} a^{−(m+1)})`, the
reconstruction, the reproducing kernel and the non-surjectivity are those of the general transform.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Module
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

variable (m) in
/-- **The Clifford–Hermite wavelet `ψ_n`** as a Schwartz function with values in `ℂ_m`. -/
def cliffordHermiteWaveletC (n : ℕ) : 𝓢(E, V) :=
  genCliffordHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 n

theorem cliffordHermiteWaveletC_apply (n : ℕ) (x : E) :
    cliffordHermiteWaveletC m n x = cliffordC m (cliffordHermiteWavelet m n (WithLp.ofLp x)) := by
  rw [cliffordHermiteWaveletC, genCliffordHermiteWaveletSchwartz_apply
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1), genCliffordHermiteWavelet_one]

/-- **`ψ̂_n(u) = (2π)^{m/2} (−i)ⁿ uⁿ e^{−|u|²/2}`**. -/
theorem cliffordHat_cliffordHermiteWaveletC (hm : 0 < m) (n : ℕ) (u : E) :
    cliffordHat (cliffordHermiteWaveletC m n) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) • cliffordC m (ιₘ (WithLp.ofLp u) ^ n) := by
  rw [← integral_cexp_smul_cliffordHermiteWavelet hm n u, cliffordHat]
  simp only [cliffordHermiteWaveletC_apply]

/-- `uⁿ (uⁿ)† = |u|^{2n}` in `ℂ_m`. -/
theorem cliffordCoordMul_cliffordC_ι_pow_dagger (v : EuclideanPoint m) (n : ℕ) :
    cliffordCoordMul (cliffordC m (ιₘ v ^ n)) (cliffordDagger m (cliffordC m (ιₘ v ^ n))) =
      (euclideanNormSq v ^ n) • cliffordC m 1 := by
  rw [cliffordDagger_cliffordC, cliffordCoordMul_cliffordC, cliffordConj_pow, cliffordConj_ι,
    ← (Commute.neg_right (Commute.refl (ιₘ v))).mul_pow, mul_neg, ι_mul_ι_self, neg_smul, neg_neg, smul_pow,
    one_pow, map_smul]

/-- **`ψ̂_n(u) ψ̂_n(u)† = (2π)ᵐ |u|^{2n} e^{−|u|²}`**, a real scalar. -/
theorem cliffordWaveletHatKernel_cliffordHermiteWaveletC (hm : 0 < m) (n : ℕ) (u : E) :
    cliffordWaveletHatKernel (cliffordHermiteWaveletC m n) u =
      ((2 * π) ^ m * ‖u‖ ^ (2 * n) * Real.exp (-‖u‖ ^ 2)) • cliffordC m 1 := by
  set c : ℂ := ((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
    (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)
  have hc : Complex.normSq c = (2 * π) ^ m * Real.exp (-‖u‖ ^ 2) := by
    have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have he : Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖u‖ ^ 2 / 2) = Real.exp (-‖u‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [c, Complex.normSq_mul, Complex.normSq_ofReal, map_pow, Complex.normSq_neg, Complex.normSq_I,
      one_pow, mul_one, ← norm_sq_eq_euclideanNormSq_ofLp]
    rw [← sq, h2, he]
  rw [cliffordWaveletHatKernel, cliffordHat_cliffordHermiteWaveletC hm, cliffordDagger_smul,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_ι_pow_dagger, smul_smul,
    Complex.mul_conj, ← Complex.coe_smul (euclideanNormSq (WithLp.ofLp u) ^ n), smul_smul,
    ← Complex.ofReal_mul, Complex.coe_smul, hc, ← norm_sq_eq_euclideanNormSq_ofLp, ← pow_mul]
  congr 1
  ring

theorem cliffordHat_cliffordHermiteWaveletC_eq_fourier (n : ℕ) (u : E) :
    cliffordHat (cliffordHermiteWaveletC m n) u = cliffordHermiteWaveletFourier m n u := by
  rw [cliffordHat, cliffordHermiteWaveletFourier]
  simp only [cliffordHermiteWaveletC_apply]

/-- `|ψ̂_n(v)| = (2π)^{m/2} e^{−|v|²/2} |v|ⁿ`. -/
theorem norm_cliffordHat_cliffordHermiteWaveletC (hm : 0 < m) (n : ℕ) (v : E) :
    ‖cliffordHat (cliffordHermiteWaveletC m n) v‖ = (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) * ‖v‖ ^ n := by
  rw [cliffordHat_cliffordHermiteWaveletC_eq_fourier, norm_cliffordHermiteWaveletFourier hm]

/-- `a^{−1} |ψ̂_n(2π a ξ)|² = (2π)ᵐ k(a, ξ)`, `k` the Gamma kernel of
`Spherical/CliffordHermiteReconstruction.lean`. -/
theorem inv_mul_norm_sq_cliffordHat_cliffordHermiteWaveletC (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (ξ : E) :
    a⁻¹ * ‖cliffordHat (cliffordHermiteWaveletC m n) ((2 * π) • (a • ξ))‖ ^ 2 =
      (2 * π) ^ m * reconstructionKernel m n a ξ := by
  rw [norm_cliffordHat_cliffordHermiteWaveletC hm, reconstructionKernel, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos ha]
  have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have he : Real.exp (-(2 * π * (a * ‖ξ‖)) ^ 2 / 2) ^ 2 = Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ha2 : a ^ (2 * n) = a ^ (2 * n - 1) * a := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  rw [mul_pow, mul_pow, h2, he]
  have hk : ((2 * π * (a * ‖ξ‖)) ^ n) ^ 2 = (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) * (a ^ (2 * n - 1) * a) := by
    rw [← ha2]; ring
  rw [hk]
  field_simp

/-- The kernel of the admissibility condition in mathlib's normalization:
`a^{−1} 𝓕ψ_n(aξ) (𝓕ψ_n(aξ))† = (2π)ᵐ k(a, ξ)`. -/
theorem inv_smul_cliffordCoordMul_fourier_cliffordHermiteWaveletC (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 0 < a) (ξ : E) :
    a⁻¹ • cliffordCoordMul (𝓕 (cliffordHermiteWaveletC m n) (a • ξ))
        (cliffordDagger m (𝓕 (cliffordHermiteWaveletC m n) (a • ξ))) =
      ((2 * π) ^ m * reconstructionKernel m n a ξ) • cliffordC m 1 := by
  have hsq : ‖cliffordHat (cliffordHermiteWaveletC m n) ((2 * π) • (a • ξ))‖ ^ 2 =
      (2 * π) ^ m * ‖(2 * π) • (a • ξ)‖ ^ (2 * n) * Real.exp (-‖(2 * π) • (a • ξ)‖ ^ 2) := by
    rw [norm_cliffordHat_cliffordHermiteWaveletC hm]
    have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have he : Real.exp (-‖(2 * π) • (a • ξ)‖ ^ 2 / 2) ^ 2 = Real.exp (-‖(2 * π) • (a • ξ)‖ ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, h2, he, ← pow_mul]
    ring
  rw [fourier_eq_cliffordHat, ← cliffordWaveletHatKernel, cliffordWaveletHatKernel_cliffordHermiteWaveletC hm,
    smul_smul, ← inv_mul_norm_sq_cliffordHat_cliffordHermiteWaveletC hm hn ha, hsq]

theorem norm_fourier_cliffordHermiteWaveletC (n : ℕ) (a : ℝ) (ξ : E) :
    ‖𝓕 (cliffordHermiteWaveletC m n) (a • ξ)‖ = ‖cliffordHat (cliffordHermiteWaveletC m n) ((2 * π) • (a • ξ))‖ := by
  rw [fourier_eq_cliffordHat]

theorem cliffordHermiteAdmissibility_eq_gamma (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    (2 * π) ^ m * (Real.Gamma n / 2) = cliffordHermiteAdmissibility m n := by
  rw [cliffordHermiteAdmissibility_eq hm hn]
  have : Real.Gamma n = (n - 1).factorial := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; ring, Real.Gamma_nat_eq_factorial]
  rw [this]
  ring

/-- `∫₀^∞ |𝓕ψ_n(aξ)|² da/a = C_n` for `ξ ≠ 0`. -/
theorem integral_inv_mul_norm_sq_fourier_cliffordHermiteWaveletC (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {ξ : E}
    (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ‖𝓕 (cliffordHermiteWaveletC m n) (a • ξ)‖ ^ 2 =
      cliffordHermiteAdmissibility m n := by
  rw [← cliffordHermiteAdmissibility_eq_gamma hm hn, ← integral_reconstructionKernel hn hξ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  rw [norm_fourier_cliffordHermiteWaveletC, inv_mul_norm_sq_cliffordHat_cliffordHermiteWaveletC hm hn ha]

/-- **The Clifford–Hermite wavelets are admissible** for `n ≥ 1`, with the constant
`C_n = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = (2π)ᵐ (n − 1)!/2`. -/
theorem cliffordWaveletAdmissible_cliffordHermiteWaveletC (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    CliffordWaveletAdmissible (cliffordHermiteWaveletC m n) (cliffordHermiteAdmissibility m n) := by
  have hG := cliffordHermiteAdmissibility_eq_gamma hm hn
  have hint : ∀ ξ : E, ξ ≠ 0 → ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ‖𝓕 (cliffordHermiteWaveletC m n) (a • ξ)‖ ^ 2 =
      cliffordHermiteAdmissibility m n := fun ξ hξ => integral_inv_mul_norm_sq_fourier_cliffordHermiteWaveletC hm hn hξ
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, ⟨cliffordHermiteAdmissibility m n, fun ξ hξ => (hint ξ hξ).le⟩⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      inv_smul_cliffordCoordMul_fourier_cliffordHermiteWaveletC hm hn ha ξ, integral_smul_const,
      integral_const_mul, integral_reconstructionKernel hn hξ, hG]
  · have h : IntegrableOn (fun a => (2 * π) ^ m * reconstructionKernel m n a ξ) (Set.Ioi 0) :=
      (integrableOn_reconstructionKernel (m := m) n hξ).const_mul ((2 * π) ^ m)
    refine h.congr_fun (fun a ha => ?_) measurableSet_Ioi
    rw [norm_fourier_cliffordHermiteWaveletC, inv_mul_norm_sq_cliffordHat_cliffordHermiteWaveletC hm hn ha]

/-- `∫₀^∞ |ψ̂_n(a u)|² da/a = C_n` for `u ≠ 0`. -/
theorem integral_norm_sq_cliffordHat_cliffordHermiteWaveletC_div (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {u : E}
    (hu : u ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (a • u)‖ ^ 2 / a =
      cliffordHermiteAdmissibility m n := by
  have hξ : (2 * π)⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hu
  rw [← integral_inv_mul_norm_sq_fourier_cliffordHermiteWaveletC hm hn hξ]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  rw [norm_fourier_cliffordHermiteWaveletC, smul_comm, smul_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * π) ≠ 0), mul_one, div_eq_inv_mul]

/-- **The admissibility chain** (p. 9): for `u = |u| ω ≠ 0`,
`∫₀^∞ |ψ̂_n(a u)|² da/a = ∫₀^∞ |ψ̂_n(r ω)|² dr/r = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = C_n`. -/
theorem cliffordHermiteWaveletC_admissibility_chain (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {u : E} (hu : u ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (a • u)‖ ^ 2 / a =
        ∫ r in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (r • (‖u‖⁻¹ • u))‖ ^ 2 / r ∧
      ∫ r in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (r • (‖u‖⁻¹ • u))‖ ^ 2 / r =
        ((sphereMeasure m).real Set.univ)⁻¹ *
          ∫ ξ : E, ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m ∧
      ((sphereMeasure m).real Set.univ)⁻¹ *
          ∫ ξ : E, ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m =
        cliffordHermiteAdmissibility m n := by
  have hω : ‖u‖⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu)) hu
  have h3 : ((sphereMeasure m).real Set.univ)⁻¹ *
      ∫ ξ : E, ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m = cliffordHermiteAdmissibility m n := by
    rw [cliffordHermiteAdmissibility]
    simp only [cliffordHat_cliffordHermiteWaveletC_eq_fourier]
  refine ⟨?_, ?_, h3⟩
  · rw [integral_norm_sq_cliffordHat_cliffordHermiteWaveletC_div hm hn hu,
      integral_norm_sq_cliffordHat_cliffordHermiteWaveletC_div hm hn hω]
  · rw [integral_norm_sq_cliffordHat_cliffordHermiteWaveletC_div hm hn hω, h3]

theorem cliffordHermiteAdmissibility_pos (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) : 0 < cliffordHermiteAdmissibility m n := by
  rw [cliffordHermiteAdmissibility_eq hm hn]; positivity

end CliffordAnalysis
