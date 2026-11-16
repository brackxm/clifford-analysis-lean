/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteTransform

/-!
# The Clifford–Hermite transform and the Clifford–Hermite wavelet transform

[BDeSS03, §8] compares the Clifford–Hermite transform of §6 with the Clifford–Hermite continuous
wavelet transform of [BS00]: the mother wavelets `ψ_n(x) = e^{−|x|²/2} H_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`,
their dilates and translates `ψ_n^{a,b}(x) = a^{−m/2} ψ_n((x − b)/a)`, and the transform
`L_n(a, b) = ∫ ψ̄_n^{a,b}(x) L(x) dx` (7).

## Main results

* `cliffordHermiteWavelet`, `cliffordHermiteWavelet_eq_iterate_smoothDirac` — `ψ_n` and its
  derivative form;
* `cliffordHermiteWaveletFamily`, `cliffordHermiteCWT`, `cliffordHermiteCWT_eq` — `ψ_n^{a,b}` and
  the transform (7) in both printed forms;
* `cliffordHermiteCoeff_sqrt_two_mul_eq` — `L_n^σ(p) = 2^{m/2}/(σᵐγ_n) ∫ e^{−|x−p|²/σ²} H_n(√2(x−p)/σ) L(x) dx`
  and **(9)** `L_n^{√2μ}(p) = 1/(μᵐγ_n) ∫ e^{−|x−p|²/(2μ²)} H_n((x−p)/μ) L(x) dx`
  (`cliffordHermiteCoeff_sqrt_two_mul_eq_vglijh`);
* `cliffordHermiteCoeff_sqrt_two_mul_eq_cliffordConj_cliffordHermiteCWT` — **the connection** of
  the two transforms, `L_n^{√2μ}(p) = μ^{−m/2} γ_n^{−1} \overline{L_n(μ, p)}`: `σ = √2μ` plays the
  role of the dilation `a = μ` and `p` that of the translation `b`;
* `genCliffordHermiteWavelet`, `genCliffordHermiteWavelet_eq_iterate_smoothDirac` — the generalized
  mother wavelets `ψ_{n,k} = e^{−|x|²/2} H_{n,k} P_k = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k)` of [BDeSS03, §8].

The Fourier transform `ψ̂_n` and the admissibility constant `C_n` are in
`CliffordAnalysis/Spherical/CliffordHermiteTransformFourier.lean`.

## What is not here

The reconstruction formula (8) of the wavelet transform, which the source quotes from [BS00]
without proof.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The mother wavelets -/

variable (m) in
/-- **The Clifford–Hermite mother wavelets** `ψ_n(x) = e^{−|x|²/2} H_n(x)` of [BDeSS03, §8]. -/
def cliffordHermiteWavelet (n : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 n x

/-- **[BDeSS03, §8]**: `ψ_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem cliffordHermiteWavelet_eq_iterate_smoothDirac (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x := by
  rw [iterate_smoothDirac_gaussian, smul_smul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  rfl

/-- **The wavelets** `ψ_n^{a,b}(x) = a^{−m/2} ψ_n((x − b)/a)` of [BDeSS03, §8], `a > 0`. -/
def cliffordHermiteWaveletFamily (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (a ^ (-(m : ℝ) / 2)) • cliffordHermiteWavelet m n (a⁻¹ • (x - b))

/-- **The Clifford–Hermite continuous wavelet transform** (7) of [BDeSS03, §8]:
`L_n(a, b) = ∫ ψ̄_n^{a,b}(x) L(x) dx`. -/
def cliffordHermiteCWT (L : EuclideanPoint m → ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  cliffordIntegral fun x => L x • cliffordConj (cliffordHermiteWaveletFamily n a b x)

/-- **[BDeSS03, (7)]**, the second form:
`L_n(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) L(x) dx`. -/
theorem cliffordHermiteCWT_eq (L : EuclideanPoint m → ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint m) :
    cliffordHermiteCWT L n a b =
      (a ^ (-(m : ℝ) / 2)) • cliffordIntegral fun x =>
        (Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2)) * L x) •
          cliffordConj (cliffordHermiteRadial m 0 n (a⁻¹ • (x - b))) := by
  rw [cliffordHermiteCWT, ← cliffordIntegral_real_smul]
  congr 1
  funext x
  rw [cliffordHermiteWaveletFamily, cliffordHermiteWavelet, map_smul, map_smul, euclideanNormSq_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show -(a⁻¹ ^ 2 * euclideanNormSq (x - b)) / 2 = -euclideanNormSq (x - b) / (2 * a ^ 2) by ring]
  ring

/-! ## The coefficients at `σ = √2 μ` -/

/-- **[BDeSS03, §8]**: `L_n^σ(p) = 2^{m/2}/(σᵐ γ_n) ∫ e^{−|x − p|²/σ²} H_n(√2(x − p)/σ) L(x) dx`. -/
theorem cliffordHermiteCoeff_eq_exp (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / σ ^ 2) * L x) •
          cliffordHermiteRadial m 0 n ((√2 / σ) • (x - p)) := by
  rw [cliffordHermiteCoeff]
  congr 2
  funext x
  rw [cliffordHermiteWindow_sq, mul_comm]

/-- **[BDeSS03, (9)]**: with `σ = √2 μ`,
`L_n^{√2μ}(p) = 1/(μᵐ γ_n) ∫ e^{−|x − p|²/(2μ²)} H_n((x − p)/μ) L(x) dx`. -/
theorem cliffordHermiteCoeff_sqrt_two_mul_eq {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff (√2 * μ) L n p =
      (1 / (μ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
          cliffordHermiteRadial m 0 n (μ⁻¹ • (x - p)) := by
  rw [cliffordHermiteCoeff_eq_exp]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs : √2 / (√2 * μ) = μ⁻¹ := by
    field_simp
  have hm2 : (√2 : ℝ) ^ m = 2 ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul zero_le_two]
    ring_nf
  rw [hs, mul_pow, hm2, mul_pow, h2]
  congr 1
  have h2m : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp

/-- **The connection of the two transforms** [BDeSS03, §8]: for a real signal,
`L_n^{√2μ}(p) = μ^{−m/2} γ_n^{−1} \overline{L_n(μ, p)}`, the bar the Clifford conjugation (and
`\overline{L_n(μ, p)} = (−1)ⁿ L_n(μ, p)`): the dilation `a = μ = σ/√2`, the translation `b = p`. -/
theorem cliffordHermiteCoeff_sqrt_two_mul_eq_cliffordConj_cliffordHermiteCWT {μ : ℝ} (hμ : 0 < μ)
    (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0)⁻¹ •
        cliffordConj (cliffordHermiteCWT L n μ p) := by
  rw [cliffordHermiteCoeff_sqrt_two_mul_eq hμ, cliffordHermiteCWT_eq, map_smul, cliffordConj_cliffordIntegral,
    smul_smul]
  have hc : (fun x => cliffordConj ((Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
      cliffordConj (cliffordHermiteRadial m 0 n (μ⁻¹ • (x - p))))) = fun x =>
        (Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
          cliffordHermiteRadial m 0 n (μ⁻¹ • (x - p)) := by
    funext x
    rw [map_smul, cliffordConj_cliffordHermiteRadial, cliffordConj_cliffordHermiteRadial, neg_neg]
  rw [hc]
  congr 1
  have hμm : μ ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hsq : μ ^ m = μ ^ ((m : ℝ) / 2) * μ ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add hμ, add_halves, Real.rpow_natCast]
  rw [hsq, neg_div, Real.rpow_neg hμ.le]
  field_simp

/-! ## The generalized mother wavelets -/

/-- **The generalized Clifford–Hermite mother wavelets** `ψ_{n,k}(x) = e^{−|x|²/2} H_{n,k}(x) P_k(x)` of
[BDeSS03, §8]. -/
def genCliffordHermiteWavelet (P : CliffordPolynomial m) (k n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x)

/-- **[BDeSS03, §8]**: `ψ_{n,k}(x) = (−1)ⁿ ∂ⁿ (e^{−|x|²/2} P_k(x))` for an inner spherical monogenic
`P_k` of degree `k`. -/
theorem genCliffordHermiteWavelet_eq_iterate_smoothDirac {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n x =
      ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y) x := by
  have h := iterate_smoothDirac_gaussian_smul_realize P n x
  simp only [gaussian] at h
  rw [h, smul_smul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    genCliffordHermiteWavelet, cliffordHermiteRadial_mul_realize hP hPm]

end CliffordAnalysis
