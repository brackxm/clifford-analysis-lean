/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletAdjointRotation
public import CliffordAnalysis.Transform.TwoSidedHermiteWavelet

/-!
# The generalized Clifford–Hermite wavelets

The generalized Clifford–Hermite polynomials `H_{n,k}` and wavelets
`ψ_{n,k}(x) = e^{−|x|²/2} H_{n,k}(x) P_k(x) = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k(x))`, `P_k` an inner spherical
monogenic of degree `k` (`Spherical/CliffordHermiteTransform.lean`, `genCliffordHermiteWavelet`), as
the mother wavelets of the generalized Clifford–Hermite continuous wavelet transform of
[BS01b, §2]:

* `cliffordHermiteRadial_three` — `H_{3,k} = x³ + (2k + m + 2) x`;
* `cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero` — **the orthogonality
  relation** `∫ e^{−|x|²/2} (H_{n,k} P_k)‾ H_{n',k'} P'_{k'} dx = 0` for `n ≠ n'` or `k ≠ k'`, and
  `cliffordIntegral_exp_cliffordHermiteRadial_mul_eq_zero` — **zero momentum**,
  `∫ e^{−|x|²/2} H_{n,k} P_k dx = 0` for `(n, k) ≠ (0, 0)`;
* `cliffordGaussianL2Realize_cliffordHermite_ae_eq` — the pieces of the Hilbert sum
  `L²(ℝᵐ; e^{−|x|²/2} dx) = ⨁̂_{n,k} H_n(M_k)` of `Spherical/HermiteCompleteness.lean` are the
  functions `H_{n,k}(x) P_k(x)`;
* `integrable_genCliffordHermiteWavelet` — `ψ_{n,k} ∈ L¹ ∩ L²`;
* `cliffordHat_genCliffordHermiteWaveletSchwartz`, `integral_cexp_smul_genCliffordHermiteWavelet_diffOp`
  — `ψ̂_{n,k}(u) = (2π)^{m/2} (−i)ⁿ uⁿ P_k(i∂_u) e^{−|u|²/2}`, with `P_k(i∂_u) = iᵏ P_k(∂_u)`;
* `exists_cliffordDagger_cliffordHat_mul_genCliffordHermiteWaveletSchwartz` — if `P̄_k P_k` is real
  valued, so is `ψ̂_{n,k}‾ ψ̂_{n,k}`;
* `integrable_norm_sq_fourier_div_of_integral_eq_zero`,
  `integrable_norm_sq_cliffordHat_div_of_integral_eq_zero` — **zero momentum implies the
  admissibility condition** `∫ |ψ̂(u)|²/|u|ᵐ du < ∞` for a Schwartz `ψ`, the converse of
  `integral_eq_zero_of_integrable_cliffordHat` (`Transform/CliffordWaveletRotationParseval.lean`);
  so `integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div` for `(n, k) ≠ (0, 0)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The generalized Hermite polynomials -/

/-- `H_{3,k}(x) = x³ + (2k + m + 2) x`. -/
theorem cliffordHermiteRadial_three (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 3 x = ιₘ x ^ 3 + (2 * (k : ℝ) + m + 2) • ιₘ x := by
  rw [(cliffordHermiteRadial_odd_le_five k x).2.2.2.1, mul_add, mul_smul_comm, mul_one, ← pow_succ']

/-- **The orthogonality relation**: for `P ∈ M_k`, `Q ∈ M_{k'}` and `n ≠ n'` or `k ≠ k'`,
`∫ e^{−|x|²/2} (H_{n,k}(x) P(x))‾ H_{n',k'}(x) Q(x) dx = 0`. -/
theorem cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero {k k' : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {n n' : ℕ}
    (h : n ≠ n' ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) *
        (cliffordHermiteRadial m k' n' x * cliffordPolynomialRealize m Q x))) = 0 := by
  have h0 := hermiteInner_cliffordHermite_eq_zero hP hPm hQ hQm h
  rw [hermiteInner, gaussianInner] at h0
  simp_rw [cliffordHermiteRadial_mul_realize hP hPm, cliffordHermiteRadial_mul_realize hQ hQm]
  exact h0

/-- **Zero momentum**: `∫ e^{−|x|²/2} H_{n,k}(x) P(x) dx = 0` for `P ∈ M_k`, `(n, k) ≠ (0, 0)`. -/
theorem cliffordIntegral_exp_cliffordHermiteRadial_mul_eq_zero {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x)) = 0 := by
  have h0 := cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero (n := 0) (n' := n)
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1) hP hPm
    (h.imp Ne.symm Ne.symm)
  have h1 : ∀ x : EuclideanPoint m, cliffordHermiteRadial m 0 0 x = 1 := fun x =>
    (cliffordHermiteRadial_even_le_four 0 x).1
  simp only [h1, cliffordPolynomialRealize_ofClifford_one, mul_one, cliffordConj_one, one_mul] at h0
  exact h0

/-- **The pieces of the Hilbert sum** `L²(ℝᵐ; e^{−|x|²/2} dx) = ⨁̂_{n,k} H_n(M_k)`: the class of
`H_n(P)`, `P ∈ M_k`, is the function `x ↦ H_{n,k}(x) P(x)`. -/
theorem cliffordGaussianL2Realize_cliffordHermite_ae_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) :
    cliffordGaussianL2Realize m (cliffordHermite n P) =ᵐ[gaussianMeasure m]
      fun x => cliffordEuclideanCoords m (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) := by
  simp_rw [cliffordHermiteRadial_mul_realize hP hPm]
  exact cliffordGaussianL2Realize_ae_eq _

/-! ## The wavelets -/

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- `ψ_{n,k}` in the coordinates `ℂ_m` is the Schwartz function `genCliffordHermiteWaveletSchwartz`. -/
theorem genCliffordHermiteWaveletSchwartz_eq (n : ℕ) :
    (genCliffordHermiteWaveletSchwartz m P k n : E → V) =
      fun x => cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x)) :=
  funext fun x => genCliffordHermiteWaveletSchwartz_apply hP hPm n x

/-- **`ψ_{n,k} ∈ L¹ ∩ L²`**. -/
theorem integrable_genCliffordHermiteWavelet (n : ℕ) :
    Integrable (fun x : E => cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x))) ∧
      MemLp (fun x : E => cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x))) 2 := by
  rw [← genCliffordHermiteWaveletSchwartz_eq hP hPm]
  exact ⟨(genCliffordHermiteWaveletSchwartz m P k n).integrable, (genCliffordHermiteWaveletSchwartz m P k n).memLp 2⟩

/-- **`ψ̂_{n,k}(u) = (2π)^{m/2} (−i)^{n+k} e^{−|u|²/2} uⁿ P_k(u)`**, the source's Fourier transform. -/
theorem cliffordHat_genCliffordHermiteWaveletSchwartz (hm : 0 < m) (n : ℕ) (u : E) :
    cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  rw [cliffordHat, genCliffordHermiteWaveletSchwartz_eq hP hPm]
  exact integral_cexp_smul_genCliffordHermiteWavelet hP hPm hm n u

/-- **`ψ̂_{n,k}(u) = (2π)^{m/2} (−i)ⁿ uⁿ P_k(i∂_u) e^{−|u|²/2}`**, with `P_k(i∂_u) = iᵏ P_k(∂_u)` for
`P_k` homogeneous of degree `k` (the coefficients acting on the left). -/
theorem integral_cexp_smul_genCliffordHermiteWavelet_diffOp (hm : 0 < m) (n : ℕ) (u : E) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x)) =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n * Complex.I ^ k) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n *
          cliffordPolynomialDiffOp P (fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) (WithLp.ofLp u)) := by
  rw [integral_cexp_smul_genCliffordHermiteWavelet hP hPm hm n u,
    cliffordPolynomialDiffOp_gaussian_of_harmonic hP (PolynomialMonogenic.polynomialHarmonic P hPm),
    mul_smul_comm, map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [gaussian, neg_pow Complex.I, pow_add]
  push_cast
  ring

end Monogenic

/-- `ψ̂_{n,k}` is a product of the Gaussian with a polynomial homogeneous of degree `n + k`:
`uⁿ P_k(u)` is the realization of `xⁿ P_k`. -/
theorem polynomialPosition_iterate_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (n : ℕ) :
    polynomialPosition^[n] P ∈ homogeneousCliffordSubmodule m (k + n) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact polynomialPosition_mem_homogeneous ih

/-- The realization of `xⁿ P` is `xⁿ P(x)`. -/
theorem cliffordPolynomialRealize_iterate_polynomialPosition (P : CliffordPolynomial m) (n : ℕ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialPosition^[n] P) x = ιₘ x ^ n * cliffordPolynomialRealize m P x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cliffordPolynomialRealize_polynomialPosition, smoothPosition, ih, pow_succ',
      mul_assoc]

/-- `(xⁿ)‾ xⁿ = |x|^{2n}`. -/
theorem cliffordConj_ι_pow_mul_ι_pow (y : EuclideanPoint m) (n : ℕ) :
    cliffordConj (ιₘ y ^ n) * ιₘ y ^ n = (euclideanNormSq y ^ n) • (1 : EuclideanCliffordAlgebra m) := by
  induction n with
  | zero => simp [cliffordConj_one]
  | succ n ih =>
    rw [pow_succ, cliffordConj_mul, cliffordConj_ι, neg_mul, neg_mul, mul_assoc, ← mul_assoc (cliffordConj _), ih,
      smul_mul_assoc, one_mul, mul_smul_comm, ι_mul_ι_self, smul_smul, ← neg_smul, pow_succ]
    congr 1
    ring

/-- `|uᵗ A|² = |u|^{2t} |A|²` in `ℂ_m`. -/
theorem norm_sq_cliffordC_ι_pow_mul (x : EuclideanPoint m) (t : ℕ) (A : EuclideanCliffordAlgebra m) :
    ‖cliffordC m (ιₘ x ^ t * A)‖ ^ 2 = euclideanNormSq x ^ t * ‖cliffordC m A‖ ^ 2 := by
  rw [norm_cliffordC_sq, norm_cliffordC_sq, cliffordConj_mul, mul_assoc, ← mul_assoc (cliffordConj (ιₘ x ^ t)),
    cliffordConj_ι_pow_mul_ι_pow, smul_mul_assoc, one_mul, mul_smul_comm, map_smul, smul_eq_mul]

/-- **`ψ̂_{n,k}‾ ψ̂_{n,k}` is real valued** when `P̄_k P_k` is. -/
theorem exists_cliffordDagger_cliffordHat_mul_genCliffordHermiteWaveletSchwartz (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m P x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) r) (n : ℕ) (u : E) :
    ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u))
      (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u) = (r : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := hreal (WithLp.ofLp u)
  refine ⟨‖((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
    (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)‖ ^ 2 * (euclideanNormSq (WithLp.ofLp u) ^ n * r), ?_⟩
  rw [cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm hm, cliffordDagger_smul_cliffordC,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, smul_smul,
    Complex.conj_mul', cliffordConj_mul, mul_assoc (cliffordConj (cliffordPolynomialRealize m P _)),
    ← mul_assoc (cliffordConj (ιₘ _ ^ n)),
    cliffordConj_ι_pow_mul_ι_pow, smul_mul_assoc, one_mul, mul_smul_comm, hr, Algebra.algebraMap_eq_smul_one,
    smul_smul, map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ## Zero momentum implies admissibility -/

/-- **`∫ |𝓕ψ(u)|²/|u|ᵐ du < ∞` for a Schwartz `ψ` of zero momentum**, `m ≥ 1`: `𝓕ψ(0) = ∫ ψ = 0`, so
`|𝓕ψ(u)| ≤ L |u|` (the derivative of `𝓕ψ` is bounded) and `|𝓕ψ(u)|²/|u|ᵐ ≤ L |u|^{1−m} |𝓕ψ(u)|`. -/
theorem integrable_norm_sq_fourier_div_of_integral_eq_zero (hm : 0 < m) (ψ : 𝓢(E, V)) (h0 : ∫ x, ψ x = 0) :
    Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m := by
  have hF0 : (𝓕 ψ : 𝓢(E, V)) (0 : E) = 0 := by
    rw [fourier_eq_cliffordHat, smul_zero, ← h0]
    simp only [cliffordHat, inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul]
  set L := SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ)
  have hlip : ∀ u : E, ‖𝓕 ψ u‖ ≤ L * ‖u‖ := fun u => by
    have h := (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (f := ⇑(𝓕 ψ : 𝓢(E, V))) (C := L) (fun x _ => (𝓕 ψ).differentiableAt) (fun x _ => by
        rw [← norm_iteratedFDeriv_one]; exact (𝓕 ψ).norm_iteratedFDeriv_le_seminorm ℝ 1 x)
      (Set.mem_univ 0) (Set.mem_univ u)
    rwa [hF0, sub_zero, sub_zero] at h
  have hσ : -(Module.finrank ℝ E : ℝ) < (1 : ℝ) - m := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hI := (integrable_norm_rpow_mul_schwartz (𝓕 ψ) hσ).const_mul L
  refine hI.mono' (((𝓕 ψ).continuous.norm.pow 2).measurable.div
    (measurable_norm.pow_const m)).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, zero_pow hm.ne', div_zero]
    exact mul_nonneg (by positivity) (by positivity)
  · have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast, div_le_iff₀ (by positivity), sq]
    calc ‖𝓕 ψ u‖ * ‖𝓕 ψ u‖ ≤ (L * ‖u‖) * ‖𝓕 ψ u‖ := by gcongr; exact hlip u
      _ = L * (‖u‖ / ‖u‖ ^ m * ‖𝓕 ψ u‖) * ‖u‖ ^ m := by field_simp

/-- **`∫ |ψ̂(u)|²/|u|ᵐ du < ∞` for a Schwartz `ψ` of zero momentum**, in the source's Fourier
transform `ψ̂(u) = 𝓕ψ(u/2π)`, `m ≥ 1`. -/
theorem integrable_norm_sq_cliffordHat_div_of_integral_eq_zero (hm : 0 < m) (ψ : 𝓢(E, V))
    (h0 : ∫ x, ψ x = 0) : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m := by
  have h2 : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h := ((integrable_norm_sq_fourier_div_of_integral_eq_zero hm ψ h0).comp_smul h2).const_mul
    ((2 * π) ^ m)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * π)), mul_pow]
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  by_cases hu : ‖u‖ = 0
  · simp [hu, zero_pow hm.ne']
  · field_simp
    rw [div_pow, mul_pow]
    field_simp

/-- **The generalized Clifford–Hermite wavelets have zero momentum**: `∫ ψ_{n,k} = ψ̂_{n,k}(0) = 0`
for `(n, k) ≠ (0, 0)`. -/
theorem integral_genCliffordHermiteWaveletSchwartz_eq_zero (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    ∫ x, genCliffordHermiteWaveletSchwartz m P k n x = 0 := by
  have h0 : cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) 0 =
      ∫ x, genCliffordHermiteWaveletSchwartz m P k n x := by
    simp only [cliffordHat, inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul]
  rw [← h0, cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm hm]
  have hz : ιₘ (WithLp.ofLp (0 : E)) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp (0 : E)) = 0 := by
    rcases h with hn | hk
    · rw [WithLp.ofLp_zero, map_zero, zero_pow hn, zero_mul]
    · have h1 := cliffordPolynomialRealize_smul_of_mem_homogeneous hP (0 : ℝ) (0 : EuclideanPoint m)
      rw [smul_zero, zero_pow hk, zero_smul] at h1
      rw [WithLp.ofLp_zero, h1, mul_zero]
  rw [hz, map_zero, smul_zero]

/-- **The admissibility condition for `ψ_{n,k}`**, `(n, k) ≠ (0, 0)`: `∫ |ψ̂_{n,k}(u)|²/|u|ᵐ du < ∞`. -/
theorem integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {n : ℕ}
    (h : n ≠ 0 ∨ k ≠ 0) :
    Integrable fun u : E => ‖cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u‖ ^ 2 / ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_div_of_integral_eq_zero hm _
    (integral_genCliffordHermiteWaveletSchwartz_eq_zero hm hP hPm h)

/-! ## The generalized Clifford–Hermite continuous wavelet transform -/

local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **`T_{n,k} f(a, b, s) = a^{−m/2} ∫ s e^{−|x−b|²/(2a²)} H_{n,k}(y) P_k(y) f(x) dx`**, `y = s̄ (x − b) s / a`,
`a ≠ 0`. -/
theorem cliffordSpinAdjointTransform_genCliffordHermiteWaveletSchwartz {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) (f : E → V) {a : ℝ}
    (ha : a ≠ 0) (b : E) (s : Spin) :
    cliffordSpinAdjointTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s = (a ^ (-(m : ℝ) / 2)) •
      ∫ x, cliffordCoordMul (cliffordMulC (s : EuclideanCliffordAlgebra m)
        (cliffordC m (Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
          (cliffordHermiteRadial m k n (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b))) *
            cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b))))))) (f x) := by
  rw [cliffordSpinAdjointTransform_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [genCliffordHermiteWaveletSchwartz_apply hP hPm, genCliffordHermiteWavelet, ← norm_sq_eq_euclideanNormSq_ofLp,
    norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  congr 5
  field_simp

/-- **[BS01b, THEOREM (ii)]**: for `P_k ∈ M_k` with `P̄_k P_k` real valued and `(n, k) ≠ (0, 0)`, `ψ_{n,k}`
satisfies the admissibility conditions, `m ≥ 1`. -/
theorem cliffordSpinAdjointAdmissible_genCliffordHermiteWaveletSchwartz (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m P x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) r) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    CliffordSpinAdjointAdmissible (genCliffordHermiteWaveletSchwartz m P k n) :=
  cliffordSpinAdjointAdmissible_of_cliffordHat _
    (exists_cliffordDagger_cliffordHat_mul_genCliffordHermiteWaveletSchwartz hm hP hPm hreal n)
    (integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div hm hP hPm h)

end CliffordAnalysis
