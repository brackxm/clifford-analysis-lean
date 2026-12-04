/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TwoSidedHermiteHeat
public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteWavelet

/-!
# The generalized Clifford–Hermite wavelets and the heat equation

[BS01b, §3]: the generalized Clifford–Hermite wavelets `ψ_{n,k}` (`genCliffordHermiteWavelet`), `P_k`
an inner spherical monogenic of degree `k`, and their rotated dilated translates

`ψ^{a,b,s}_{n,k}(x) = a^{−m/2} ψ̄_{n,k}(s̄ (x − b) s / a) s̄`

(`genCliffordHermiteSpinFamily`, the family of `Transform/CliffordWaveletAdjointRotation.lean`):

* `twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet`, `waveletOp_genCliffordHermiteWavelet` —
  `ψ_{n,k} = ψ_{n,0,k}` of `Transform/TwoSidedHermiteWavelet.lean`, smooth with
  `(Δ + E + m + k + n) ψ_{n,k} = 0`; `neg_smoothDirac_genCliffordHermiteWavelet` — `−∂ψ_{n,k} = ψ_{n+1,k}`;
* `genCliffordHermiteWavelet_smul_eq` — `ψ_{n,k}(x/√(2t)) = (−1)ⁿ (2t)^{n/2} ∂ⁿ(e^{−|x|²/(4t)} P_k(x/√(2t)))`;
* `hasDerivAt_rpow_smul_genCliffordHermiteWavelet` — `(∂_t − Δ)(t^α ψ_{n,k}(x/√(2t)))
  = ((α + (m + k + n)/2)/t) t^α ψ_{n,k}(x/√(2t))`, so `t^{−(m+n+k)/2} ψ_{n,k}(x/√(2t))` solves the heat
  equation;
* `hasDerivAt_genCliffordHermiteSpinFamily_sqrt` — **the modified heat equation**
  `(∂_t − Δ_b − (m + 2(n + k))/(4t)) ψ^{√(2t),b,s}_{n,k}(x) = 0`, and
  `eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily_heat` — the wavelets do not solve the heat equation;
* `smoothRightDirac_genCliffordHermiteSpinFamily`, `hasDerivAt_genCliffordHermiteSpinFamily_system` — the first
  order system `a (ψ^{a,b,s}_{n,k}) ∂_b + ψ^{a,b,s}_{n+1,k} = 0`,
  `a (∂_t − (m + 2(n + k))/(4t)) ψ^{a,b,s}_{n,k} − (ψ^{a,b,s}_{n+1,k}) ∂_b = 0`, `a = √(2t)`;
* `hasDerivAt_genCliffordHermiteUmbrella` — the wavelet differential equation
  `(∂_t − Δ_b − (1/(4t)) ∂_{x₀}) Ψ = 0` for `Ψ = e^{(2(n+k)+m) x₀} ψ̄^{√(2t),b,s}_{n,k}`;
* the printed forms of [BS01b, §3] with `m − k` and `n − k` in place of `m + k` and `n + k` are false,
  `m ≥ 2`: `exists_monogenic_degree_one` is the witness `P_1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)
local notation "Cl" => EuclideanCliffordAlgebra m

/-! ## The wavelets `ψ_{n,k}` -/

section Wavelet

variable {k : ℕ} {P : CliffordPolynomial m}

/-- `(−∂)ⁿ (e^{−|x|²/2} P_k) = ψ_{n,k}`: the two-sided wavelet `ψ_{n,0,k}` is `ψ_{n,k}`. -/
theorem twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) : twoSidedHermiteWavelet P n 0 = genCliffordHermiteWavelet P k n := by
  funext x
  have h := exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm n x
  rw [genCliffordHermiteWavelet, ← h, smul_smul, ← Real.exp_add,
    show -euclideanNormSq x / 2 + euclideanNormSq x / 2 = 0 by ring, Real.exp_zero, one_smul]
  rfl

/-- **`ψ_{n,k}` is smooth with `(Δ + E + m + k + n) ψ_{n,k} = 0`**. -/
theorem waveletOp_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    CliffordSmooth (genCliffordHermiteWavelet P k n) ∧
      waveletOp ((m : ℝ) + k + n) (genCliffordHermiteWavelet P k n) = 0 := by
  have h := waveletOp_twoSidedHermiteWavelet hP (PolynomialMonogenic.polynomialHarmonic P hPm) n 0
  rw [twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet hP hPm, Nat.cast_zero, add_zero] at h
  exact h

/-- **`−∂ψ_{n,k} = ψ_{n+1,k}`**. -/
theorem neg_smoothDirac_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    -smoothDirac (genCliffordHermiteWavelet P k n) = genCliffordHermiteWavelet P k (n + 1) := by
  rw [← twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet hP hPm,
    ← twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet hP hPm]
  simp only [twoSidedHermiteWavelet, Function.iterate_zero_apply, Function.iterate_succ_apply']

/-- **`ψ_{n,k}(x/√(2t)) = (−1)ⁿ (2t)^{n/2} ∂ⁿ(e^{−|x|²/(4t)} P_k(x/√(2t)))`**, `t > 0`. -/
theorem genCliffordHermiteWavelet_smul_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x) =
      ((-1) ^ n * (2 * t) ^ ((n : ℝ) / 2)) • smoothDirac^[n] (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
        cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x := by
  have h2t : 0 < 2 * t := by positivity
  have hc := iterate_smoothDirac_comp_smul n (fun y => gaussian y • cliffordPolynomialRealize m P y)
    ((2 * t) ^ (-(1 : ℝ) / 2)) x
  simp only [gaussian_rpow_smul ht] at hc
  have he : (2 * t) ^ ((n : ℝ) / 2) * ((2 * t) ^ (-(1 : ℝ) / 2)) ^ n = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2t.le, ← Real.rpow_add h2t,
      show (n : ℝ) / 2 + -(1 : ℝ) / 2 * n = 0 by ring, Real.rpow_zero]
  rw [hc, genCliffordHermiteWavelet_eq_iterate_smoothDirac hP hPm, smul_smul, mul_assoc, he, mul_one]
  rfl

/-- **`(−1)ⁿ 2^{−n/2} t^{−n/2} t^{−(m−k)/2} ψ_{n,k}(x/√(2t)) = ∂ⁿ(t^{−(m−k)/2} e^{−|x|²/(4t)} P_k(x/√(2t)))`**,
`t > 0` (the exponent `−(m − k)/2` as printed; any real exponent would do). -/
theorem rpow_smul_genCliffordHermiteWavelet_smul_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    ((-1) ^ n * 2 ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * t ^ (-((m : ℝ) - k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x) =
      smoothDirac^[n] (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
        cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x := by
  have h : (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
      cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) =
        t ^ (-((m : ℝ) - k) / 2) • fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x') := by
    funext x'; simp only [Pi.smul_apply, smul_smul]
  rw [h, iterate_smoothDirac_real_smul, Pi.smul_apply, genCliffordHermiteWavelet_smul_eq hP hPm n ht, smul_smul]
  congr 1
  rw [Real.mul_rpow (by norm_num) ht.le]
  have h1 : (2 : ℝ) ^ (-(n : ℝ) / 2) * 2 ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, show -(n : ℝ) / 2 + n / 2 = 0 by ring, Real.rpow_zero]
  have h2 : t ^ (-(n : ℝ) / 2) * t ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ht, show -(n : ℝ) / 2 + n / 2 = 0 by ring, Real.rpow_zero]
  have h3 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc _ = t ^ (-((m : ℝ) - k) / 2) * (((-1 : ℝ) ^ n * (-1) ^ n) * (2 ^ (-(n : ℝ) / 2) * 2 ^ ((n : ℝ) / 2)) *
        (t ^ (-(n : ℝ) / 2) * t ^ ((n : ℝ) / 2))) := by ring
    _ = _ := by rw [h3, h1, h2]; ring

end Wavelet

/-! ## The heat equation for `t^α ψ_{n,k}(x/√(2t))` -/

section Heat

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **`(∂_t − Δ)(t^α ψ_{n,k}(x/√(2t))) = ((α + (m + k + n)/2)/t) t^α ψ_{n,k}(x/√(2t))`**, `t > 0`. -/
theorem hasDerivAt_rpow_smul_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ α) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ α) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        ((α + ((m : ℝ) + k + n) / 2) / t) •
          ((t ^ α) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  have hW := waveletOp_genCliffordHermiteWavelet hP hPm n
  have key := hasDerivAt_rpow_smul_dilate_heat hW.1 hW.2 1 α ht 0 x
  simp only [one_mul, sub_zero] at key
  exact key

/-- A wrong coefficient fails: if `t^α ψ_{n,k}(x/√(2t))` satisfied `∂_t u = Δu + β u` at `t` with
`β ≠ (α + (m + k + n)/2)/t`, then `ψ_{n,k}(x/√(2t)) = 0`. -/
theorem eq_zero_of_hasDerivAt_rpow_smul_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (α β : ℝ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m)
    (hβ : β ≠ (α + ((m : ℝ) + k + n) / 2) / t)
    (h : HasDerivAt (fun r => 𝔈 ((r ^ α) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ α) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        β • ((t ^ α) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t) :
    genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x) = 0 := by
  have hW := waveletOp_genCliffordHermiteWavelet hP hPm n
  have h0 := eq_zero_of_hasDerivAt_rpow_smul_dilate hW.1 hW.2 1 α β one_ne_zero ht 0 x hβ
    (by simpa only [one_mul, sub_zero] using h)
  rwa [sub_zero] at h0

/-- **`(∂_t − Δ)(t^a t^b ψ_{n,k}(x/√(2t))) = ((a + b + (m + k + n)/2)/t) t^a t^b ψ_{n,k}(x/√(2t))`**. -/
theorem hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a b : ℝ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ a * r ^ b) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ a * t ^ b) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        ((a + b + ((m : ℝ) + k + n) / 2) / t) •
          ((t ^ a * t ^ b) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  have h := hasDerivAt_rpow_smul_genCliffordHermiteWavelet hP hPm n (a + b) ht x
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    rw [Real.rpow_add hr]
  · rw [Real.rpow_add ht]

/-- **`(∂_t − Δ)(t^{−(m+n+k)/2} ψ_{n,k}(x/√(2t))) = 0`**, `t > 0`. -/
theorem hasDerivAt_rpow_smul_genCliffordHermiteWavelet_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + n + k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + n + k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  refine (hasDerivAt_rpow_smul_genCliffordHermiteWavelet hP hPm n _ ht x).congr_deriv ?_
  rw [show (-((m : ℝ) + n + k) / 2 + ((m : ℝ) + k + n) / 2) / t = 0 by ring, zero_smul, add_zero]

/-- **`(∂_t − Δ)(t^{−(m+2(n+k))/4} t^{−m/4} ψ_{n,k}(x/√(2t))) = 0`**, `t > 0`. -/
theorem hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + 2 * ((n : ℝ) + k)) / 4) * r ^ (-(m : ℝ) / 4)) •
        genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + 2 * ((n : ℝ) + k)) / 4) * t ^ (-(m : ℝ) / 4)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  refine (hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet hP hPm n _ _ ht x).congr_deriv ?_
  rw [show (-((m : ℝ) + 2 * ((n : ℝ) + k)) / 4 + -(m : ℝ) / 4 + ((m : ℝ) + k + n) / 2) / t = 0 by ring, zero_smul,
    add_zero]

/-- **`(∂_t − Δ − (m + 2(n + k))/(4t))(t^{−m/4} ψ_{n,k}(x/√(2t))) = 0`**, `t > 0`. -/
theorem hasDerivAt_rpow_quarter_smul_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        (((m : ℝ) + 2 * ((n : ℝ) + k)) / (4 * t)) •
          ((t ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  refine (hasDerivAt_rpow_smul_genCliffordHermiteWavelet hP hPm n _ ht x).congr_deriv ?_
  rw [show (-(m : ℝ) / 4 + ((m : ℝ) + k + n) / 2) / t = ((m : ℝ) + 2 * ((n : ℝ) + k)) / (4 * t) by
    field_simp; ring]

end Heat

/-! ## The rotated wavelets -/

section Family

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **The rotated dilated translates** of [BS01b, §2.4]:
`ψ^{a,b,s}_{n,k}(x) = a^{−m/2} ψ̄_{n,k}(s̄ (x − b) s / a) s̄`. -/
def genCliffordHermiteSpinFamily (P : CliffordPolynomial m) (k n : ℕ) (a : ℝ) (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) : Cl :=
  (a ^ (-(m : ℝ) / 2)) • (cliffordConj (genCliffordHermiteWavelet P k n (spinPointRotation s (a⁻¹ • (x - b)))) *
    star (s : Cl))

/-- **`ψ^{√(2t),b,s}_{n,k}(x) = (2t)^{−m/4} ψ̄_{n,k}(s̄ (x − b) s/√(2t)) s̄`**, `t ≥ 0`. -/
theorem genCliffordHermiteSpinFamily_sqrt (P : CliffordPolynomial m) (k n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) :
    genCliffordHermiteSpinFamily P k n √(2 * t) b s x = ((2 * t) ^ (-(m : ℝ) / 4)) •
      (cliffordConj (genCliffordHermiteWavelet P k n (spinPointRotation s ((√(2 * t))⁻¹ • (x - b)))) *
        star (s : Cl)) := by
  rw [genCliffordHermiteSpinFamily, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) / 4 by ring]

/-- `v ↦ (v s)‾`. -/
def spinConjMulLinearMap (s : Spin) : Cl →ₗ[ℝ] Cl := cliffordConj ∘ₗ LinearMap.mulRight ℝ (s : Cl)

/-- `ψ^{a,b,s}_{n,k} = (ψ^{a,b,s}_{n,0,k} s)‾`, `ψ^{a,b,s}_{n,0,k} = a^{−m/2} s ψ_{n,k}(s̄ (x − b) s / a) s̄` the
family of `Transform/TwoSidedHermiteHeat.lean`. -/
theorem genCliffordHermiteSpinFamily_eq (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) :
    genCliffordHermiteSpinFamily P k n a b s x = spinConjMulLinearMap s (twoSidedHermiteWaveletFamily P n 0 a b s x) := by
  rw [genCliffordHermiteSpinFamily, twoSidedHermiteWaveletFamily, twoSidedHermiteWavelet_zero_eq_genCliffordHermiteWavelet hP hPm,
    spinConjMulLinearMap, LinearMap.comp_apply, LinearMap.mulRight_apply, spinRotateFun, smul_mul_assoc,
    cliffordConj.map_smul, mul_assoc _ (star (s : Cl)), spinGroup.star_mul_self_of_mem s.2, mul_one, cliffordConj_mul, cliffordConj_eq_star (s : Cl)]

/-- `(ψ^{a,b,s}_{n,k})‾ = ψ^{a,b,s}_{n,0,k} s = a^{−m/2} s ψ_{n,k}(s̄ (x − b) s / a)`. -/
theorem cliffordConj_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) :
    cliffordConj (genCliffordHermiteSpinFamily P k n a b s x) = twoSidedHermiteWaveletFamily P n 0 a b s x * s := by
  rw [genCliffordHermiteSpinFamily_eq hP hPm, spinConjMulLinearMap, LinearMap.comp_apply, cliffordConj_cliffordConj,
    LinearMap.mulRight_apply]

/-- A linear map of the values commutes with `∂_t`, in the coordinates of `ℝ_{0,m}`. -/
theorem hasDerivAt_cliffordLinearMap {F : ℝ → Cl} {D : Cl} {t : ℝ} (h : HasDerivAt (fun r => 𝔈 (F r)) (𝔈 D) t)
    (L : Cl →ₗ[ℝ] Cl) : HasDerivAt (fun r => 𝔈 (L (F r))) (𝔈 (L D)) t := by
  have h1 := (cliffordCoordinateMap L).hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def, cliffordCoordinateMap_apply] using h1

/-- A linear map of the values commutes with `Δ_b` on the two-sided family. -/
theorem smoothLaplacian_linearMap_twoSidedHermiteWaveletFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (b x : EuclideanPoint m) (L : Cl →ₗ[ℝ] Cl) :
    smoothLaplacian (fun b' => L (twoSidedHermiteWaveletFamily P n 0 a b' s x)) b =
      L (smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P n 0 a b' s x) b) :=
  smoothLaplacian_comp_linearMap_apply L (((cliffordSmooth_twoSidedHermiteWaveletFamily_right hP
    (PolynomialMonogenic.polynomialHarmonic P hPm) n 0 a s x).cliffordContDiff 2).contDiffAt)

/-- A linear map of the values carries the modified heat equation of the two-sided family. -/
theorem hasDerivAt_linearMap_twoSidedHermiteWaveletFamily_sqrt (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m)
    (L : Cl →ₗ[ℝ] Cl) :
    HasDerivAt (fun r => 𝔈 (L (twoSidedHermiteWaveletFamily P n 0 √(2 * r) b s x)))
      (𝔈 (smoothLaplacian (fun b' => L (twoSidedHermiteWaveletFamily P n 0 √(2 * t) b' s x)) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • L (twoSidedHermiteWaveletFamily P n 0 √(2 * t) b s x))) t := by
  have h := hasDerivAt_cliffordLinearMap (hasDerivAt_twoSidedHermiteWaveletFamily_sqrt hP
    (PolynomialMonogenic.polynomialHarmonic P hPm) n 0 s ht b x) L
  refine h.congr_deriv ?_
  rw [smoothLaplacian_linearMap_twoSidedHermiteWaveletFamily hP hPm, map_add, map_smul]
  push_cast
  ring_nf

/-- **The modified heat equation** [BS01b, §3.1], corrected:
`(∂_t − Δ_b − (m + 2(n + k))/(4t)) ψ^{√(2t),b,s}_{n,k}(x) = 0`, `t > 0`. -/
theorem hasDerivAt_genCliffordHermiteSpinFamily_sqrt (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t := by
  simp_rw [genCliffordHermiteSpinFamily_eq hP hPm]
  exact hasDerivAt_linearMap_twoSidedHermiteWaveletFamily_sqrt hP hPm n s ht b x _

/-- The same for `(ψ^{√(2t),b,s}_{n,k})‾`. -/
theorem hasDerivAt_cliffordConj_genCliffordHermiteSpinFamily_sqrt (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * r) b s x)))
      (𝔈 (smoothLaplacian (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b' s x)) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b s x))) t := by
  simp_rw [cliffordConj_genCliffordHermiteSpinFamily hP hPm]
  exact hasDerivAt_linearMap_twoSidedHermiteWaveletFamily_sqrt hP hPm n s ht b x (LinearMap.mulRight ℝ (s : Cl))

/-- A wrong coefficient fails the modified heat equation: if `∂_t ψ = Δ_b ψ + β ψ` with
`β ≠ (m + 2(n + k))/(4t)`, then `ψ^{√(2t),b,s}_{n,k}(x) = 0`. -/
theorem eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) {β : ℝ}
    (hβ : β ≠ ((m : ℝ) + 2 * (n + k)) / (4 * t))
    (h : HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
        β • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t) :
    genCliffordHermiteSpinFamily P k n √(2 * t) b s x = 0 := by
  have h3 := smul_eq_of_hasDerivAt_add h (hasDerivAt_genCliffordHermiteSpinFamily_sqrt hP hPm n s ht b x)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  exact h3.resolve_left (sub_ne_zero.2 hβ)

/-- **The wavelets are no longer solutions of the heat equation** [BS01b, §3.1], `m ≥ 1`: if
`∂_t ψ^{√(2t),b,s}_{n,k}(x) = Δ_b ψ^{√(2t),b,s}_{n,k}(x)` then `ψ^{√(2t),b,s}_{n,k}(x) = 0`. -/
theorem eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily_heat (hm : 0 < m)
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m)
    (h : HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b)) t) :
    genCliffordHermiteSpinFamily P k n √(2 * t) b s x = 0 := by
  refine eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily hP hPm n s ht b x (β := 0) ?_ (by simpa using h)
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact (div_pos (by positivity) (by positivity)).ne

end Family

/-! ## The first-order system -/

section System

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **`a ∂_b ψ_{n,k}((x − b)/a) = ψ_{n+1,k}((x − b)/a)`**, `a ≠ 0` (for `a = √(2t)`). -/
theorem smul_smoothDirac_genCliffordHermiteWavelet_right (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {a : ℝ} (ha : a ≠ 0) (b x : EuclideanPoint m) :
    a • smoothDirac (fun b' => genCliffordHermiteWavelet P k n (a⁻¹ • (x - b'))) b =
      genCliffordHermiteWavelet P k (n + 1) (a⁻¹ • (x - b)) := by
  rw [smoothDirac_comp_smul_sub_right, smul_smul, mul_neg, mul_inv_cancel₀ ha, neg_smul, one_smul,
    ← Pi.neg_apply, neg_smoothDirac_genCliffordHermiteWavelet hP hPm]

/-- The matrix substitution of `Smooth/LinearSubstitution.lean` is the rotation `y ↦ s̄ y s`. -/
theorem linearSubstMap_spinMatrix_eq_spinPointRotation (s : Spin) (y : EuclideanPoint m) :
    linearSubstMap (spinMatrix s) y = spinPointRotation s y :=
  cliffordι_injective (euclideanQuadraticForm m) (by rw [ι_linearSubstMap_spinMatrix, ι_spinPointRotation])

/-- `(ψ^{a,b,s}_{n,k})‾ = a^{−m/2} s φ(s̄ b s)`, `φ(z) = ψ_{n,k}(a⁻¹(s̄ x s − z))`: the action `L(s)` of
`Smooth/LinearSubstitution.lean`. -/
theorem cliffordConj_genCliffordHermiteSpinFamily_eq_smoothSpinAction (n : ℕ) (a : ℝ) (s : Spin)
    (x : EuclideanPoint m) :
    (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) =
      (a ^ (-(m : ℝ) / 2)) • smoothSpinAction s
        (fun z => genCliffordHermiteWavelet P k n (a⁻¹ • (spinPointRotation s x - z))) := by
  funext b'
  rw [genCliffordHermiteSpinFamily, cliffordConj.map_smul, cliffordConj_mul, cliffordConj_eq_star (star _), star_star,
    cliffordConj_cliffordConj, Pi.smul_apply, smoothSpinAction, linearSubstMap_spinMatrix_eq_spinPointRotation,
    map_smul, map_sub]

theorem cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (x : EuclideanPoint m) :
    CliffordSmooth fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x) := by
  rw [cliffordConj_genCliffordHermiteSpinFamily_eq_smoothSpinAction]
  exact (((waveletOp_genCliffordHermiteWavelet hP hPm n).1.comp_smul_sub a⁻¹ _).smoothSpinAction s).real_smul _

/-- **`∂_b (ψ^{a,b,s}_{n,k})‾ = a⁻¹ (ψ^{a,b,s}_{n+1,k})‾`**. -/
theorem smoothDirac_cliffordConj_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (b x : EuclideanPoint m) :
    smoothDirac (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) b =
      a⁻¹ • cliffordConj (genCliffordHermiteSpinFamily P k (n + 1) a b s x) := by
  have hG := (waveletOp_genCliffordHermiteWavelet hP hPm n).1.comp_smul_sub a⁻¹ (spinPointRotation s x)
  have h2 := congrFun (cliffordConj_genCliffordHermiteSpinFamily_eq_smoothSpinAction (P := P) (k := k) (n + 1) a s x) b
  rw [cliffordConj_genCliffordHermiteSpinFamily_eq_smoothSpinAction, smoothDirac_real_smul, Pi.smul_apply,
    smoothDirac_smoothSpinAction_apply s (hG.differentiable_cliffordCoordinates _), h2, Pi.smul_apply,
    smoothSpinAction, smoothSpinAction, smoothDirac_comp_smul_sub_right, neg_smul, ← smul_neg,
    ← Pi.neg_apply (smoothDirac (genCliffordHermiteWavelet P k n)), neg_smoothDirac_genCliffordHermiteWavelet hP hPm,
    mul_smul_comm, smul_comm]

/-- **`(ψ^{a,b,s}_{n,k}) ∂_b = −a⁻¹ ψ^{a,b,s}_{n+1,k}`**, the right Dirac operator in `b`. -/
theorem smoothRightDirac_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (b x : EuclideanPoint m) :
    smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k n a b' s x) b =
      -(a⁻¹ • genCliffordHermiteSpinFamily P k (n + 1) a b s x) := by
  have h := smoothRightDirac_cliffordConj (x := b)
    ((cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s x).differentiable_cliffordCoordinates b)
  simp only [cliffordConj_cliffordConj] at h
  rw [h, smoothDirac_cliffordConj_genCliffordHermiteSpinFamily hP hPm, cliffordConj.map_smul, cliffordConj_cliffordConj]

/-- **The first equation of the system**: `a (ψ^{a,b,s}_{n,k}) ∂_b + ψ^{a,b,s}_{n+1,k} = 0`, `a ≠ 0`. -/
theorem smul_smoothRightDirac_genCliffordHermiteSpinFamily_add (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {a : ℝ} (ha : a ≠ 0) (s : Spin) (b x : EuclideanPoint m) :
    a • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k n a b' s x) b +
      genCliffordHermiteSpinFamily P k (n + 1) a b s x = 0 := by
  rw [smoothRightDirac_genCliffordHermiteSpinFamily hP hPm, smul_neg, smul_smul, mul_inv_cancel₀ ha, one_smul,
    neg_add_cancel]

/-- **`Δ_b ψ^{a,b,s}_{n,k} = a⁻¹ (ψ^{a,b,s}_{n+1,k}) ∂_b`**. -/
theorem smoothLaplacian_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (b x : EuclideanPoint m) :
    smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n a b' s x) b =
      a⁻¹ • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k (n + 1) a b' s x) b := by
  have hH := cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s x
  have hD : smoothDirac (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) =
      a⁻¹ • fun b' => cliffordConj (genCliffordHermiteSpinFamily P k (n + 1) a b' s x) :=
    funext fun b' => smoothDirac_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s b' x
  have hsq := congrFun (smoothDirac_sq hH) b
  rw [hD, smoothDirac_real_smul, Pi.smul_apply, Pi.neg_apply] at hsq
  have hR := smoothRightDirac_cliffordConj (x := b)
    ((cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily hP hPm (n + 1) a s x).differentiable_cliffordCoordinates b)
  simp only [cliffordConj_cliffordConj] at hR
  calc smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n a b' s x) b =
        smoothLaplacian (fun b' => cliffordConj (cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x))) b := by
          simp only [cliffordConj_cliffordConj]
    _ = cliffordConj (smoothLaplacian (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) b) :=
          smoothLaplacian_comp_linearMap_apply cliffordConj ((hH.cliffordContDiff 2).contDiffAt)
    _ = _ := by
          rw [← neg_neg (smoothLaplacian _ b), ← hsq, hR, map_neg, cliffordConj.map_smul, smul_neg]

/-- **The second equation of the system** [BS01b, §3.1], corrected:
`√(2t) (∂_t − (m + 2(n + k))/(4t)) ψ^{√(2t),b,s}_{n,k} − (ψ^{√(2t),b,s}_{n+1,k}) ∂_b = 0`, `t > 0`. -/
theorem hasDerivAt_genCliffordHermiteSpinFamily_system (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 ((√(2 * t))⁻¹ • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k (n + 1) √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t := by
  refine (hasDerivAt_genCliffordHermiteSpinFamily_sqrt hP hPm n s ht b x).congr_deriv ?_
  rw [smoothLaplacian_genCliffordHermiteSpinFamily hP hPm]

end System

/-! ## The wavelet differential equation -/

section Umbrella

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **The umbrella wavelets** `Ψ(x₀, x) = e^{λ x₀} ψ̄^{√(2t),b,s}_{n,k}(x)`. -/
def genCliffordHermiteUmbrella (P : CliffordPolynomial m) (k n : ℕ) (lam t x₀ : ℝ) (b : EuclideanPoint m) (s : Spin)
    (x : EuclideanPoint m) : Cl :=
  Real.exp (lam * x₀) • cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b s x)

/-- `∂_{x₀} Ψ = λ Ψ`. -/
theorem hasDerivAt_genCliffordHermiteUmbrella_x₀ (P : CliffordPolynomial m) (k n : ℕ) (lam t x₀ : ℝ)
    (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) :
    HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n lam t y₀ b s x))
      (𝔈 (lam • genCliffordHermiteUmbrella P k n lam t x₀ b s x)) x₀ := by
  have h := (((hasDerivAt_id x₀).const_mul lam).exp).smul_const
    (𝔈 (cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b s x)))
  convert h using 1
  · funext y₀
    simp only [genCliffordHermiteUmbrella, map_smul, id]
  · simp only [genCliffordHermiteUmbrella, map_smul, smul_smul, id, mul_one]
    rw [mul_comm]

/-- **`(∂_t − Δ_b) Ψ = ((m + 2(n + k))/(4t)) Ψ`**, for every `λ`, `t > 0`. -/
theorem hasDerivAt_genCliffordHermiteUmbrella_t (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) (lam : ℝ) {t : ℝ} (ht : 0 < t) (x₀ : ℝ)
    (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n lam r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n lam t x₀ b' s x) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteUmbrella P k n lam t x₀ b s x)) t := by
  have h := (hasDerivAt_cliffordConj_genCliffordHermiteSpinFamily_sqrt hP hPm n s ht b x).const_smul
    (Real.exp (lam * x₀))
  have hL : smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n lam t x₀ b' s x) b =
      Real.exp (lam * x₀) • smoothLaplacian
        (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b' s x)) b := by
    rw [show (fun b' => genCliffordHermiteUmbrella P k n lam t x₀ b' s x) = Real.exp (lam * x₀) •
        fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) from rfl,
      smoothLaplacian_real_smul (cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily hP hPm n _ s x),
      Pi.smul_apply]
  convert h using 1
  · funext r
    simp only [genCliffordHermiteUmbrella, map_smul, Pi.smul_apply]
  · rw [hL]
    simp only [genCliffordHermiteUmbrella, map_add, map_smul]
    module

/-- **The wavelet differential equation** [BS01b, §3.2], corrected (`λ = 2(n + k) + m`):
`(∂_t − Δ_b − (1/(4t)) ∂_{x₀}) Ψ = 0`, `t > 0`: whenever `D` is the `x₀`-derivative of `Ψ`,
`∂_t Ψ = Δ_b Ψ + (1/(4t)) D`. -/
theorem hasDerivAt_genCliffordHermiteUmbrella (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m)
    (D : Cl) (hD : HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t y₀ b s x))
      (𝔈 D) x₀) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t x₀ b' s x) b +
        (1 / (4 * t)) • D)) t := by
  have hD' := (euclideanCliffordCoordinateEquiv m).injective
    (hD.unique (hasDerivAt_genCliffordHermiteUmbrella_x₀ P k n _ t x₀ b s x))
  refine (hasDerivAt_genCliffordHermiteUmbrella_t hP hPm n s _ ht x₀ b x).congr_deriv ?_
  rw [hD', smul_smul]
  congr 2
  field_simp
  ring_nf

/-- **Other solutions of the wavelet differential equation**: `u = e^{x₀} t^{1/4}`, independent of
`b`, satisfies `∂_t u = Δ_b u + (1/(4t)) ∂_{x₀} u`, `t > 0`, with `∂_{x₀} u = u`. -/
theorem hasDerivAt_exp_mul_rpow_quarter (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((Real.exp x₀ * r ^ ((1 : ℝ) / 4)) • (1 : Cl))) (𝔈 (smoothLaplacian
      (fun _ : EuclideanPoint m => (Real.exp x₀ * t ^ ((1 : ℝ) / 4)) • (1 : Cl)) b +
        (1 / (4 * t)) • ((Real.exp x₀ * t ^ ((1 : ℝ) / 4)) • (1 : Cl)))) t ∧
      HasDerivAt (fun y₀ => Real.exp y₀ * t ^ ((1 : ℝ) / 4)) (Real.exp x₀ * t ^ ((1 : ℝ) / 4)) x₀ := by
  refine ⟨?_, (Real.hasDerivAt_exp x₀).mul_const _⟩
  have h := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 4) (Or.inl ht.ne')).const_mul (Real.exp x₀)).smul_const
    (𝔈 (1 : Cl))
  convert h using 1
  · funext r; rw [map_smul]
  · rw [smoothLaplacian_const, Pi.zero_apply, zero_add, smul_smul, map_smul]
    congr 1
    rw [show (1 : ℝ) / 4 - 1 = (1 : ℝ) / 4 + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
    field_simp

end Umbrella

/-! ## The printed forms of [BS01b, §3] -/

section Errata

/-- **A spherical monogenic of degree one** not vanishing at `e₁`, `m ≥ 2`: the monogenic part
`R₁ = (m − 1)/m x₁ + (1/m) x ∧ e₁` of `x₁` (`Smooth/HarmonicGradient.lean`), `R₁(e₁) = (m − 1)/m`. -/
theorem exists_monogenic_degree_one (hm : 2 ≤ m) :
    ∃ P : CliffordPolynomial m, P ∈ homogeneousCliffordSubmodule m 1 ∧ PolynomialMonogenic P ∧
      cliffordPolynomialRealize m P (Pi.single (⟨0, by omega⟩ : Fin m) 1) ≠ 0 := by
  set i : Fin m := ⟨0, by omega⟩
  have hS : (MvPolynomial.X i : MvPolynomial (Fin m) ℝ).IsHomogeneous (0 + 1) := MvPolynomial.isHomogeneous_X ℝ i
  have hΔ : ScalarHarmonic (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  refine ⟨harmonicMonogenicPart 0 (MvPolynomial.X i), harmonicMonogenicPart_mem_homogeneous hS,
    polynomialMonogenic_harmonicMonogenicPart (by omega) hS hΔ, ?_⟩
  have hg : scalarGradientAt (MvPolynomial.X i) (Pi.single i 1 : EuclideanPoint m) = Pi.single i 1 := by
    funext j
    simp [scalarGradientAt, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  rw [cliffordPolynomialRealize_harmonicMonogenicPart_eq (by omega) hS, hg, wedgeBivector_self, smul_zero, add_zero,
    MvPolynomial.eval_X, Pi.single_eq_same, mul_one]
  refine smul_ne_zero ?_ euclideanClifford_one_ne_zero
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_ne_zero (by linarith) (by linarith)

/-- `ψ_{0,1}(e₁) = e^{−1/2} R₁(e₁) ≠ 0`. -/
theorem genCliffordHermiteWavelet_zero_ne_zero {P : CliffordPolynomial m} {i : Fin m}
    (hP : cliffordPolynomialRealize m P (Pi.single i 1) ≠ 0) (k : ℕ) :
    genCliffordHermiteWavelet P k 0 (Pi.single i 1) ≠ 0 := by
  rw [genCliffordHermiteWavelet, (cliffordHermiteRadial_even_le_four k _).1, one_mul]
  exact smul_ne_zero (Real.exp_pos _).ne' hP

/-- The rotated wavelet `ψ^{1,0,1}_{0,1}` does not vanish at `e₁`. -/
theorem genCliffordHermiteSpinFamily_ne_zero {P : CliffordPolynomial m} {i : Fin m}
    (hP : cliffordPolynomialRealize m P (Pi.single i 1) ≠ 0) (k : ℕ) :
    genCliffordHermiteSpinFamily P k 0 √(2 * (1 / 2)) 0 1 ((spinPointRotation 1).symm (Pi.single i 1)) ≠ 0 := by
  have h1 : √(2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [genCliffordHermiteSpinFamily, h1, Real.one_rpow, one_smul, inv_one, one_smul, sub_zero,
    ContinuousLinearEquiv.apply_symm_apply, OneMemClass.coe_one, star_one, mul_one]
  intro h
  exact genCliffordHermiteWavelet_zero_ne_zero hP k (by simpa using congrArg cliffordConj h)

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **The printed coefficient `(m − k)/(2t)` is wrong**, `m ≥ 2`: for `P_k ∈ M_k`,
`(∂_t − Δ)(e^{−|x|²/(4t)} P_k(x/√(2t))) = ((m − k)/(2t)) e^{−|x|²/(4t)} P_k(x/√(2t))` fails for `k = 1`; the
coefficient is `(m + k)/(2t)` (`hasDerivAt_exp_smul_realize_heat`). -/
theorem not_forall_hasDerivAt_exp_smul_realize_monogenic_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) - k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 := smul_eq_of_hasDerivAt_add (h 1 P hP hPm (1 / 2) ht (Pi.single ⟨0, by omega⟩ 1))
    (hasDerivAt_exp_smul_realize_heat hP (PolynomialMonogenic.polynomialHarmonic P hPm) ht _)
  have hu : Real.exp (-euclideanNormSq (Pi.single (⟨0, by omega⟩ : Fin m) 1 : EuclideanPoint m) / (4 * (1 / 2))) •
      cliffordPolynomialRealize m P (((2 * (1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2)) • Pi.single ⟨0, by omega⟩ 1) ≠ 0 := by
    rw [rpow_two_mul_half, one_smul]
    exact smul_ne_zero (Real.exp_pos _).ne' hne
  have hc := smul_left_injective ℝ hu h3
  norm_num at hc
  linarith

/-- **The printed exponent `−(m − k)/2` is wrong**, `m ≥ 2`: `t^{−(m−k)/2} e^{−|x|²/(4t)} P_k(x/√(2t))` does
not solve the heat equation for `k = 1`; the exponent is `−(m + k)/2` (`hasDerivAt_rpow_exp_smul_realize_heat`). -/
theorem not_forall_hasDerivAt_rpow_exp_smul_realize_monogenic_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := h 1 P hP hPm (1 / 2) ht (Pi.single ⟨0, by omega⟩ 1)
  have h3 := smul_eq_of_hasDerivAt_add (a := 0) (by rw [zero_smul, add_zero]; exact h1)
    (hasDerivAt_rpow_exp_smul_realize hP (PolynomialMonogenic.polynomialHarmonic P hPm) _ ht _)
  have hu : ((1 / 2 : ℝ) ^ (-((m : ℝ) - ((1 : ℕ) : ℝ)) / 2) * Real.exp (-euclideanNormSq
      (Pi.single (⟨0, by omega⟩ : Fin m) 1 : EuclideanPoint m) / (4 * (1 / 2)))) •
      cliffordPolynomialRealize m P (((2 * (1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2)) • Pi.single ⟨0, by omega⟩ 1) ≠ 0 := by
    rw [rpow_two_mul_half, one_smul]
    exact smul_ne_zero (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne' hne
  have hc := smul_left_injective ℝ hu h3
  norm_num at hc
  linarith

/-- The witness for the printed forms in `ψ_{n,k}(x/√(2t))`: `ψ_{0,1}(e₁) ≠ 0` at `t = 1/2`. -/
theorem genCliffordHermiteWavelet_half_ne_zero {i : Fin m} (hne : cliffordPolynomialRealize m P (Pi.single i 1) ≠ 0) :
    genCliffordHermiteWavelet P k 0 (((2 * (1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2)) • Pi.single i 1) ≠ 0 := by
  rw [rpow_two_mul_half, one_smul]
  exact genCliffordHermiteWavelet_zero_ne_zero hne k

/-- **The printed exponent `−(m + n − k)/2` is wrong**, `m ≥ 2`: `t^{−(m+n−k)/2} ψ_{n,k}(x/√(2t))` does not
solve the heat equation for `n = 0`, `k = 1`; the exponent is `−(m + n + k)/2`. -/
theorem not_forall_hasDerivAt_rpow_smul_genCliffordHermiteWavelet_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + n - k) / 2)) •
          genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + n - k) / 2)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  refine genCliffordHermiteWavelet_half_ne_zero hne (eq_zero_of_hasDerivAt_rpow_smul_genCliffordHermiteWavelet hP hPm 0
    _ 0 ht _ ?_ (by rw [zero_smul, add_zero]; exact h 1 P hP hPm 0 (1 / 2) ht _))
  intro hc
  norm_num at hc
  linarith

/-- **The printed exponent `−(m + 2(n − k))/4 − m/4` is wrong**, `m ≥ 2`: for `n = 0`, `k = 1`. -/
theorem not_forall_hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + 2 * ((n : ℝ) - k)) / 4) * r ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + 2 * ((n : ℝ) - k)) / 4) * t ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 := smul_eq_of_hasDerivAt_add (a := 0) (by rw [zero_smul, add_zero]; exact h 1 P hP hPm 0 (1 / 2) ht _)
    (hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet hP hPm 0 _ _ ht (Pi.single ⟨0, by omega⟩ 1))
  have hu := smul_ne_zero (mul_pos (Real.rpow_pos_of_pos ht (-((m : ℝ) + 2 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) / 4))
    (Real.rpow_pos_of_pos ht (-(m : ℝ) / 4))).ne' (genCliffordHermiteWavelet_half_ne_zero (k := 1) hne)
  have hc := smul_left_injective ℝ hu h3
  norm_num at hc
  linarith

/-- **The printed coefficient `(m + 2(n − k))/(4t)` of `t^{−m/4} ψ_{n,k}(x/√(2t))` is wrong**, `m ≥ 2`. -/
theorem not_forall_hasDerivAt_rpow_quarter_smul_genCliffordHermiteWavelet_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-(m : ℝ) / 4)) •
            genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) •
            ((t ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  refine genCliffordHermiteWavelet_half_ne_zero hne (eq_zero_of_hasDerivAt_rpow_smul_genCliffordHermiteWavelet hP hPm 0
    _ _ ht _ ?_ (h 1 P hP hPm 0 (1 / 2) ht _))
  intro hc
  norm_num at hc
  linarith

/-- **The printed modified heat equation is wrong**, `m ≥ 2`:
`(∂_t − Δ_b − (m + 2(n − k))/(4t)) ψ^{√(2t),b,s}_{n,k} = 0` fails for `n = 0`, `k = 1`, `s = 1`. -/
theorem not_forall_hasDerivAt_genCliffordHermiteSpinFamily_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  refine genCliffordHermiteSpinFamily_ne_zero hne 1 (eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily hP hPm 0 1 ht
    0 _ ?_ (h 1 P hP hPm 0 1 (1 / 2) ht 0 _))
  intro hc
  norm_num at hc

/-- **The printed second equation of the system is wrong**, `m ≥ 2`:
`√(2t) (∂_t − (m + 2(n − k))/(4t)) ψ^{√(2t),b,s}_{n,k} − (ψ^{√(2t),b,s}_{n+1,k}) ∂_b = 0` fails. -/
theorem not_forall_hasDerivAt_genCliffordHermiteSpinFamily_system_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
        (𝔈 ((√(2 * t))⁻¹ • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k (n + 1) √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 := smul_eq_of_hasDerivAt_add (h 1 P hP hPm 0 1 (1 / 2) ht 0 _)
    (hasDerivAt_genCliffordHermiteSpinFamily_system hP hPm 0 1 ht 0 ((spinPointRotation 1).symm (Pi.single ⟨0, by omega⟩ 1)))
  have hc := smul_left_injective ℝ (genCliffordHermiteSpinFamily_ne_zero hne 1) h3
  norm_num at hc

/-- **The printed first display of [BS01b, §3.2] is wrong**, `m ≥ 2`: with `λ = 2(n − k) + m`,
`(∂_t − Δ_b) Ψ = (λ/(4t)) Ψ` fails for `n = 0`, `k = 1`, `s = 1`. -/
theorem not_forall_hasDerivAt_genCliffordHermiteUmbrella_t_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (x₀ : ℝ) (b x : EuclideanPoint m),
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b' s x) b +
          ((2 * ((n : ℝ) - k) + m) / (4 * t)) • genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b s x)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 := smul_eq_of_hasDerivAt_add (h 1 P hP hPm 0 1 (1 / 2) ht 0 0 _)
    (hasDerivAt_genCliffordHermiteUmbrella_t hP hPm 0 1 _ ht 0 0 ((spinPointRotation 1).symm (Pi.single ⟨0, by omega⟩ 1)))
  have hu : genCliffordHermiteUmbrella P 1 0 (2 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) + m) (1 / 2) 0 0 1
      ((spinPointRotation 1).symm (Pi.single ⟨0, by omega⟩ 1)) ≠ 0 := by
    rw [genCliffordHermiteUmbrella]
    refine smul_ne_zero (Real.exp_pos _).ne' fun h0 => genCliffordHermiteSpinFamily_ne_zero hne 1 ?_
    simpa using congrArg cliffordConj h0
  have hc := smul_left_injective ℝ hu h3
  norm_num at hc
  linarith

/-- **The printed umbrella wavelets do not solve the wavelet differential equation**, `m ≥ 2`: with
`Ψ = e^{(2(n−k)+m) x₀} ψ̄^{√(2t),b,s}_{n,k}`, `∂_t Ψ = Δ_b Ψ + (1/(4t)) ∂_{x₀} Ψ` fails. -/
theorem not_forall_hasDerivAt_genCliffordHermiteUmbrella_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (x₀ : ℝ) (b x : EuclideanPoint m) (D : Cl),
      HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t y₀ b s x)) (𝔈 D) x₀ →
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b' s x) b +
          (1 / (4 * t)) • D)) t := by
  intro h
  refine not_forall_hasDerivAt_genCliffordHermiteUmbrella_t_printed hm fun k P hP hPm n s t ht x₀ b x => ?_
  refine (h k P hP hPm n s t ht x₀ b x _ (hasDerivAt_genCliffordHermiteUmbrella_x₀ P k n _ t x₀ b s x)).congr_deriv ?_
  rw [smul_smul, one_div, ← div_eq_inv_mul]

end Errata

end CliffordAnalysis
