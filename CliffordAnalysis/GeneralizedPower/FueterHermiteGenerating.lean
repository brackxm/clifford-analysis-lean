/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterPowerRestriction
public import ClassicalAnalysis.Calculus.InverseCoordinateGaussianSquare

/-!
# The generating function of the Clifford–Hermite polynomials in closed form

[DBPS14, §3, pp. 7–9]. For odd `m`, `K = k + (m − 1)/2` and `Pₖ` homogeneous monogenic of degree `k`:

* `fueterTransform_exp_sq` — `Ft[exp(z²), Pₖ] = (2k + m − 1)!! exp(x₀² − r²)
  (∑_j C(K, j)(−2)^{K−j} D_r(j)[cos(2x₀r)] + ω ∑_j C(K, j)(−2)^{K−j} D^r(j)[sin(2x₀r)]) Pₖ` (p. 8);
* `fueterTransform_exp_sq_zero_fst` — `Ft[exp(z²), Pₖ](0, x) = (−2)^K (2k + m − 1)!! exp(−|x|²) Pₖ(x)`;
* `ckGaussianSquareExtension_eq_fueterTransform`, `ckGaussianSquareExtension_eq` —
  **[DBPS14, Theorem 1]**: `CK[exp(−|x|²) Pₖ] = Ft[exp(z²), Pₖ]/((−2)^K (2k + m − 1)!!)`
  `= exp(x₀² − r²)(∑_j C(K, j)(−2)^{−j} D_r(j)[cos(2x₀r)] + ω ∑_j C(K, j)(−2)^{−j}
  D^r(j)[sin(2x₀r)]) Pₖ`, off the axis;
* `ckGaussianSquareExtension_three` — the case `m = 3`, `Pₖ = 1` (p. 8);
* `hasSum_laguerre_cos`, `hasSum_laguerre_sin` — **[DBPS14, Corollary 1]**, for every `x₀` and
  `r > 0`.

## The argument

Theorem 1: `Ft[exp(z²), Pₖ]/((−2)^K (2k + m − 1)!!)` is monogenic on `x ≠ 0` (Fueter's theorem)
and restricts to `exp(−|x|²) Pₖ` on `x₀ = 0` (`fueterTransform_zero_fst`), so it is the CK
extension there (`IsNormalCKExtension.eqOn`). Corollary 1 is read off the scalar and the
`e₁`-coordinate of Theorem 1 for `m + 2k` and `P = 1` (the two sides depend on `k` and `m` only
through `K` and `k + m/2`), against the Laguerre form of the generating function
(`hasSum_hermiteGenerating_laguerre` at `√2 (x₀, x)`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## `Ft[exp(z²), Pₖ]` -/

private theorem holPlaneRe_exp_sq' :
    holPlaneRe (fun z => Complex.exp (z ^ 2)) =
      fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.cos (2 * s 0 * s 1) := by
  funext s
  have h1 : ((planeToC s) ^ 2).re = s 0 ^ 2 - s 1 ^ 2 := by simp [planeToC, sq]
  have h2 : ((planeToC s) ^ 2).im = 2 * s 0 * s 1 := by simp [planeToC, sq]; ring
  simp only [holPlaneRe, Complex.exp_re, h1, h2]

private theorem holPlaneIm_exp_sq' :
    holPlaneIm (fun z => Complex.exp (z ^ 2)) =
      fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.sin (2 * s 0 * s 1) := by
  funext s
  have h1 : ((planeToC s) ^ 2).re = s 0 ^ 2 - s 1 ^ 2 := by simp [planeToC, sq]
  have h2 : ((planeToC s) ^ 2).im = 2 * s 0 * s 1 := by simp [planeToC, sq]; ring
  simp only [holPlaneIm, Complex.exp_im, h1, h2]

/-- **[DBPS14, p. 8]**: for odd `m`, `K = k + (m − 1)/2` and `x ≠ 0`,
`Ft[exp(z²), Pₖ](x) = (2k + m − 1)!! exp(x₀² − r²) (∑_j C(K, j)(−2)^{K−j} D_r(j)[cos(2x₀r)]
+ ω ∑_j C(K, j)(−2)^{K−j} D^r(j)[sin(2x₀r)]) Pₖ(x)`. -/
theorem fueterTransform_exp_sq (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2)) P p =
      (((2 * k + m - 1)‼ : ℝ) * Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2)) •
        ((∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            (-2) ^ (k + (m - 1) / 2 - j) * (invCoordDeriv 1)^[j]
              (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            (-2) ^ (k + (m - 1) / 2 - j) * (derivInvCoord 1)^[j]
              (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) * cliffordPolynomialRealize m P p.2 := by
  have hp' := (mem_radialAxialDomain_upper (m := m)).2 hp
  rw [fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz)
    (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (z ^ 2)).differentiableOn hP hp']
  have ht1 : (![p.1, √(euclideanNormSq p.2)] : Fin 2 → ℝ) 1 ≠ 0 := by
    simpa using (sqrt_euclideanNormSq_pos hp).ne'
  simp only [radialAxialMul, holPlaneRe_exp_sq', holPlaneIm_exp_sq']
  rw [invCoordDeriv_iterate_gaussianSq_mul_cos _ ht1, derivInvCoord_iterate_gaussianSq_mul_sin _ ht1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  module

/-- **[DBPS14, p. 8]**: `Ft[exp(z²), Pₖ](0, x) = (−2)^{k+(m−1)/2} (2k + m − 1)!! exp(−|x|²) Pₖ(x)`,
`x ≠ 0`. -/
theorem fueterTransform_exp_sq_zero_fst (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2)) P (0, x) =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * Real.exp (-euclideanNormSq x)) •
        cliffordPolynomialRealize m P x := by
  have hr := sqrt_euclideanNormSq_pos hx
  rw [fueterTransform_zero_fst hm isOpen_upperHalfPlaneSet (fun z hz => hz)
    (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (z ^ 2)).differentiableOn hP
    ((mem_radialAxialDomain_upper (m := m)).2 hx)]
  have hre : (fun σ : ℝ => (Complex.exp ((σ * I) ^ 2)).re) = fun σ => Real.exp (-σ ^ 2) := by
    funext σ
    rw [mul_pow, I_sq, mul_neg_one, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, ofReal_re]
  have him : (fun σ : ℝ => (Complex.exp ((σ * I) ^ 2)).im) = fun _ => 0 := by
    funext σ
    rw [mul_pow, I_sq, mul_neg_one, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, ofReal_im]
  rw [hre, him, derivInv_iterate_zero, invDeriv_iterate_exp_neg_sq _ hr.ne', mul_zero, zero_smul,
    add_zero, smul_mul_assoc, one_mul, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  congr 1
  ring

/-! ## Theorem 1 -/

/-- **[DBPS14, Theorem 1]**: for odd `m` and `x ≠ 0`,
`CK[exp(−|x|²) Pₖ](x) = Ft[exp(z²), Pₖ](x)/((−2)^{k+(m−1)/2} (2k + m − 1)!!)`. -/
theorem ckGaussianSquareExtension_eq_fueterTransform (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension m k P p =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ))⁻¹ •
        fueterTransform m k (fun z => Complex.exp (z ^ 2)) P p := by
  have hm1 : 1 ≤ m := by obtain ⟨M, rfl⟩ := hm; omega
  set c : ℝ := (-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hU := isX0NormalNhd_univ_prod (m := m) (Ω := {x | x ≠ 0}) isOpen_ne
  have h₁ : IsNormalCKExtension (ckGaussianSquareExtension m k P)
      (fun x => Real.exp (-euclideanNormSq x) • cliffordPolynomialRealize m P x) {x | x ≠ 0}
      (univ ×ˢ {x | x ≠ 0}) :=
    ⟨hU, (smoothCKMonogenicOnNhd_ckGaussianSquareExtension hm1 hP).mono (subset_univ _),
      fun x _ => ckGaussianSquareExtension_zero_fst hm1 hP x⟩
  have h₂ : IsNormalCKExtension
      (fun q => c⁻¹ • fueterTransform m k (fun z => Complex.exp (z ^ 2)) P q)
      (fun x => Real.exp (-euclideanNormSq x) • cliffordPolynomialRealize m P x) {x | x ≠ 0}
      (univ ×ˢ {x | x ≠ 0}) := by
    refine ⟨hU, ((smoothCKMonogenicOnNhd_fueterTransform hm isOpen_upperHalfPlaneSet
      (fun z hz => hz) (by fun_prop : Differentiable ℂ fun z : ℂ =>
        Complex.exp (z ^ 2)).differentiableOn hP).mono fun q (hq : q ∈ univ ×ˢ {x | x ≠ 0}) =>
        (mem_radialAxialDomain_upper (m := m)).2 (show q.2 ≠ 0 from hq.2)).const_smul hU.1 c⁻¹,
      fun x hx => ?_⟩
    dsimp only
    rw [fueterTransform_exp_sq_zero_fst hm hP hx, smul_smul, ← mul_assoc, ← hc,
      inv_mul_cancel₀ hc0, one_mul]
  exact h₁.eqOn (by omega) h₂ ⟨⟨trivial, hp⟩, ⟨trivial, hp⟩⟩

/-- **[DBPS14, Theorem 1], the closed formula**: for odd `m` and `x ≠ 0`,
`CK[exp(−|x|²) Pₖ](x) = exp(x₀² − r²) (∑_j C(K, j)(−2)^{−j} D_r(j)[cos(2x₀r)]
+ ω ∑_j C(K, j)(−2)^{−j} D^r(j)[sin(2x₀r)]) Pₖ(x)`, `K = k + (m − 1)/2`. -/
theorem ckGaussianSquareExtension_eq (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension m k P p =
      Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) •
        ((∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            ((-2) ^ j)⁻¹ * (invCoordDeriv 1)^[j]
              (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            ((-2) ^ j)⁻¹ * (derivInvCoord 1)^[j]
              (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) * cliffordPolynomialRealize m P p.2 := by
  set K := k + (m - 1) / 2
  have hdf : ((2 * k + m - 1)‼ : ℝ) ≠ 0 := by positivity
  have hpow : ∀ j ∈ range (K + 1), ((-2 : ℝ) ^ K)⁻¹ * (-2) ^ (K - j) = ((-2) ^ j)⁻¹ := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← pow_sub_mul_pow (-2 : ℝ) hjK]
    field_simp
  rw [ckGaussianSquareExtension_eq_fueterTransform hm hP hp, fueterTransform_exp_sq hm hP hp]
  have h1 : ∀ g : ℕ → ℝ, ∑ j ∈ range (K + 1), (K.choose j : ℝ) * (-2) ^ (K - j) * g j =
      (-2) ^ K * ∑ j ∈ range (K + 1), (K.choose j : ℝ) * ((-2) ^ j)⁻¹ * g j := fun g => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hpow j hj]
    field_simp
  rw [h1, h1]
  simp only [add_mul, smul_mul_assoc, smul_add, smul_smul]
  congr 2 <;> field_simp <;> rfl

/-- **[DBPS14, p. 8]**, `m = 3`, `Pₖ = 1`, `x ≠ 0`: `CK[exp(−|x|²)](x) = exp(x₀² − r²)
(cos(2x₀r) + (x₀/r) sin(2x₀r) + ω (sin(2x₀r) + sin(2x₀r)/(2r²) − (x₀/r) cos(2x₀r)))`. -/
theorem ckGaussianSquareExtension_three {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension 3 0 1 p =
      Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) •
        ((Real.cos (2 * p.1 * √(euclideanNormSq p.2)) +
            p.1 / √(euclideanNormSq p.2) * Real.sin (2 * p.1 * √(euclideanNormSq p.2))) •
            (1 : EuclideanCliffordAlgebra 3) +
          (Real.sin (2 * p.1 * √(euclideanNormSq p.2)) +
              Real.sin (2 * p.1 * √(euclideanNormSq p.2)) / (2 * √(euclideanNormSq p.2) ^ 2) -
            p.1 / √(euclideanNormSq p.2) * Real.cos (2 * p.1 * √(euclideanNormSq p.2))) •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2)) := by
  have hr := (sqrt_euclideanNormSq_pos hp).ne'
  have ht1 : (![p.1, √(euclideanNormSq p.2)] : Fin 2 → ℝ) 1 ≠ 0 := by simpa using hr
  rw [ckGaussianSquareExtension_eq (m := 3) (by decide) one_mem_homogeneousMonogenicSubmodule hp,
    show (1 : CliffordPolynomial 3) = CliffordPolynomial.ofClifford 1 from rfl,
    cliffordPolynomialRealize_ofClifford_one, mul_one]
  have h8 := invCoordDeriv_iterate_cos_two_mul (n := 1) le_rfl ht1
  have h10 := derivInvCoord_iterate_sin_two_mul 1 ht1
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, Function.iterate_one] at h8 h10
  simp only [show (0 + (3 - 1) / 2 : ℕ) = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    Function.iterate_zero, id, Function.iterate_one, h8, h10, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Nat.cast_one, one_mul,
    Nat.cast_zero, zero_mul]
  norm_num
  congr 1
  · congr 2
    field_simp
  · congr 2
    field_simp
    ring

/-! ## Corollary 1 -/

private theorem odd_add_two_mul (hm : Odd m) : Odd (m + 2 * k) := hm.add_even (even_two_mul k)

/-- The scalar and `e₁`-coordinates of `a + b ω`, `ω = e₁`, at `x = r e₁`, `r > 0`. -/
theorem coord_smul_one_add (n : ℕ) (hn : 0 < n) (a b r : ℝ) (hr : 0 < r) :
    euclideanCliffordCoordinateEquiv n (a • (1 : EuclideanCliffordAlgebra n) +
        b • (r⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) (r • standardBasisVector ⟨0, hn⟩)))
        ∅ = a ∧
      euclideanCliffordCoordinateEquiv n (a • (1 : EuclideanCliffordAlgebra n) +
        b • (r⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) (r • standardBasisVector ⟨0, hn⟩)))
          {⟨0, hn⟩} = b := by
  rw [map_smul, smul_smul r⁻¹ r, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [map_add, map_smul, euclideanCliffordCoordinateEquiv_one,
    euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · simp
  · simp [Finset.singleton_ne_empty]

/-- The scalar and `e₁`-coordinates of `t e₁`. -/
theorem coord_ι_smul (n : ℕ) (hn : 0 < n) (t : ℝ) :
    euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (t • standardBasisVector ⟨0, hn⟩)) ∅ = 0 ∧
      euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (t • standardBasisVector ⟨0, hn⟩))
          {⟨0, hn⟩} = t := by
  rw [map_smul, map_smul, euclideanCliffordCoordinateEquiv_ι_standardBasisVector]
  constructor
  · simp
  · simp

/-- **[DBPS14, Corollary 1 (i)] and (ii)**, as the two coordinates of Theorem 1 for `m + 2k` and
`P = 1` against the Laguerre series. -/
private theorem hasSum_laguerre_aux (hm : Odd m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n) * n.factorial * x₀ ^ (2 * n) /
        (2 * n).factorial * (generalizedLaguerre (k + m / 2 - 1) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1))
          ![x₀, r]) ∧
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n + 1) * n.factorial * x₀ ^ (2 * n + 1) /
        (2 * n + 1).factorial * r * (generalizedLaguerre (k + m / 2) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1))
          ![x₀, r]) := by
  set N := m + 2 * k with hN
  have hN1 : 0 < N := by obtain ⟨M, rfl⟩ := hm; omega
  have hNo : Odd N := odd_add_two_mul hm
  have hK : 0 + (N - 1) / 2 = k + (m - 1) / 2 := by obtain ⟨M, rfl⟩ := hm; omega
  set e : EuclideanPoint N := standardBasisVector ⟨0, hN1⟩ with he
  have hnx : euclideanNormSq (r • e) = r ^ 2 := by
    rw [euclideanNormSq_smul, show euclideanNormSq e = 1 by
      simp [e, euclideanNormSq, standardBasisVector, Pi.single_apply], mul_one]
  have hsx : √(euclideanNormSq (r • e)) = r := by rw [hnx, Real.sqrt_sq hr.le]
  have hx : r • e ≠ 0 := fun h => by
    have := congrArg euclideanNormSq h
    rw [hnx] at this; simp [euclideanNormSq] at this; nlinarith
  have h1 : cliffordPolynomialRealize N (1 : CliffordPolynomial N) =
      fun _ => (1 : EuclideanCliffordAlgebra N) :=
    funext cliffordPolynomialRealize_ofClifford_one
  -- Theorem 1 at `(x₀, r e₁)`
  have hT := ckGaussianSquareExtension_eq hNo one_mem_homogeneousMonogenicSubmodule
    (p := (x₀, r • e)) hx
  simp only [h1, mul_one, hsx, hK] at hT
  -- the Laguerre series at `√2 (x₀, r e₁)`
  have hL := hasSum_hermiteGenerating_laguerre (by omega : 1 ≤ N)
    (one_mem_homogeneousMonogenicSubmodule (n := N)) ((√2 : ℝ) • ((x₀, r • e) : ℝ × EuclideanPoint N))
  have hG : hermiteGeneratingSeries N 0 0 1 ((√2 : ℝ) • ((x₀, r • e) : ℝ × EuclideanPoint N)) =
      ckGaussianSquareExtension N 0 1 (x₀, r • e) := by
    simp [ckGaussianSquareExtension]
  rw [hG, hT, map_smul] at hL
  have hs2 : (√2 : ℝ) • (r • e) = (√2 * r) • e := smul_smul _ _ _
  have hn2 : euclideanNormSq ((√2 * r) • e) = 2 * r ^ 2 := by
    rw [← hs2, euclideanNormSq_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnx]
  have hc := coord_smul_one_add N hN1
  have hι := coord_ι_smul N hN1 1
  simp only [one_smul] at hι
  have hpar0 : ((0 : ℕ) : ℝ) + (N : ℝ) / 2 - 1 = k + m / 2 - 1 := by rw [hN]; push_cast; ring
  have hpar1 : ((0 : ℕ) : ℝ) + (N : ℝ) / 2 = k + m / 2 := by rw [hN]; push_cast; ring
  have h4n : ∀ n : ℕ, (2 * (√2 * x₀) ^ 2) ^ n = 2 ^ (2 * n) * x₀ ^ (2 * n) := fun n => by
    have : 2 * (√2 * x₀) ^ 2 = 2 ^ 2 * x₀ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [this, mul_pow, ← pow_mul, ← pow_mul]
  have h0 := Pi.hasSum.1 hL ∅
  have h1' := Pi.hasSum.1 hL {⟨0, hN1⟩}
  rw [Pi.smul_apply, (hc _ _ r hr).1, smul_eq_mul] at h0
  rw [Pi.smul_apply, (hc _ _ r hr).2, smul_eq_mul] at h1'
  have hE : Real.exp (x₀ ^ 2 - r ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hexp : (Real.exp (x₀ ^ 2 - r ^ 2))⁻¹ * Real.exp (-(2 * r ^ 2) / 2) = Real.exp (-x₀ ^ 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  constructor
  · have := h0.mul_left (Real.exp (x₀ ^ 2 - r ^ 2))⁻¹
    rw [inv_mul_cancel_left₀ hE] at this
    refine this.congr_fun fun n => ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_one, hs2, map_smul, map_add,
      Pi.smul_apply, Pi.add_apply, euclideanCliffordCoordinateEquiv_one, gaussian, hn2,
      Pi.single_eq_same]
    rw [show (2 * r ^ 2 / 2 : ℝ) = r ^ 2 by ring, hpar0, hpar1, hι.1, mul_zero, mul_zero, add_zero,
      ← mul_assoc (Real.exp (x₀ ^ 2 - r ^ 2))⁻¹, hexp, h4n]
    ring
  · have := h1'.mul_left (Real.exp (x₀ ^ 2 - r ^ 2))⁻¹
    rw [inv_mul_cancel_left₀ hE] at this
    refine this.congr_fun fun n => ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_one, hs2, map_smul, map_add,
      Pi.smul_apply, Pi.add_apply, euclideanCliffordCoordinateEquiv_one, gaussian, hn2]
    rw [show (2 * r ^ 2 / 2 : ℝ) = r ^ 2 by ring, hpar0, hpar1, hι.2,
      Pi.single_eq_of_ne (by simp), mul_zero, zero_add, ← mul_assoc (Real.exp (x₀ ^ 2 - r ^ 2))⁻¹,
      hexp, h4n,
      Nat.factorial_succ, mul_one, show ∀ a b c d : ℝ, √2 * a / b * c * (√2 * d) = 2 * a / b * c * d from
        fun a b c d => by linear_combination (a / b * c * d) * hsq]
    push_cast
    field_simp
    ring

/-- **[DBPS14, Corollary 1 (i)]**: for odd `m`, every `x₀` and `r > 0`,
`∑_{n=0}^K C(K, n)(−2)^{−n} D_r(n)[cos(2x₀r)] = exp(−x₀²) ∑ₙ 2^{2n} n! x₀^{2n}/(2n)! L_n^{(k+m/2−1)}(r²)`,
`K = k + (m − 1)/2`. -/
theorem hasSum_laguerre_cos (hm : Odd m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n) * n.factorial * x₀ ^ (2 * n) /
        (2 * n).factorial * (generalizedLaguerre (k + m / 2 - 1) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1))
          ![x₀, r]) :=
  (hasSum_laguerre_aux hm k x₀ hr).1

/-- **[DBPS14, Corollary 1 (ii)]**: for odd `m`, every `x₀` and `r > 0`,
`∑_{n=0}^K C(K, n)(−2)^{−n} D^r(n)[sin(2x₀r)]
= exp(−x₀²) ∑ₙ 2^{2n+1} n! x₀^{2n+1}/(2n + 1)! r L_n^{(k+m/2)}(r²)`. -/
theorem hasSum_laguerre_sin (hm : Odd m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n + 1) * n.factorial * x₀ ^ (2 * n + 1) /
        (2 * n + 1).factorial * r * (generalizedLaguerre (k + m / 2) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1))
          ![x₀, r]) :=
  (hasSum_laguerre_aux hm k x₀ hr).2

end CliffordAnalysis
