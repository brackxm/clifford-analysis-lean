/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterTransformExamples
public import ClassicalAnalysis.SpecialFunctions.OddDoubleFactorialSeries

/-!
# The monogenic Gaussian distribution in closed form

[PS09, §4, pp. 9–11]. The CK extension of the Gaussian `exp(−|x|²/2)` on `ℝᵐ` is
`exp(−|x|²/2) ∑ₙ x₀ⁿ/n! Hₙ(x)`, `H_{n+1} = x Hₙ − ∂ₓHₙ` ([DSS92], `hasSum_hermiteGenerating`), the
Clifford–Hermite polynomials `Hₙ = cliffordHermite n 1`. Here:

* `cliffordHermite_two_mul_one`, `cliffordHermite_two_mul_add_one_one` — [PS09, p. 9]:
  `H_{2n} = ∑_ν C(n, ν) cₙ(ν) x^{2(n−ν)}`, `H_{2n+1} = ∑_ν C(n, ν) c_{n+1}(ν) x^{2(n−ν)+1}`,
  `cₙ(ν) = ∏_{l=1}^ν (m + 2(n − l))`;
* `hasSum_ckGaussian_axis`, `ckGaussian_axis` — on the axis `x = 0`, the series
  `∑ₙ x₀^{2n}/(2n)! cₙ(n)`, and for odd `m` its sum `exp(x₀²/2)(1 + ∑_{n=1}^{(m−1)/2} ∏_{ν=1}^n
  (m − (2ν − 1)) x₀^{2n}/(2n)!)`;
* `fueterTransform_gaussian` — [PS09, p. 11]: `Ft[exp(z²/2), Pₖ] = (2k + m − 1)!! exp((x₀² − r²)/2)
  (∑_ν C(K, ν)(−1)^{K−ν} D_r(ν){cos(x₀r)} + ω ∑_ν C(K, ν)(−1)^{K−ν} D^r(ν){sin(x₀r)}) Pₖ`;
* `fueterTransform_gaussian_zero_fst` — for `k = 0` its restriction to `x₀ = 0` is
  `(−1)^{(m−1)/2} (m − 1)!! exp(−|x|²/2)`;
* `ckGaussian_eq_fueterTransform` — **[PS09, Proposition 2]**: for odd `m` and `x ≠ 0`,
  `CK[exp(−|x|²/2)](x) = (−1)^{(m−1)/2} Ft[exp(z²/2), 1](x)/(m − 1)!!`;
* `ckGaussian_three`, `ckGaussian_three_axis` — the case `m = 3`.

## The argument

Off the axis both sides of Proposition 2 are monogenic on `ℝ × B(x, |x|)`, a convex set inside
`x ≠ 0`, and they agree on `x₀ = 0`; the identity theorem for monogenic functions concludes. The
axis formula is `ClassicalAnalysis/SpecialFunctions/OddDoubleFactorialSeries.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- **The CK extension of the Gaussian** `exp(−|x|²/2)` on `ℝᵐ` ([DSS92, III.2.5]). -/
def ckGaussianExtension (m : ℕ) : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  hermiteGeneratingSeries m 0 0 1

/-- **[PS09, p. 9]** ([DSS92]): `CK[exp(−|x|²/2)](x) = exp(−|x|²/2) ∑ₙ x₀ⁿ/n! Hₙ(x)`, `m ≥ 1`. -/
theorem hasSum_ckGaussianExtension (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    HasSum (fun s => (p.1 ^ s / s.factorial) • 𝔈
        (gaussian p.2 • cliffordPolynomialRealize m (cliffordHermite s 1) p.2))
      (𝔈 (ckGaussianExtension m p)) :=
  hasSum_hermiteGenerating hm one_mem_homogeneousMonogenicSubmodule p

/-- The CK extension of the Gaussian is monogenic on `ℝ^{m+1}` and restricts to the Gaussian. -/
theorem smoothCKMonogenicOnNhd_ckGaussianExtension (hm : 1 ≤ m) :
    SmoothCKMonogenicOnNhd (ckGaussianExtension m) univ :=
  smoothCKMonogenicOnNhd_hermiteGeneratingSeries hm one_mem_homogeneousMonogenicSubmodule 0

private theorem ckGaussianExtension_zero_fst (hm : 1 ≤ m) (x : EuclideanPoint m) :
    ckGaussianExtension m (0, x) = gaussian x • (1 : EuclideanCliffordAlgebra m) := by
  rw [ckGaussianExtension, hermiteGeneratingSeries_zero_zero_fst hm
    one_mem_homogeneousMonogenicSubmodule, show (1 : CliffordPolynomial m) =
      CliffordPolynomial.ofClifford 1 from rfl, cliffordPolynomialRealize_ofClifford_one]

/-! ## The polynomials `Hₙ` -/

/-- [PS09]'s `cₙ(ν) = ∏_{l=1}^ν (m + 2(n − l))`. -/
def hermiteAxisCoeff (m n ν : ℕ) : ℝ := ∏ l ∈ Icc 1 ν, ((m : ℝ) + 2 * ((n - l : ℕ) : ℝ))

private theorem prod_Icc_one' (F : ℕ → ℝ) (n : ℕ) :
    ∏ l ∈ Icc 1 n, F l = ∏ j ∈ range n, F (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' F 0 n 1]
  rfl

private theorem hermiteCoeff_eq (m n ν : ℕ) (hν : ν ≤ n) (K : ℕ) :
    hermiteCoeff m K n (n - ν) = (n.choose ν : ℝ) * hermiteAxisCoeff m (n + K) ν := by
  rw [hermiteCoeff, Nat.choose_symm hν, hermiteAxisCoeff, prod_Icc_one',
    Finset.prod_Ico_eq_prod_range, show n - (n - ν) = ν by omega, ← Finset.prod_range_reflect]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  simp only [hermiteFactor]
  norm_cast
  omega

/-- **[PS09, p. 9]**: `H_{2n}(x) = ∑_ν C(n, ν) cₙ(ν) x^{2(n−ν)}`. -/
theorem cliffordHermite_two_mul_one (n : ℕ) :
    cliffordHermite (2 * n) (1 : CliffordPolynomial m) =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * hermiteAxisCoeff m n ν) •
        polynomialPositionPower (2 * (n - ν)) (1 : CliffordPolynomial m) := by
  obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1
    (one_mem_homogeneousMonogenicSubmodule (n := m))
  rw [(cliffordHermite_eq_hermiteSum h1 h2 n).1, hermiteEvenSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ≤ n := by have := Finset.mem_range.1 hν; omega
  rw [show n + 1 - 1 - ν = n - ν by omega, hermiteCoeff_eq m n ν hν' 0, add_zero]

/-- **[PS09, p. 9]**: `H_{2n+1}(x) = ∑_ν C(n, ν) c_{n+1}(ν) x^{2(n−ν)+1}`. -/
theorem cliffordHermite_two_mul_add_one_one (n : ℕ) :
    cliffordHermite (2 * n + 1) (1 : CliffordPolynomial m) =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * hermiteAxisCoeff m (n + 1) ν) •
        polynomialPositionPower (2 * (n - ν) + 1) (1 : CliffordPolynomial m) := by
  obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1
    (one_mem_homogeneousMonogenicSubmodule (n := m))
  rw [(cliffordHermite_eq_hermiteSum h1 h2 n).2, hermiteOddSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ≤ n := by have := Finset.mem_range.1 hν; omega
  rw [show n + 1 - 1 - ν = n - ν by omega, hermiteCoeff_eq m n ν hν' (0 + 1), zero_add]

/-! ## The axis -/

private theorem realize_polynomialPositionPower_one_zero (j : ℕ) :
    cliffordPolynomialRealize m (polynomialPositionPower j (1 : CliffordPolynomial m)) 0 =
      if j = 0 then 1 else 0 := by
  rw [cliffordPolynomialRealize_polynomialPositionPower, map_zero,
    show (1 : CliffordPolynomial m) = CliffordPolynomial.ofClifford 1 from rfl,
    cliffordPolynomialRealize_ofClifford_one, mul_one]
  split_ifs with h
  · rw [h, pow_zero]
  · rw [zero_pow h]

private theorem cliffordHermite_two_mul_one_zero (n : ℕ) :
    cliffordPolynomialRealize m (cliffordHermite (2 * n) 1) 0 =
      hermiteAxisCoeff m n n • (1 : EuclideanCliffordAlgebra m) := by
  rw [cliffordHermite_two_mul_one, map_sum, Finset.sum_apply, Finset.sum_eq_single n]
  · rw [map_smul, Pi.smul_apply, Nat.sub_self, mul_zero, realize_polynomialPositionPower_one_zero,
      ite_eq_left rfl, Nat.choose_self, Nat.cast_one, one_mul]
  · intro ν hν hne
    have : ν < n := by have := Finset.mem_range.1 hν; omega
    rw [map_smul, Pi.smul_apply, realize_polynomialPositionPower_one_zero, ite_eq_right (by omega),
      smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

private theorem cliffordHermite_two_mul_add_one_one_zero (n : ℕ) :
    cliffordPolynomialRealize m (cliffordHermite (2 * n + 1) 1) 0 = 0 := by
  rw [cliffordHermite_two_mul_add_one_one, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [map_smul, Pi.smul_apply, realize_polynomialPositionPower_one_zero, ite_eq_right (by omega),
    smul_zero]

/-- **[PS09, p. 9]**: `CK[exp(−|x|²/2)](x₀, 0) = ∑ₙ x₀^{2n}/(2n)! cₙ(n)`, `m ≥ 1`. -/
theorem hasSum_ckGaussian_axis (hm : 1 ≤ m) (x₀ : ℝ) :
    HasSum (fun n => (x₀ ^ (2 * n) / (2 * n).factorial * hermiteAxisCoeff m n n) •
        𝔈 (1 : EuclideanCliffordAlgebra m)) (𝔈 (ckGaussianExtension m (x₀, 0))) := by
  have h := hasSum_ckGaussianExtension hm (x₀, 0)
  have hg : gaussian (0 : EuclideanPoint m) = 1 := by simp [gaussian, euclideanNormSq]
  simp only [hg, one_smul] at h
  rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0) :
    Function.Injective (2 * ·)).hasSum_iff] at h
  · refine h.congr_fun fun n => ?_
    simp only [Function.comp, cliffordHermite_two_mul_one_zero, map_smul, smul_smul]
  · intro s hs
    have hne : ¬Even s := fun ⟨j, hj⟩ => hs ⟨j, by simp only; omega⟩
    obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hne
    simp [cliffordHermite_two_mul_add_one_one_zero]

private theorem hermiteAxisCoeff_self (m n : ℕ) : hermiteAxisCoeff m n n = oddRisingCoeff m n :=
  prod_Icc_eq_oddRisingCoeff m n

/-- **[PS09, p. 9]**: for odd `m = 2M + 1`, `CK[exp(−|x|²/2)](x₀, 0) =
exp(x₀²/2)(1 + ∑_{n=1}^M ∏_{ν=1}^n (m − (2ν − 1)) x₀^{2n}/(2n)!)`. -/
theorem ckGaussian_axis (M : ℕ) (x₀ : ℝ) :
    ckGaussianExtension (2 * M + 1) (x₀, 0) =
      (Real.exp (x₀ ^ 2 / 2) * (1 + ∑ n ∈ Icc 1 M,
        (∏ ν ∈ Icc 1 n, (((2 * M + 1 : ℕ) : ℝ) - (2 * ν - 1))) * x₀ ^ (2 * n) /
          (2 * n).factorial)) • (1 : EuclideanCliffordAlgebra (2 * M + 1)) := by
  apply (euclideanCliffordCoordinateEquiv (2 * M + 1)).injective
  refine (hasSum_ckGaussian_axis (by omega) x₀).unique ?_
  have h := (hasSum_oddDoubleFactorialSeries M x₀).smul_const
    (euclideanCliffordCoordinateEquiv (2 * M + 1) (1 : EuclideanCliffordAlgebra (2 * M + 1)))
  have e : ∀ n : ℕ, ∏ ν ∈ Icc 1 n, (((2 * M + 1 : ℕ) : ℝ) - (2 * (ν : ℝ) - 1)) =
      oddFallingCoeff (2 * M + 1) n := fun n => by
    rw [prod_Icc_eq_oddFallingCoeff]; push_cast; rfl
  simp only [e, map_smul]
  refine h.congr_fun fun n => ?_
  rw [hermiteAxisCoeff_self]
  push_cast
  rfl

/-! ## The Fueter transform of `exp(z²/2)` -/

private theorem holPlaneRe_exp_sq :
    holPlaneRe (fun z => Complex.exp (z ^ 2 / 2)) =
      fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.cos (s 0 * s 1) := by
  funext s
  have h1 : ((planeToC s) ^ 2 / 2).re = (s 0 ^ 2 - s 1 ^ 2) / 2 := by
    simp [planeToC, sq, Complex.div_ofNat_re]
  have h2 : ((planeToC s) ^ 2 / 2).im = s 0 * s 1 := by
    simp [planeToC, sq, Complex.div_ofNat_im]; ring
  simp only [holPlaneRe, Complex.exp_re, h1, h2]

private theorem holPlaneIm_exp_sq :
    holPlaneIm (fun z => Complex.exp (z ^ 2 / 2)) =
      fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.sin (s 0 * s 1) := by
  funext s
  have h1 : ((planeToC s) ^ 2 / 2).re = (s 0 ^ 2 - s 1 ^ 2) / 2 := by
    simp [planeToC, sq, Complex.div_ofNat_re]
  have h2 : ((planeToC s) ^ 2 / 2).im = s 0 * s 1 := by
    simp [planeToC, sq, Complex.div_ofNat_im]; ring
  simp only [holPlaneIm, Complex.exp_im, h1, h2]

/-- **[PS09, p. 11]**: for odd `m`, `K = k + (m − 1)/2` and `x ≠ 0`,
`Ft[exp(z²/2), Pₖ](x) = (2k + m − 1)!! exp((x₀² − r²)/2) (∑_ν C(K, ν)(−1)^{K−ν} D_r(ν){cos(x₀r)}
+ ω ∑_ν C(K, ν)(−1)^{K−ν} D^r(ν){sin(x₀r)}) Pₖ(x)`. -/
theorem fueterTransform_gaussian (hm : Odd m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2 / 2)) P p =
      (((2 * k + m - 1)‼ : ℝ) * Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2)) •
        ((∑ ν ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose ν : ℝ) *
            (-1) ^ (k + (m - 1) / 2 - ν) * (invCoordDeriv 1)^[ν]
              (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ ν ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose ν : ℝ) *
            (-1) ^ (k + (m - 1) / 2 - ν) * (derivInvCoord 1)^[ν]
              (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) * cliffordPolynomialRealize m P p.2 := by
  have hp' := (mem_radialAxialDomain_upper (m := m)).2 hp
  rw [fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz)
    (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (z ^ 2 / 2)).differentiableOn hP hp']
  have ht1 : (![p.1, √(euclideanNormSq p.2)] : Fin 2 → ℝ) 1 ≠ 0 := by
    simpa using (sqrt_euclideanNormSq_pos hp).ne'
  simp only [radialAxialMul, holPlaneRe_exp_sq, holPlaneIm_exp_sq]
  rw [invCoordDeriv_iterate_gaussian_mul_cos _ ht1, derivInvCoord_iterate_gaussian_mul_sin _ ht1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  module

/-- **[PS09, p. 11]**: for odd `m`, the restriction of `Ft[exp(z²/2), 1]` to `x₀ = 0` is
`(−1)^{(m−1)/2} (m − 1)!! exp(−|x|²/2)`, `x ≠ 0`. -/
theorem fueterTransform_gaussian_zero_fst (hm : Odd m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2)) 1 (0, x) =
      ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) * gaussian x) • (1 : EuclideanCliffordAlgebra m) := by
  have hr := (sqrt_euclideanNormSq_pos hx).ne'
  rw [fueterTransform_gaussian hm one_mem_homogeneousMonogenicSubmodule (p := (0, x)) hx]
  simp only
  rw [Finset.sum_eq_single 0, Finset.sum_eq_zero (fun ν _ => by
      rw [derivInvCoord_iterate_sin_zero ν hr, mul_zero]), zero_smul, add_zero,
    invCoordDeriv_iterate_cos_zero 0 hr, show (1 : CliffordPolynomial m) =
      CliffordPolynomial.ofClifford 1 from rfl, cliffordPolynomialRealize_ofClifford_one, mul_one,
    smul_smul]
  · congr 1
    rw [Real.sq_sqrt (euclideanNormSq_nonneg x), gaussian]
    simp only [zero_add, mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      ite_true, mul_one]
    ring_nf
  · intro ν _ hν
    rw [invCoordDeriv_iterate_cos_zero ν hr, ite_eq_right hν, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-! ## Proposition 2 -/

/-- **[PS09, Proposition 2], p. 11**: for odd `m` and `x ≠ 0`,
`CK[exp(−|x|²/2)](x) = (−1)^{(m−1)/2} Ft[exp(z²/2), 1](x)/(m − 1)!!`. -/
theorem ckGaussian_eq_fueterTransform (hm : Odd m) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianExtension m p =
      ((-1) ^ ((m - 1) / 2) / ((m - 1)‼ : ℝ)) •
        fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2)) 1 p := by
  have hm1 : 1 ≤ m := by obtain ⟨M, rfl⟩ := hm; omega
  set c : ℝ := (-1) ^ ((m - 1) / 2) / ((m - 1)‼ : ℝ) with hc
  have hdf : ((m - 1)‼ : ℝ) ≠ 0 := by positivity
  have hc1 : c * ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ)) = 1 := by
    rw [hc]; field_simp; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hent : Differentiable ℂ fun z : ℂ => Complex.exp (z ^ 2 / 2) := by fun_prop
  set U : Set (ℝ × EuclideanPoint m) := Set.univ ×ˢ Metric.ball p.2 ‖p.2‖ with hU
  have hUsub : U ⊆ radialAxialDomain m (planeToC ⁻¹' {z : ℂ | 0 < z.im}) := by
    rintro q ⟨-, hq⟩
    refine (mem_radialAxialDomain_upper (m := m)).2 fun h0 => ?_
    rw [Metric.mem_ball, h0, dist_zero_left] at hq
    exact lt_irrefl _ hq
  have hUo : IsOpen U := isOpen_univ.prod Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_univ.prod (convex_ball _ _)).isPreconnected
  have hF := (smoothCKMonogenicOnNhd_fueterTransform hm isOpen_upperHalfPlaneSet
    (fun z hz => hz) (hent.const_mul (c : ℂ)).differentiableOn
    one_mem_homogeneousMonogenicSubmodule).mono hUsub
  have hFeq := fueterTransform_const_smul hm isOpen_upperHalfPlaneSet (fun z hz => hz)
    hent.differentiableOn one_mem_homogeneousMonogenicSubmodule c
  have hp0 : (p.1, p.2) ∈ U := ⟨trivial, Metric.mem_ball_self (norm_pos_iff.2 hp)⟩
  have key := eqOn_of_smoothCKMonogenicOnNhd hm1 hUo hUc hF
    ((smoothCKMonogenicOnNhd_ckGaussianExtension hm1).mono (subset_univ _)) hUo subset_rfl
    (p₀ := ((0 : ℝ), p.2)) ⟨trivial, Metric.mem_ball_self (norm_pos_iff.2 hp)⟩ rfl
    (fun q hq hq0 => by
      obtain ⟨q₁, x⟩ := q
      simp only at hq0
      subst hq0
      have hx : x ≠ 0 := (mem_radialAxialDomain_upper (m := m)).1 (hUsub hq)
      rw [hFeq (hUsub hq), Pi.smul_apply, fueterTransform_gaussian_zero_fst hm hx,
        ckGaussianExtension_zero_fst hm1, smul_smul]
      congr 1
      rw [← mul_assoc, hc1, one_mul])
  rw [← key hp0, hFeq (hUsub hp0)]
  rfl

/-! ## `m = 3` -/

/-- **[PS09, p. 11]**: for `m = 3` and `x ≠ 0`, `CK[exp(−|x|²/2)](x) = exp((x₀² − r²)/2)
(cos(x₀r) + (x₀/r) sin(x₀r) + ω (sin(x₀r) + sin(x₀r)/r² − (x₀/r) cos(x₀r)))`. -/
theorem ckGaussian_three {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    ckGaussianExtension 3 p =
      Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) •
        ((Real.cos (p.1 * √(euclideanNormSq p.2)) +
            p.1 / √(euclideanNormSq p.2) * Real.sin (p.1 * √(euclideanNormSq p.2))) •
            (1 : EuclideanCliffordAlgebra 3) +
          (Real.sin (p.1 * √(euclideanNormSq p.2)) +
              Real.sin (p.1 * √(euclideanNormSq p.2)) / √(euclideanNormSq p.2) ^ 2 -
            p.1 / √(euclideanNormSq p.2) * Real.cos (p.1 * √(euclideanNormSq p.2))) •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2)) := by
  have hr := (sqrt_euclideanNormSq_pos hp).ne'
  have ht1 : (![p.1, √(euclideanNormSq p.2)] : Fin 2 → ℝ) 1 ≠ 0 := by simpa using hr
  rw [ckGaussian_eq_fueterTransform (m := 3) (by decide) hp,
    fueterTransform_gaussian (m := 3) (by decide) one_mem_homogeneousMonogenicSubmodule hp,
    show (1 : CliffordPolynomial 3) = CliffordPolynomial.ofClifford 1 from rfl,
    cliffordPolynomialRealize_ofClifford_one, mul_one]
  have h8 := invCoordDeriv_iterate_cos (n := 1) le_rfl ht1
  have h10 := derivInvCoord_iterate_sin 1 ht1
  have a11 : invCoordDerivCoeff 1 1 = 1 := invCoordDerivCoeff_self 1
  have a22 : invCoordDerivCoeff 2 2 = 1 := invCoordDerivCoeff_self 2
  have a21 : invCoordDerivCoeff 2 1 = -1 := by
    rw [invCoordDerivCoeff_one (by norm_num)]; norm_num [Nat.doubleFactorial]
  simp only [Function.iterate_one, Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    Nat.reduceAdd, a11, a21, a22] at h8 h10
  simp only [show (3 - 1) / 2 = 1 from rfl, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
    Function.iterate_zero, id, Function.iterate_one, h8, h10, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  norm_num [Nat.doubleFactorial]
  module

/-- **[PS09, p. 11]**: for `m = 3`, `CK[exp(−|x|²/2)](x₀, 0) = exp(x₀²/2)(1 + x₀²)`. -/
theorem ckGaussian_three_axis (x₀ : ℝ) :
    ckGaussianExtension 3 (x₀, 0) =
      (Real.exp (x₀ ^ 2 / 2) * (1 + x₀ ^ 2)) • (1 : EuclideanCliffordAlgebra 3) := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, ckGaussian_axis 1 x₀]
  congr 2
  simp [Finset.sum_singleton, Nat.factorial]
  ring

end CliffordAnalysis
