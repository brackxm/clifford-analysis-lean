/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHermiteGenerating
public import CliffordAnalysis.Transform.CliffordGegenbauerBallWeight
public import ClassicalAnalysis.SpecialFunctions.OnePlusSquarePower

/-!
# The generating function of the Clifford–Gegenbauer polynomials in closed form

[DBPS14, §4, pp. 9–12]. For odd `m`, `K = k + (m − 1)/2`, `β = α + K` and `Pₖ` homogeneous
monogenic of degree `k`, `(1 + z²)^β` is holomorphic on `Ξ = {z : Im z > 0, 1 + z² ∉ (−∞, 0]}`
(`fueterGegenbauerDomain`), whose `Ω̃` contains `ℝ × {0 < |x| < 1}`. Here:

* `fueterTransform_one_add_sq_cpow_zero_fst` — `Ft[(1 + z²)^β, Pₖ](0, x)
  = (−2)^K (2k + m − 1)!! ∏_{j=1}^K (α + j) (1 − |x|²)^α Pₖ(x)` for `0 < |x| < 1`;
* `fueterTransform_one_add_sq_cpow_eqOn` — **[DBPS14, Theorem 2]**: `Ft[(1 + z²)^β, Pₖ]
  = (−2)^K (2k + m − 1)!! ∏_{j=1}^K (α + j) CK[(1 − |x|²)^α Pₖ]` off the axis, for every CK extension
  of `(1 − |x|²)^α Pₖ` on an `x₀`-normal neighbourhood of the unit ball (`IsNormalCKExtension`);
* `two_pow_mul_prod_smul_ckExtension_eq` — **[DBPS14, Theorem 3]**, for `2k + m ≥ 3`: the closed
  formula `2^{k+(m+1)/2} ∏_{n=1}^K (α + n) CK[(1 − |x|²)^α Pₖ] = (A + ωB) Pₖ`, `A`, `B` the printed
  sums (`gegenbauerClosedScalar`, `gegenbauerClosedVector`), which are real;
* `two_pow_mul_prod_smul_ckExtension_ne_printed` — for `m = 1` the printed formula fails: its scalar
  sum starts at `n = 1 > K = 0` and loses `Re (1 + Z²)^β` (with `Pₖ = 1`, `α = 0`, `2 CK[1] = 2 ≠ 0`);
* `ckExtension_ballGegenbauerWeight_three` — the case `m = 3`, `Pₖ = 1` (p. 11).

## The argument

Theorem 2: on `x₀ = 0` the Fueter transform only sees `(1 + z²)^β` on the imaginary axis
(`fueterTransform_zero_fst`), where it is `(1 − r²)^β`, and
`(r⁻¹ d/dr)^K (1 − r²)^{α+K} = (−2)^K ∏_{j=1}^K (α + j) (1 − r²)^α`; Fueter's theorem and the
uniqueness of the CK extension conclude. The source's route, `Ft` applied termwise to the binomial
series with Lemma 1, needs `Ft` to commute with the series; the identity of its proof is
`ringChoose_add_mul`. Theorem 3 is the closed form of `Ft` through `∂_zⁿ (1 + z²)^β
= (1 + z²)^{β−n} Q_n^{(β)}(z)` (`fueterTransform_eqOn_sum`, `iteratedDeriv_one_add_sq_cpow`), with
`Re (iⁿ w) = (iⁿ/2)(w + (−1)ⁿ w̄)` and the closed forms of `a_{j,n}`, `b_{j,n}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset Polynomial
open scoped ContDiff Nat Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The domain -/

/-- `Ξ = {z : Im z > 0, 1 + z² ∈ ℂ ∖ (−∞, 0]}`, where `(1 + z²)^β` is holomorphic. -/
def fueterGegenbauerDomain : Set ℂ := {z | 0 < z.im ∧ 1 + z ^ 2 ∈ slitPlane}

private theorem isOpen_fueterGegenbauerDomain : IsOpen fueterGegenbauerDomain :=
  isOpen_upperHalfPlaneSet.inter isOpen_one_add_sq_mem_slitPlane

private theorem differentiableOn_fueterGegenbauerDomain (β : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 + z ^ 2) ^ (β : ℂ)) fueterGegenbauerDomain :=
  (differentiableOn_one_add_sq_cpow β).mono fun _ hz => hz.2

private theorem one_add_sq_mem_slitPlane_of_lt {x₀ r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 + ((x₀ : ℂ) + r * I) ^ 2 ∈ slitPlane := by
  by_cases h0 : x₀ = 0
  · subst h0
    have : (1 : ℂ) + ((0 : ℝ) + r * I) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this]
    exact ofReal_mem_slitPlane.2 (by nlinarith)
  · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : (1 + ((x₀ : ℂ) + r * I) ^ 2).im = 2 * x₀ * r := by
      simp [sq]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h0) hr.ne'

/-- `ℝ × {0 < |x| < 1} ⊆ Ω̃`. -/
theorem mem_radialAxialDomain_fueterGegenbauerDomain {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0)
    (hp1 : euclideanNormSq p.2 < 1) :
    p ∈ radialAxialDomain m (planeToC ⁻¹' fueterGegenbauerDomain) := by
  have hr := sqrt_euclideanNormSq_pos hp
  have hr1 : √(euclideanNormSq p.2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hp1
  refine ⟨?_, ?_⟩
  · simpa [planeToC] using hr
  · simpa [planeToC] using one_add_sq_mem_slitPlane_of_lt (x₀ := p.1) hr hr1

/-! ## Theorem 2 -/

private theorem prod_range_add_sub (α : ℝ) : ∀ K : ℕ,
    ∏ j ∈ range K, (α + K - j) = ∏ j ∈ Icc 1 K, (α + j)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.prod_range_succ', Finset.prod_Icc_succ_top (show 1 ≤ K + 1 by omega)
      (fun j : ℕ => α + j), ← prod_range_add_sub α K]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring
    · ring

/-- **[DBPS14, p. 9]**, on `x₀ = 0`: for odd `m`, `K = k + (m − 1)/2` and `0 < |x| < 1`,
`Ft[(1 + z²)^{α+K}, Pₖ](0, x) = (−2)^K (2k + m − 1)!! ∏_{j=1}^K (α + j) (1 − |x|²)^α Pₖ(x)`. -/
theorem fueterTransform_one_add_sq_cpow_zero_fst (hm : Odd m) (α : ℝ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) :
    fueterTransform m k (fun z => (1 + z ^ 2) ^ ((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)) P (0, x) =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) •
        (ballGegenbauerWeight α x • cliffordPolynomialRealize m P x) := by
  set K := k + (m - 1) / 2 with hK
  set β : ℝ := α + K
  have hr := sqrt_euclideanNormSq_pos hx
  have hr1 : √(euclideanNormSq x) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hx1
  have hmem : √(euclideanNormSq x) ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
  rw [fueterTransform_zero_fst hm isOpen_fueterGegenbauerDomain (fun z hz => hz.1)
    (differentiableOn_fueterGegenbauerDomain β) hP
    (mem_radialAxialDomain_fueterGegenbauerDomain (p := (0, x)) hx hx1)]
  have hval : ∀ σ ∈ Ioo (0 : ℝ) 1, (1 + ((σ : ℂ) * I) ^ 2) ^ (β : ℂ) = (((1 - σ ^ 2) ^ β : ℝ) : ℂ) := by
    intro σ hσ
    have h1 : (1 : ℂ) + ((σ : ℂ) * I) ^ 2 = ((1 - σ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, I_sq]; ring
    rw [h1, ofReal_cpow (by nlinarith [hσ.1, hσ.2])]
  have hre : EqOn (fun σ : ℝ => ((1 + ((σ : ℂ) * I) ^ 2) ^ (β : ℂ)).re)
      (fun σ => (1 - σ ^ 2) ^ β) (Ioo 0 1) := fun σ hσ => by
    simp only [hval σ hσ, ofReal_re]
  have him : EqOn (fun σ : ℝ => ((1 + ((σ : ℂ) * I) ^ 2) ^ (β : ℂ)).im)
      (fun _ => 0) (Ioo 0 1) := fun σ hσ => by
    simp only [hval σ hσ, ofReal_im]
  rw [invDeriv_iterate_congr isOpen_Ioo hre _ hmem, derivInv_iterate_congr isOpen_Ioo him _ hmem,
    derivInv_iterate_zero, invDeriv_iterate_one_sub_sq_rpow β _ hmem, mul_zero, zero_smul, add_zero,
    smul_mul_assoc, one_mul, Real.sq_sqrt (euclideanNormSq_nonneg x),
    show β - K = α by ring, smul_smul]
  congr 1
  rw [ballGegenbauerWeight, show ∏ j ∈ range K, (-2 * (β - j)) = (-2) ^ K * ∏ j ∈ range K, (β - j) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range],
    show ∏ j ∈ range K, (β - j) = ∏ j ∈ range K, (α + K - j) from rfl, prod_range_add_sub]
  ring

/-- **[DBPS14, Theorem 2]**: for odd `m`, `K = k + (m − 1)/2` and every CK extension `F` of
`(1 − |x|²)^α Pₖ` on an `x₀`-normal neighbourhood `U` of the unit ball,
`Ft[(1 + z²)^{α+K}, Pₖ] = (−2)^K (2k + m − 1)!! ∏_{j=1}^K (α + j) F` on `U ∖ {x = 0}`. -/
theorem fueterTransform_one_add_sq_cpow_eqOn (hm : Odd m) (α : ℝ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {U : Set (ℝ × EuclideanPoint m)}
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)
      (unitBallSq m) U) :
    EqOn (fueterTransform m k (fun z => (1 + z ^ 2) ^ ((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)) P)
      (fun q => ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) • F q) (U ∩ {q | q.2 ≠ 0}) := by
  set c : ℝ := (-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
    ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)
  have hm0 : m ≠ 0 := by obtain ⟨M, rfl⟩ := hm; omega
  set Ω' : Set (EuclideanPoint m) := unitBallSq m ∩ {x | x ≠ 0}
  have hΩ' : IsOpen Ω' := isOpen_unitBallSq.inter isOpen_ne
  have hV := isX0NormalNhd_univ_prod (m := m) hΩ'
  have h₁ : IsNormalCKExtension (fun q => c • F q)
      (fun x => c • (ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)) Ω'
      (U ∩ univ ×ˢ Ω') := by
    refine ⟨hF.1.inter_of_subset hV inter_subset_left, ?_, fun x hx => ?_⟩
    · exact (hF.2.1.mono inter_subset_left).const_smul (hF.1.1.inter hV.1) c
    · simp only [hF.2.2 x hx.1]
  have h₂ : IsNormalCKExtension
      (fueterTransform m k (fun z => (1 + z ^ 2) ^ ((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)) P)
      (fun x => c • (ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)) Ω'
      (univ ×ˢ Ω') := by
    refine ⟨hV, (smoothCKMonogenicOnNhd_fueterTransform hm isOpen_fueterGegenbauerDomain
      (fun z hz => hz.1) (differentiableOn_fueterGegenbauerDomain _) hP).mono fun q hq =>
        mem_radialAxialDomain_fueterGegenbauerDomain hq.2.2 hq.2.1, fun x hx => ?_⟩
    exact fueterTransform_one_add_sq_cpow_zero_fst hm α hP hx.2 hx.1
  intro q hq
  have hq2 : q.2 ∈ unitBallSq m := ((isX0NormalNhd_iff.1 hF.1).2.2 q hq.1).1
  have hqV : q ∈ univ ×ˢ Ω' := ⟨trivial, hq2, hq.2⟩
  exact (h₂.eqOn hm0 h₁ ⟨hqV, hq.1, hqV⟩)

/-! ## Theorem 3 -/


/-- **The scalar sum of [DBPS14, Theorem 3]**: `∑_{n=1}^K a_{n,m,k}/r^{2k+m−n−1}
((1 + Z²)^{β−n} Q_n^{(β)}(Z) + (−1)ⁿ (1 + Z̄²)^{β−n} Q_n^{(β)}(Z̄))`,
`a_{n,m,k} = (−i)ⁿ (2k + m − n − 2)!/((2k + m − 2n − 1)!! (n − 1)!)`, `β = α + K`. -/
def gegenbauerClosedScalar (m k : ℕ) (α x₀ r : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (k + (m - 1) / 2),
    (-I) ^ n * ((2 * k + m - n - 2)! : ℂ) / (((2 * k + m - 2 * n - 1)‼ : ℂ) * ((n - 1)! : ℂ)) /
      (r : ℂ) ^ (2 * k + m - n - 1) *
      ((1 + ((x₀ : ℂ) + r * I) ^ 2) ^ (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ) - n) *
          aeval ((x₀ : ℂ) + r * I) (onePlusSqDerivPoly (α + (k + (m - 1) / 2 : ℕ)) n) +
        (-1) ^ n * (1 + starRingEnd ℂ ((x₀ : ℂ) + r * I) ^ 2) ^
            (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ) - n) *
          aeval (starRingEnd ℂ ((x₀ : ℂ) + r * I))
            (onePlusSqDerivPoly (α + (k + (m - 1) / 2 : ℕ)) n))

/-- **The vector sum of [DBPS14, Theorem 3]**: `∑_{n=0}^K b_{n,m,k}/r^{2k+m−n−1}
((1 + Z²)^{β−n} Q_n^{(β)}(Z) + (−1)^{n+1} (1 + Z̄²)^{β−n} Q_n^{(β)}(Z̄))`,
`b_{n,m,k} = (−i)^{n+1} (2k + m − n − 1)!/((2k + m − 2n − 1)!! n!)`. -/
def gegenbauerClosedVector (m k : ℕ) (α x₀ r : ℝ) : ℂ :=
  ∑ n ∈ range (k + (m - 1) / 2 + 1),
    (-I) ^ (n + 1) * ((2 * k + m - n - 1)! : ℂ) / (((2 * k + m - 2 * n - 1)‼ : ℂ) * (n ! : ℂ)) /
      (r : ℂ) ^ (2 * k + m - n - 1) *
      ((1 + ((x₀ : ℂ) + r * I) ^ 2) ^ (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ) - n) *
          aeval ((x₀ : ℂ) + r * I) (onePlusSqDerivPoly (α + (k + (m - 1) / 2 : ℕ)) n) +
        (-1) ^ (n + 1) * (1 + starRingEnd ℂ ((x₀ : ℂ) + r * I) ^ 2) ^
            (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ) - n) *
          aeval (starRingEnd ℂ ((x₀ : ℂ) + r * I))
            (onePlusSqDerivPoly (α + (k + (m - 1) / 2 : ℕ)) n))

/-- `(−i)ⁿ (w + (−1)ⁿ w̄) = 2(−1)ⁿ Re(iⁿ w)`. -/
private theorem neg_I_pow_mul_add_conj (n : ℕ) (w : ℂ) :
    (-I) ^ n * (w + (-1) ^ n * starRingEnd ℂ w) = ((2 * (-1) ^ n * (I ^ n * w).re : ℝ) : ℂ) := by
  have h : (I ^ n * w) + starRingEnd ℂ (I ^ n * w) = ((2 * (I ^ n * w).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have hc : starRingEnd ℂ (I ^ n * w) = (-I) ^ n * starRingEnd ℂ w := by
    rw [map_mul, map_pow, conj_I]
  have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have key : (-I) ^ n * (w + (-1) ^ n * starRingEnd ℂ w) =
      (-1) ^ n * ((I ^ n * w) + starRingEnd ℂ (I ^ n * w)) := by
    rw [hc, neg_pow I n]
    ring
  rw [key, h]
  push_cast
  ring

/-- `(−i)^{n+1} (w + (−1)^{n+1} w̄) = 2(−1)ⁿ Im(iⁿ w)`. -/
private theorem neg_I_pow_succ_mul_sub_conj (n : ℕ) (w : ℂ) :
    (-I) ^ (n + 1) * (w + (-1) ^ (n + 1) * starRingEnd ℂ w) =
      ((2 * (-1) ^ n * (I ^ n * w).im : ℝ) : ℂ) := by
  have h : (I ^ n * w) - starRingEnd ℂ (I ^ n * w) = ((2 * (I ^ n * w).im : ℝ) : ℂ) * I := by
    rw [Complex.sub_conj]
  have hc : starRingEnd ℂ (I ^ n * w) = (-I) ^ n * starRingEnd ℂ w := by
    rw [map_mul, map_pow, conj_I]
  have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have key : (-I) ^ (n + 1) * (w + (-1) ^ (n + 1) * starRingEnd ℂ w) =
      (-1) ^ n * (-I) * ((I ^ n * w) - starRingEnd ℂ (I ^ n * w)) := by
    rw [hc, neg_pow I n, neg_pow I (n + 1)]
    ring
  rw [key, h]
  push_cast
  linear_combination (-(2 * (-1) ^ n * ((I ^ n * w).im : ℂ))) * I_sq

private theorem two_K (hm : Odd m) : 2 * k + m - 1 = 2 * (k + (m - 1) / 2) := by
  obtain ⟨M, rfl⟩ := hm; omega

/-- The scalar term: `a_{n,m,k} (w + (−1)ⁿ w̄) = 2(−1)^K a_n^{(K)} Re(iⁿ w)`, `1 ≤ n ≤ K`. -/
private theorem scalar_term (hm : Odd m) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ k + (m - 1) / 2) (w : ℂ) :
    (-I) ^ n * ((2 * k + m - n - 2)! : ℂ) / (((2 * k + m - 2 * n - 1)‼ : ℂ) * ((n - 1)! : ℂ)) *
        (w + (-1) ^ n * starRingEnd ℂ w) =
      ((2 * (-1) ^ (k + (m - 1) / 2) * invCoordDerivCoeff (k + (m - 1) / 2) n * (I ^ n * w).re : ℝ) :
        ℂ) := by
  set K := k + (m - 1) / 2
  have h2K := two_K (k := k) hm
  rw [mul_div_assoc, mul_comm ((-I) ^ n), mul_assoc, neg_I_pow_mul_add_conj,
    invCoordDerivCoeff_eq_closed hn1 hnK, show 2 * k + m - n - 2 = 2 * K - n - 1 by omega,
    show 2 * k + m - 2 * n - 1 = 2 * (K - n) by omega, Nat.doubleFactorial_two_mul]
  push_cast
  have h1 : ((K - n)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hK2 : ((-1 : ℂ)) ^ K * (-1) ^ (K + n) = (-1) ^ n := by
    rw [← pow_add, show K + (K + n) = 2 * K + n by ring, pow_add, pow_mul]; simp
  linear_combination (-(2 * ((2 * K - n - 1)! : ℂ) * ((I ^ n * w).re : ℂ) /
    (2 ^ (K - n) * ((K - n)! : ℂ) * ((n - 1)! : ℂ)))) * hK2

/-- The vector term: `b_{n,m,k} (w + (−1)^{n+1} w̄) = 2(−1)^K a_{n+1}^{(K+1)} Im(iⁿ w)`, `n ≤ K`. -/
private theorem vector_term (hm : Odd m) {n : ℕ} (hnK : n ≤ k + (m - 1) / 2) (w : ℂ) :
    (-I) ^ (n + 1) * ((2 * k + m - n - 1)! : ℂ) / (((2 * k + m - 2 * n - 1)‼ : ℂ) * (n ! : ℂ)) *
        (w + (-1) ^ (n + 1) * starRingEnd ℂ w) =
      ((2 * (-1) ^ (k + (m - 1) / 2) * invCoordDerivCoeff (k + (m - 1) / 2 + 1) (n + 1) *
        (I ^ n * w).im : ℝ) : ℂ) := by
  set K := k + (m - 1) / 2
  have h2K := two_K (k := k) hm
  rw [mul_div_assoc, mul_comm ((-I) ^ (n + 1)), mul_assoc, neg_I_pow_succ_mul_sub_conj,
    invCoordDerivCoeff_succ_succ_eq_closed hnK, show 2 * k + m - n - 1 = 2 * K - n by omega,
    show 2 * k + m - 2 * n - 1 = 2 * (K - n) by omega, Nat.doubleFactorial_two_mul]
  push_cast
  have h1 : ((K - n)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hK2 : ((-1 : ℂ)) ^ K * (-1) ^ (K + n) = (-1) ^ n := by
    rw [← pow_add, show K + (K + n) = 2 * K + n by ring, pow_add, pow_mul]; simp
  linear_combination (-(2 * ((2 * K - n)! : ℂ) * ((I ^ n * w).im : ℂ) /
    (2 ^ (K - n) * ((K - n)! : ℂ) * (n ! : ℂ)))) * hK2

private theorem conj_term (β : ℝ) (n : ℕ) {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    (1 + starRingEnd ℂ z ^ 2) ^ ((β : ℂ) - n) * aeval (starRingEnd ℂ z) (onePlusSqDerivPoly β n) =
      starRingEnd ℂ ((1 + z ^ 2) ^ ((β : ℂ) - n) * aeval z (onePlusSqDerivPoly β n)) := by
  have e : (β : ℂ) - n = ((β - n : ℝ) : ℂ) := by push_cast; ring
  rw [e, one_add_conj_sq_cpow _ hz, aeval_conj, map_mul]

/-- The scalar sum is real: `A = 2(−1)^K ∑_ν a_ν^{(K)} Re(i^ν ∂_z^ν(1 + z²)^β(Z))/r^{2K−ν}`. -/
private theorem gegenbauerClosedScalar_eq (hm : Odd m) (hK : 1 ≤ k + (m - 1) / 2) (α : ℝ)
    (x₀ r : ℝ) (hz : 1 + ((x₀ : ℂ) + r * I) ^ 2 ∈ slitPlane) :
    gegenbauerClosedScalar m k α x₀ r =
      ((2 * (-1) ^ (k + (m - 1) / 2) * ∑ ν ∈ range (k + (m - 1) / 2 + 1),
        invCoordDerivCoeff (k + (m - 1) / 2) ν *
          (I ^ ν * iteratedDeriv ν (fun w : ℂ => (1 + w ^ 2) ^
            (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ))) ((x₀ : ℂ) + r * I)).re /
          r ^ (2 * (k + (m - 1) / 2) - ν) : ℝ) : ℂ) := by
  have h2K := two_K (k := k) hm
  set g : ℕ → ℝ := fun ν => invCoordDerivCoeff (k + (m - 1) / 2) ν *
    (I ^ ν * iteratedDeriv ν (fun w : ℂ => (1 + w ^ 2) ^
      (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ))) ((x₀ : ℂ) + r * I)).re /
      r ^ (2 * (k + (m - 1) / 2) - ν) with hg
  have hg0 : g 0 = 0 := by
    obtain ⟨K', hK'⟩ : ∃ K', k + (m - 1) / 2 = K' + 1 := ⟨k + (m - 1) / 2 - 1, by omega⟩
    simp only [g, hK', invCoordDerivCoeff_succ_zero, zero_mul, zero_div]
  rw [Finset.mul_sum, ofReal_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + (m - 1) / 2 + 1),
    mul_comm (2 * (-1) ^ (k + (m - 1) / 2) : ℝ) (g 0), hg0,
    zero_mul, ofReal_zero, zero_add, gegenbauerClosedScalar, ← Finset.Ico_add_one_right_eq_Icc]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnK⟩ := Finset.mem_Ico.1 hn
  rw [mul_assoc ((-1 : ℂ) ^ n), conj_term (α + (k + (m - 1) / 2 : ℕ)) n hz,
    ← iteratedDeriv_one_add_sq_cpow (α + (k + (m - 1) / 2 : ℕ)) n hz, div_mul_eq_mul_div,
    scalar_term hm hn1 (by omega), show 2 * k + m - n - 1 = 2 * (k + (m - 1) / 2) - n by omega]
  push_cast
  ring

/-- The vector sum is real: `B = 2(−1)^K ∑_ν a_{ν+1}^{(K+1)} Im(i^ν ∂_z^ν(1 + z²)^β(Z))/r^{2K−ν}`. -/
private theorem gegenbauerClosedVector_eq (hm : Odd m) (α : ℝ) (x₀ r : ℝ)
    (hz : 1 + ((x₀ : ℂ) + r * I) ^ 2 ∈ slitPlane) :
    gegenbauerClosedVector m k α x₀ r =
      ((2 * (-1) ^ (k + (m - 1) / 2) * ∑ ν ∈ range (k + (m - 1) / 2 + 1),
        invCoordDerivCoeff (k + (m - 1) / 2 + 1) (ν + 1) *
          (I ^ ν * iteratedDeriv ν (fun w : ℂ => (1 + w ^ 2) ^
            (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ))) ((x₀ : ℂ) + r * I)).im /
          r ^ (2 * (k + (m - 1) / 2) - ν) : ℝ) : ℂ) := by
  have h2K := two_K (k := k) hm
  rw [Finset.mul_sum, ofReal_sum, gegenbauerClosedVector]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnK : n ≤ k + (m - 1) / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  rw [mul_assoc ((-1 : ℂ) ^ (n + 1)), conj_term (α + (k + (m - 1) / 2 : ℕ)) n hz,
    ← iteratedDeriv_one_add_sq_cpow (α + (k + (m - 1) / 2 : ℕ)) n hz, div_mul_eq_mul_div,
    vector_term hm hnK, show 2 * k + m - n - 1 = 2 * (k + (m - 1) / 2) - n by omega]
  push_cast
  ring

private theorem axial_smul_compare (Q o : EuclideanCliffordAlgebra m) (a b a' b' s t : ℝ)
    (h1 : s * a = t * a') (h2 : s * b = t * b') :
    s • ((a • (1 : EuclideanCliffordAlgebra m) + b • o) * Q) =
      t • ((a' • (1 : EuclideanCliffordAlgebra m) + b' • o) * Q) := by
  rw [← smul_mul_assoc, ← smul_mul_assoc, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, h1, h2]

/-- **[DBPS14, Theorem 3]**: for odd `m` with `2k + m ≥ 3`, every real `α`, `β = α + K`,
`Z = x₀ + ir` and every CK extension `F` of `(1 − |x|²)^α Pₖ` on an `x₀`-normal neighbourhood `U`
of the unit ball, off the axis
`2^{k+(m+1)/2} ∏_{n=1}^K (α + n) F = (A + ωB) Pₖ`, with `A` the scalar sum
`∑_{n=1}^K a_{n,m,k}/r^{2k+m−n−1} ((1 + Z²)^{β−n} Q_n^{(β)}(Z) + (−1)ⁿ (1 + Z̄²)^{β−n} Q_n^{(β)}(Z̄))`
and `B` the vector sum `∑_{n=0}^K b_{n,m,k}/r^{2k+m−n−1} (… + (−1)^{n+1} …)`, both real. -/
theorem two_pow_mul_prod_smul_ckExtension_eq (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {U : Set (ℝ × EuclideanPoint m)} {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)
      (unitBallSq m) U) {p : ℝ × EuclideanPoint m} (hpU : p ∈ U) (hp : p.2 ≠ 0) :
    (2 ^ (k + (m + 1) / 2) * ∏ n ∈ Icc 1 (k + (m - 1) / 2), (α + n)) • F p =
        ((gegenbauerClosedScalar m k α p.1 √(euclideanNormSq p.2)).re • (1 : EuclideanCliffordAlgebra m) +
          (gegenbauerClosedVector m k α p.1 √(euclideanNormSq p.2)).re • ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) *
          cliffordPolynomialRealize m P p.2 ∧
      (gegenbauerClosedScalar m k α p.1 √(euclideanNormSq p.2)).im = 0 ∧ (gegenbauerClosedVector m k α p.1 √(euclideanNormSq p.2)).im = 0 := by
  have h2K := two_K (k := k) hm
  have hK : 1 ≤ (k + (m - 1) / 2) := by omega
  have hp2 : p.2 ∈ unitBallSq m := ((isX0NormalNhd_iff.1 hF.1).2.2 p hpU).1
  have hpΩ := mem_radialAxialDomain_fueterGegenbauerDomain hp hp2
  have hz : 1 + ((p.1 : ℂ) + (√(euclideanNormSq p.2) : ℝ) * I) ^ 2 ∈ slitPlane := by
    simpa [planeToC] using hpΩ.2
  rw [gegenbauerClosedScalar_eq hm hK α _ _ hz, gegenbauerClosedVector_eq hm α _ _ hz, ofReal_re,
    ofReal_re, ofReal_im, ofReal_im]
  refine ⟨?_, rfl, rfl⟩
  have hD : ((2 * k + m - 1)‼ : ℝ) ≠ 0 := by positivity
  have hc : ((-2 : ℝ) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ)) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hD
  refine smul_right_injective _ hc ?_
  simp only
  have h2 := fueterTransform_one_add_sq_cpow_eqOn hm α hP hF ⟨hpU, hp⟩
  have hsum := fueterTransform_eqOn_sum hm isOpen_fueterGegenbauerDomain (fun z hz => hz.1)
    (differentiableOn_fueterGegenbauerDomain (α + ((k + (m - 1) / 2) : ℕ))) hP hpΩ
  rw [hsum] at h2
  simp only [radialAxialMul, radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
  have hZ : planeToC ![p.1, √(euclideanNormSq p.2)] = (p.1 : ℂ) + (√(euclideanNormSq p.2) : ℝ) * I := by
    simp [planeToC]
  rw [hZ] at h2
  rw [smul_smul, show (-2 : ℝ) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
      (2 ^ (k + (m + 1) / 2) * ∏ n ∈ Icc 1 (k + (m - 1) / 2), (α + n)) =
      2 ^ (k + (m + 1) / 2) * ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
      ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) by ring, ← smul_smul, ← h2]
  have hm1 : ((-1 : ℝ) ^ (k + (m - 1) / 2) * (-1) ^ (k + (m - 1) / 2)) = 1 := by
    rw [← mul_pow]; simp
  rw [show k + (m + 1) / 2 = k + (m - 1) / 2 + 1 by omega,
    show (-2 : ℝ) ^ (k + (m - 1) / 2) = (-1) ^ (k + (m - 1) / 2) * 2 ^ (k + (m - 1) / 2) by
      rw [← mul_pow]; norm_num]
  refine axial_smul_compare _ _ _ _ _ _ _ _ ?_ ?_
  · linear_combination (-2 ^ (k + (m - 1) / 2) * 2 * ((2 * k + m - 1)‼ : ℝ) *
      ∑ ν ∈ range (k + (m - 1) / 2 + 1), invCoordDerivCoeff (k + (m - 1) / 2) ν *
      (I ^ ν * iteratedDeriv ν (fun w : ℂ => (1 + w ^ 2) ^ (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)))
        ((p.1 : ℂ) + (√(euclideanNormSq p.2) : ℝ) * I)).re /
          √(euclideanNormSq p.2) ^ (2 * (k + (m - 1) / 2) - ν)) * hm1
  · linear_combination (-2 ^ (k + (m - 1) / 2) * 2 * ((2 * k + m - 1)‼ : ℝ) *
      ∑ ν ∈ range (k + (m - 1) / 2 + 1), invCoordDerivCoeff (k + (m - 1) / 2 + 1) (ν + 1) *
      (I ^ ν * iteratedDeriv ν (fun w : ℂ => (1 + w ^ 2) ^ (((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)))
        ((p.1 : ℂ) + (√(euclideanNormSq p.2) : ℝ) * I)).im /
          √(euclideanNormSq p.2) ^ (2 * (k + (m - 1) / 2) - ν)) * hm1

/-- **[DBPS14, Theorem 3] fails as printed for `m = 1`**: there `Pₖ = 1`, `k = K = 0`, and the
scalar sum `∑_{n=1}^{0}` is empty; for `α = 0`, the constant `F = 1` is a CK extension of
`(1 − |x|²)⁰ · 1` on `ℝ × B(1)`, but `2^{(m+1)/2} F = 2` while the printed right side is `0`. -/
theorem two_pow_mul_prod_smul_ckExtension_ne_printed :
    ∃ (U : Set (ℝ × EuclideanPoint 1)) (F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1),
      IsNormalCKExtension F (fun x => ballGegenbauerWeight 0 x •
        cliffordPolynomialRealize 1 (1 : CliffordPolynomial 1) x) (unitBallSq 1) U ∧
      ∃ p ∈ U, p.2 ≠ 0 ∧
        (2 ^ (0 + (1 + 1) / 2) * ∏ n ∈ Icc 1 (0 + (1 - 1) / 2 : ℕ), ((0 : ℝ) + n)) • F p ≠
          ((gegenbauerClosedScalar 1 0 0 p.1 √(euclideanNormSq p.2)).re • (1 : EuclideanCliffordAlgebra 1) +
            (gegenbauerClosedVector 1 0 0 p.1 √(euclideanNormSq p.2)).re •
              ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 1) p.2)) *
            cliffordPolynomialRealize 1 (1 : CliffordPolynomial 1) p.2 := by
  have h1 : cliffordPolynomialRealize 1 (1 : CliffordPolynomial 1) =
      fun _ => (1 : EuclideanCliffordAlgebra 1) :=
    funext cliffordPolynomialRealize_ofClifford_one
  set x : EuclideanPoint 1 := fun _ => 1 / 2
  have hx : x ≠ 0 := fun h => by simpa [x] using congrFun h 0
  have hx1 : x ∈ unitBallSq 1 := by
    simp [unitBallSq, euclideanNormSq, x]; norm_num
  refine ⟨Set.univ ×ˢ unitBallSq 1, fun _ => 1, ⟨isX0NormalNhd_univ_prod isOpen_unitBallSq,
    fun q _ => ⟨contDiffAt_const, ?_⟩, fun y _ => by simp [ballGegenbauerWeight, h1]⟩,
    (0, x), ⟨trivial, hx1⟩, hx, ?_⟩
  · simp [smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, smoothDirac, smoothPartial,
      ← Pi.zero_def]
  · simp only [gegenbauerClosedScalar, gegenbauerClosedVector, h1]
    simp [Finset.Icc_eq_empty_of_lt, onePlusSqDerivPoly_zero]

/-- **[DBPS14, p. 11]**, `m = 3`, `Pₖ = 1`, `α ≠ −1`, `Z = x₀ + ir`, off the axis:
`CK[(1 − |x|²)^α](x) = −(i/2r)(Z(1 + Z²)^α − Z̄(1 + Z̄²)^α)
− (ω/2r)(Z(1 + Z²)^α + Z̄(1 + Z̄²)^α + (i/(2(α + 1)r))((1 + Z²)^{α+1} − (1 + Z̄²)^{α+1}))`, both
brackets real. -/
theorem ckExtension_ballGegenbauerWeight_three {α : ℝ} (hα : α ≠ -1)
    {U : Set (ℝ × EuclideanPoint 3)} {F : ℝ × EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x •
      cliffordPolynomialRealize 3 (1 : CliffordPolynomial 3) x) (unitBallSq 3) U)
    {p : ℝ × EuclideanPoint 3} (hpU : p ∈ U) (hp : p.2 ≠ 0) :
    F p = (-(I / (2 * √(euclideanNormSq p.2))) *
          (((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) -
            starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ))).re •
          (1 : EuclideanCliffordAlgebra 3) +
        (-(1 / (2 * √(euclideanNormSq p.2))) *
          (((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) +
            starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) +
            I / (2 * (α + 1) * √(euclideanNormSq p.2)) *
              ((1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ ((α + 1 : ℝ) : ℂ) -
                (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^
                  ((α + 1 : ℝ) : ℂ)))).re •
          ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2) := by
  have h1 : cliffordPolynomialRealize 3 (1 : CliffordPolynomial 3) =
      fun _ => (1 : EuclideanCliffordAlgebra 3) :=
    funext cliffordPolynomialRealize_ofClifford_one
  have hr := sqrt_euclideanNormSq_pos hp
  have hα1 : (α + 1 : ℝ) ≠ 0 := fun h => hα (by linarith)
  obtain ⟨h3, -, -⟩ := two_pow_mul_prod_smul_ckExtension_eq (m := 3) (k := 0) (by decide)
    (by norm_num) α one_mem_homogeneousMonogenicSubmodule hF hpU hp
  simp only [h1, mul_one] at h3
  have hc : (2 ^ (0 + (3 + 1) / 2) * ∏ n ∈ Icc 1 (0 + (3 - 1) / 2 : ℕ), (α + n) : ℝ) = 4 * (α + 1) := by
    norm_num
  rw [hc] at h3
  set r := √(euclideanNormSq p.2)
  set Z : ℂ := (p.1 : ℂ) + r * I with hZ
  have hZc : starRingEnd ℂ Z = (p.1 : ℂ) + -((r : ℂ) * I) := by
    rw [hZ, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hα0 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast hα1
  have hS : gegenbauerClosedScalar 3 0 α p.1 r = ((4 * (α + 1) : ℝ) : ℂ) *
      (-(I / (2 * r)) * (Z * (1 + Z ^ 2) ^ (α : ℂ) - starRingEnd ℂ Z *
        (1 + starRingEnd ℂ Z ^ 2) ^ (α : ℂ))) := by
    simp only [gegenbauerClosedScalar]
    norm_num [onePlusSqDerivPoly_succ]
    rw [hZc, hZ]
    field_simp
    ring
  have hV : gegenbauerClosedVector 3 0 α p.1 r = ((4 * (α + 1) : ℝ) : ℂ) *
      (-(1 / (2 * r)) * (Z * (1 + Z ^ 2) ^ (α : ℂ) + starRingEnd ℂ Z *
        (1 + starRingEnd ℂ Z ^ 2) ^ (α : ℂ) + I / (2 * (α + 1) * r) *
          ((1 + Z ^ 2) ^ ((α + 1 : ℝ) : ℂ) - (1 + starRingEnd ℂ Z ^ 2) ^ ((α + 1 : ℝ) : ℂ)))) := by
    simp only [gegenbauerClosedVector]
    norm_num [Finset.sum_range_succ, onePlusSqDerivPoly_succ]
    rw [hZc, hZ]
    field_simp
    ring
  have h4 : (4 * (α + 1) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hα1
  rw [hS, hV, re_ofReal_mul, re_ofReal_mul] at h3
  rw [← inv_smul_smul₀ h4 (F p), h3, smul_add, smul_smul, smul_smul, inv_mul_cancel_left₀ h4,
    inv_mul_cancel_left₀ h4]

/-! ## Corollary 2 -/

private theorem gegenbauerClosedScalar_add_two_mul (m k : ℕ) (α x₀ r : ℝ) (hm : Odd m) :
    gegenbauerClosedScalar (m + 2 * k) 0 α x₀ r = gegenbauerClosedScalar m k α x₀ r := by
  simp only [gegenbauerClosedScalar]
  rw [show 2 * 0 + (m + 2 * k) = 2 * k + m by ring,
    show 0 + (m + 2 * k - 1) / 2 = k + (m - 1) / 2 by obtain ⟨M, rfl⟩ := hm; omega]

private theorem gegenbauerClosedVector_add_two_mul (m k : ℕ) (α x₀ r : ℝ) (hm : Odd m) :
    gegenbauerClosedVector (m + 2 * k) 0 α x₀ r = gegenbauerClosedVector m k α x₀ r := by
  simp only [gegenbauerClosedVector]
  rw [show 2 * 0 + (m + 2 * k) = 2 * k + m by ring,
    show 0 + (m + 2 * k - 1) / 2 = k + (m - 1) / 2 by obtain ⟨M, rfl⟩ := hm; omega]

/-- The two coordinates of Theorem 3 for `m + 2k` and `P = 1` against the series (5). -/
private theorem hasSum_jacobi_aux (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ ε > 0, ∀ x₀ : ℝ, |x₀| < ε →
      HasSum (fun n => (2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n) * n.factorial * (ascPochhammer ℝ n).eval (α - n + 1) * x₀ ^ (2 * n) /
            (2 * n).factorial * (1 - r ^ 2) ^ (α - 2 * n) *
              (jacobiP n (k + m / 2 - 1) (α - 2 * n)).eval (1 - 2 * r ^ 2)))
        (gegenbauerClosedScalar m k α x₀ r).re ∧
      HasSum (fun n => (2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n + 1) * n.factorial * (ascPochhammer ℝ (n + 1)).eval (α - n) *
            x₀ ^ (2 * n + 1) / (2 * n + 1).factorial * (1 - r ^ 2) ^ (α - 2 * n - 1) * r *
              (jacobiP n (k + m / 2) (α - 2 * n - 1)).eval (1 - 2 * r ^ 2)))
        (gegenbauerClosedVector m k α x₀ r).re := by
  set N := m + 2 * k with hN
  have hN1 : 0 < N := by omega
  have hNo : Odd N := hm.add_even (even_two_mul k)
  have hNk : 3 ≤ 2 * 0 + N := by omega
  set e : EuclideanPoint N := standardBasisVector ⟨0, hN1⟩ with he
  have hnx : euclideanNormSq (r • e) = r ^ 2 := by
    rw [euclideanNormSq_smul, show euclideanNormSq e = 1 by
      simp [e, euclideanNormSq, standardBasisVector, Pi.single_apply], mul_one]
  have hsx : √(euclideanNormSq (r • e)) = r := by rw [hnx, Real.sqrt_sq hr.le]
  have hx : r • e ≠ 0 := fun h => by
    have := congrArg euclideanNormSq h
    rw [hnx] at this; simp [euclideanNormSq] at this; nlinarith
  have hxB : r • e ∈ unitBallSq N := by
    show euclideanNormSq (r • e) < 1; rw [hnx]; nlinarith
  have h1 : cliffordPolynomialRealize N (1 : CliffordPolynomial N) =
      fun _ => (1 : EuclideanCliffordAlgebra N) :=
    funext cliffordPolynomialRealize_ofClifford_one
  obtain ⟨U, F, hF, hS⟩ := exists_isNormalCKExtension_ballGegenbauerWeight (by omega : N ≠ 0) α
    (1 : CliffordPolynomial N)
  obtain ⟨ρ, hρ, hρS⟩ := hS (r • e) hxB
  have hU0 : ((0 : ℝ), r • e) ∈ U := hF.1.2.1 _ hxB
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hF.1.1 _ hU0
  refine ⟨min ρ δ, lt_min hρ hδ, fun x₀ hx₀ => ?_⟩
  have hxU : ((x₀, r • e) : ℝ × EuclideanPoint N) ∈ U := hδU (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
    exact hx₀.trans_le (min_le_right _ _))
  have hser := hρS x₀ (hx₀.trans_le (min_le_left _ _))
  obtain ⟨hT, -, -⟩ := two_pow_mul_prod_smul_ckExtension_eq hNo hNk α
    (one_mem_homogeneousMonogenicSubmodule (n := N)) hF hxU hx
  simp only [h1, mul_one, hsx] at hT
  obtain ⟨M₀, hM₀⟩ := id hm
  rw [show 0 + (N + 1) / 2 = k + (m + 1) / 2 by omega,
    show 0 + (N - 1) / 2 = k + (m - 1) / 2 by omega] at hT
  set M : ℝ := 2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)
  have hc := coord_smul_one_add N hN1
  have hι : euclideanCliffordCoordinateEquiv N (CliffordAlgebra.ι (euclideanQuadraticForm N) e) ∅ = 0 ∧
      euclideanCliffordCoordinateEquiv N (CliffordAlgebra.ι (euclideanQuadraticForm N) e)
        {⟨0, hN1⟩} = 1 := by
    simpa only [one_smul] using coord_ι_smul N hN1 1
  have hT0 := congrArg (fun y => euclideanCliffordCoordinateEquiv N y ∅) hT
  have hT1 := congrArg (fun y => euclideanCliffordCoordinateEquiv N y {⟨0, hN1⟩}) hT
  beta_reduce at hT0 hT1
  rw [(hc _ _ r hr).1] at hT0
  rw [(hc _ _ r hr).2] at hT1
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hT0 hT1
  have hs0 := (Pi.hasSum.1 hser ∅).mul_left M
  have hs1 := (Pi.hasSum.1 hser {⟨0, hN1⟩}).mul_left M
  have eS : gegenbauerClosedScalar N 0 α x₀ r = gegenbauerClosedScalar m k α x₀ r :=
    gegenbauerClosedScalar_add_two_mul m k α x₀ r hm
  have eV : gegenbauerClosedVector N 0 α x₀ r = gegenbauerClosedVector m k α x₀ r :=
    gegenbauerClosedVector_add_two_mul m k α x₀ r hm
  rw [hT0, eS] at hs0
  rw [hT1, eV] at hs1
  have hpar0 : ((0 : ℕ) : ℝ) + (N : ℝ) / 2 - 1 = k + m / 2 - 1 := by rw [hN]; push_cast; ring
  have hpar1 : ((0 : ℕ) : ℝ) + (N : ℝ) / 2 = k + m / 2 := by rw [hN]; push_cast; ring
  constructor
  · rw [← (show Function.Injective (fun j : ℕ => 2 * j) from fun a b h => by
      simp only at h; omega).hasSum_iff] at hs0
    · refine hs0.congr_fun fun j => ?_
      simp only [Function.comp, map_smul, Pi.smul_apply, smul_eq_mul,
        realize_cliffordGegenbauerBall_two_mul (one_mem_homogeneousMonogenicSubmodule (n := N)),
        h1, euclideanCliffordCoordinateEquiv_one, Pi.single_eq_same, mul_one, ballGegenbauerWeight,
        hnx, hpar0]
      push_cast
      rw [show α - 2 * (j : ℝ) + j + 1 = α - j + 1 by ring]
      ring
    · intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := by
        rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
        · exact absurd ⟨j, rfl⟩ hn
        · exact ⟨j, rfl⟩
      simp only [map_smul, Pi.smul_apply, smul_eq_mul,
        realize_cliffordGegenbauerBall_two_mul_add_one (one_mem_homogeneousMonogenicSubmodule (n := N)),
        h1, mul_one, hι.1, mul_zero]
  · rw [← (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun a b h => by
      simp only at h; omega).hasSum_iff] at hs1
    · refine hs1.congr_fun fun j => ?_
      simp only [Function.comp, map_smul, Pi.smul_apply, smul_eq_mul,
        realize_cliffordGegenbauerBall_two_mul_add_one (one_mem_homogeneousMonogenicSubmodule (n := N)),
        h1, mul_one, hι.2, ballGegenbauerWeight, hnx, hpar1]
      push_cast
      rw [show α - (2 * (j : ℝ) + 1) + j + 1 = α - j by ring]
      ring_nf
    · intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := by
        rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
        · exact ⟨j, rfl⟩
        · exact absurd ⟨j, rfl⟩ hn
      simp only [map_smul, Pi.smul_apply, smul_eq_mul,
        realize_cliffordGegenbauerBall_two_mul (one_mem_homogeneousMonogenicSubmodule (n := N)),
        h1, euclideanCliffordCoordinateEquiv_one]
      simp

/-- **[DBPS14, Corollary 2 (i)]**: for odd `m`, `2k + m ≥ 3` and `0 < r < 1`, for `|x₀|` small,
`∑_{n=1}^K a_{n,m,k}/r^{2k+m−n−1} ((1 + Z²)^{β−n} Q_n^{(β)}(Z) + (−1)ⁿ (1 + Z̄²)^{β−n} Q_n^{(β)}(Z̄))
= M ∑ₙ 2^{2n} n! (α − n + 1)_n x₀^{2n}/(2n)! (1 − r²)^{α−2n} P_n^{(k+m/2−1, α−2n)}(1 − 2r²)`,
`M = 2^{k+(m+1)/2} ∏_{n=1}^K (α + n)`. -/
theorem hasSum_jacobi_scalar (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ ε > 0, ∀ x₀ : ℝ, |x₀| < ε →
      HasSum (fun n => (((2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n) * n.factorial * (ascPochhammer ℝ n).eval (α - n + 1) * x₀ ^ (2 * n) /
            (2 * n).factorial * (1 - r ^ 2) ^ (α - 2 * n) *
              (jacobiP n (k + m / 2 - 1) (α - 2 * n)).eval (1 - 2 * r ^ 2)) : ℝ) : ℂ))
        (gegenbauerClosedScalar m k α x₀ r) := by
  obtain ⟨ε, hε, h⟩ := hasSum_jacobi_aux hm hk α hr hr1
  refine ⟨ε, hε, fun x₀ hx₀ => ?_⟩
  have hz := one_add_sq_mem_slitPlane_of_lt (x₀ := x₀) hr hr1
  have hS : gegenbauerClosedScalar m k α x₀ r = ((gegenbauerClosedScalar m k α x₀ r).re : ℂ) := by
    rw [gegenbauerClosedScalar_eq hm (by omega) α x₀ r hz, ofReal_re]
  rw [hS]
  exact Complex.hasSum_ofReal.2 (h x₀ hx₀).1

/-- **[DBPS14, Corollary 2 (ii)]**: for odd `m`, `2k + m ≥ 3` and `0 < r < 1`, for `|x₀|` small,
`∑_{n=0}^K b_{n,m,k}/r^{2k+m−n−1} ((1 + Z²)^{β−n} Q_n^{(β)}(Z) + (−1)^{n+1} (1 + Z̄²)^{β−n} Q_n^{(β)}(Z̄))
= M ∑ₙ 2^{2n+1} n! (α − n)_{n+1} x₀^{2n+1}/(2n + 1)! (1 − r²)^{α−2n−1} r
P_n^{(k+m/2, α−2n−1)}(1 − 2r²)`. -/
theorem hasSum_jacobi_vector (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ ε > 0, ∀ x₀ : ℝ, |x₀| < ε →
      HasSum (fun n => (((2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n + 1) * n.factorial * (ascPochhammer ℝ (n + 1)).eval (α - n) *
            x₀ ^ (2 * n + 1) / (2 * n + 1).factorial * (1 - r ^ 2) ^ (α - 2 * n - 1) * r *
              (jacobiP n (k + m / 2) (α - 2 * n - 1)).eval (1 - 2 * r ^ 2)) : ℝ) : ℂ))
        (gegenbauerClosedVector m k α x₀ r) := by
  obtain ⟨ε, hε, h⟩ := hasSum_jacobi_aux hm hk α hr hr1
  refine ⟨ε, hε, fun x₀ hx₀ => ?_⟩
  have hz := one_add_sq_mem_slitPlane_of_lt (x₀ := x₀) hr hr1
  have hV : gegenbauerClosedVector m k α x₀ r = ((gegenbauerClosedVector m k α x₀ r).re : ℂ) := by
    rw [gegenbauerClosedVector_eq hm α x₀ r hz, ofReal_re]
  rw [hV]
  exact Complex.hasSum_ofReal.2 (h x₀ hx₀).2

end CliffordAnalysis
