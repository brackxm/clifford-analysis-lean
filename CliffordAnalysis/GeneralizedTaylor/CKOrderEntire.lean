/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKOrderTest
public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.FunctionTheory.CKPrimitive
public import CliffordAnalysis.Harmonic.GeneralizedCKPowerSeries

/-!
# The generalized CK extension of order `k` of an entire function

[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.4, proof of Theorem 5.4.2, p. 276], `q = 1`, in the
`(x₀, x)` model. For `φ(x₀) = ∑ₘ aₘ x₀ᵐ` entire (`∑ₘ |aₘ| Rᵐ < ∞` for every `R`) and
`Pₖ ∈ M⁺(n, k)`, the generalized CK extension of order `k` of `φ Pₖ` is the series of the
extensions of the monomials,

`GCK_k[φ Pₖ] = ∑ₘ aₘ GCK_k[x₀ᵐ Pₖ]`,   `GCK_k[x₀ᵐ Pₖ] = ∑_{j ≤ m} m!/(m − j)! x₀^{m−j}/Π_j xʲ Pₖ`

(`generalizedCKOrderEntire`): its partial sums are the extensions `GCK_k[φ_M Pₖ]` of the Taylor
polynomials `φ_M` of `φ`, monogenic by `smoothCKDirac_generalizedCKOrderPoly`.

* `generalizedCKOrderConst_ge_factorial` — `Π_j ≥ j!`, since `κ(t) ≥ t`.
* `norm_coord_ι_pow_mul_le` — from `|ab| ≤ ‖𝕄‖ |a| |b|` in coordinates (`norm_coord_mul_le`),
  `|xʲ P| ≤ (‖𝕄‖ |x|)ʲ |P|`.
* `norm_generalizedCKOrderPoly_pow_le` — **the bound**
  `|GCK_k[x₀ᵐ Pₖ](x₀, x)| ≤ |Pₖ(x)| (|x₀| + ‖𝕄‖ |x|)ᵐ`, from `m!/(m − j)!/Π_j ≤ (m choose j)` and
  the binomial theorem.
* `smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow` — each `GCK_k[x₀ᵐ Pₖ]` is monogenic on
  `ℝ^{n+1}`.
* `tendstoLocallyUniformlyOn_generalizedCKOrderEntire` — the series converges locally uniformly on
  `ℝ^{n+1}` (Weierstrass' M-test on compact sets).
* `smoothCKMonogenicOnNhd_generalizedCKOrderEntire` — **`GCK_k[φ Pₖ]` is monogenic on `ℝ^{n+1}`**,
  `n ≥ 1` (Weierstrass' theorem for series of monogenic functions).
* `generalizedCKOrderEntireRight`, `smoothCKRightDirac_generalizedCKOrderEntireRight` — **its
  reverse is right monogenic**: the source's `ψ = T_k⁻¹(φ)` exists for entire `φ`.

## Deviations from the source

The source's `φ` is analytic on a neighbourhood of `K`, `M_r^+(p, k; C)`-valued; here `φ` is real
and entire, given by its Taylor coefficients at `0`, and multiplies one `Pₖ`, so that the extension
is defined on all of `ℝ^{n+1}`. Analytic `φ` on a neighbourhood of an interval would need the same
series about several centres and their agreement on overlaps, which is
`GeneralizedTaylor/CKOrderSeries.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

theorem generalizedCKOrderConst_ge_factorial (hn : 0 < n) (k : ℕ) :
    ∀ j, (j.factorial : ℝ) ≤ generalizedCKOrderConst n k j
  | 0 => by simp [generalizedCKOrderConst]
  | j + 1 => by
    rw [generalizedCKOrderConst, Nat.factorial_succ, Nat.cast_mul, mul_comm ((j + 1 : ℕ) : ℝ)]
    refine mul_le_mul (generalizedCKOrderConst_ge_factorial hn k j) ?_ (by positivity)
      (generalizedCKOrderConst_pos hn k j).le
    unfold positionPowerDiracConstant
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    split_ifs <;> push_cast <;> linarith

theorem norm_coord_ι_pow_mul_le (x : EuclideanPoint n) (b : EuclideanCliffordAlgebra n) :
    ∀ j, ‖𝔈 (ιₙ x ^ j * b)‖ ≤ (‖𝕄‖ * ‖𝔈 (ιₙ x)‖) ^ j * ‖𝔈 b‖
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', mul_assoc]
    refine (norm_coord_mul_le _ _).trans ?_
    have h := norm_coord_ι_pow_mul_le x b j
    calc ‖𝕄‖ * ‖𝔈 (ιₙ x)‖ * ‖𝔈 (ιₙ x ^ j * b)‖
        ≤ ‖𝕄‖ * ‖𝔈 (ιₙ x)‖ * ((‖𝕄‖ * ‖𝔈 (ιₙ x)‖) ^ j * ‖𝔈 b‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (‖𝕄‖ * ‖𝔈 (ιₙ x)‖) ^ (j + 1) * ‖𝔈 b‖ := by ring

variable {k : ℕ} {P : CliffordPolynomial n}

/-- **The bound** `|GCK_k[x₀ᵐ Pₖ](x₀, x)| ≤ |Pₖ(x)| (|x₀| + ‖𝕄‖ |x|)ᵐ`, in coordinates. -/
theorem norm_generalizedCKOrderPoly_pow_le (hn : 0 < n) (m : ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (generalizedCKOrderPoly n k m P (fun t => t ^ m) p)‖ ≤
      ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ * (|p.1| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖) ^ m := by
  set b := ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖ with hb
  have hb0 : 0 ≤ b := by positivity
  rw [generalizedCKOrderPoly, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [add_comm |p.1|, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [map_smul, norm_smul, iteratedDeriv_pow, cliffordPolynomialRealize_polynomialPositionPower,
    Real.norm_eq_abs]
  have hPi := generalizedCKOrderConst_pos hn k j
  have hfac := generalizedCKOrderConst_ge_factorial hn k j
  have hc : |(m.descFactorial j : ℝ) * p.1 ^ (m - j) / generalizedCKOrderConst n k j| ≤
      (m.choose j : ℝ) * |p.1| ^ (m - j) := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hPi, Nat.abs_cast,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_le_iff₀ hPi]
    have h0 : (0 : ℝ) ≤ (m.choose j : ℝ) * |p.1| ^ (m - j) := by positivity
    calc (j.factorial : ℝ) * (m.choose j) * |p.1| ^ (m - j)
        = (j.factorial : ℝ) * ((m.choose j : ℝ) * |p.1| ^ (m - j)) := by ring
      _ ≤ generalizedCKOrderConst n k j * ((m.choose j : ℝ) * |p.1| ^ (m - j)) :=
          mul_le_mul_of_nonneg_right hfac h0
      _ = (m.choose j : ℝ) * |p.1| ^ (m - j) * generalizedCKOrderConst n k j := by ring
  calc |(m.descFactorial j : ℝ) * p.1 ^ (m - j) / generalizedCKOrderConst n k j| *
        ‖𝔈 (ιₙ p.2 ^ j * cliffordPolynomialRealize n P p.2)‖
      ≤ ((m.choose j : ℝ) * |p.1| ^ (m - j)) *
        (b ^ j * ‖𝔈 (cliffordPolynomialRealize n P p.2)‖) :=
        mul_le_mul hc (norm_coord_ι_pow_mul_le _ _ j) (norm_nonneg _) (by positivity)
    _ = ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ * (b ^ j * |p.1| ^ (m - j) * (m.choose j)) := by
        ring

theorem contDiff_ckCoordinates_generalizedCKOrderPoly_pow (m : ℕ) :
    ContDiff ℝ ∞ (ckCoordinates (generalizedCKOrderPoly n k m P (fun t => t ^ m))) := by
  have he : ckCoordinates (generalizedCKOrderPoly n k m P (fun t => t ^ m)) = fun q =>
      ∑ j ∈ Finset.range (m + 1), ((m.descFactorial j : ℝ) * q.1 ^ (m - j) /
        generalizedCKOrderConst n k j) •
          𝔈 (cliffordPolynomialRealize n (polynomialPositionPower j P) q.2) := by
    funext q
    simp [ckCoordinates, generalizedCKOrderPoly, iteratedDeriv_pow]
  rw [he]
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanPoint n =>
      (m.descFactorial j : ℝ) * q.1 ^ (m - j) / generalizedCKOrderConst n k j :=
    (contDiff_const.mul (contDiff_fst.pow _)).div_const _
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanPoint n =>
      𝔈 (cliffordPolynomialRealize n (polynomialPositionPower j P) q.2) :=
    (cliffordPolynomialRealize_smooth _).comp contDiff_snd
  exact h1.smul h2

/-- Each `GCK_k[x₀ᵐ Pₖ]` is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow (hn : 0 < n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) :
    SmoothCKMonogenicOnNhd (generalizedCKOrderPoly n k m P (fun t => t ^ m)) univ := by
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).2
    ⟨(contDiff_ckCoordinates_generalizedCKOrderPoly_pow m).contDiffOn, fun p _ => ?_⟩
  refine smoothCKDirac_generalizedCKOrderPoly hn hP (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t ^ m)
    (fun t => ?_) p
  rw [iteratedDeriv_pow, Nat.descFactorial_of_lt (Nat.lt_succ_self m)]
  simp

/-- **The generalized CK extension of order `k` of `φ Pₖ`**, `φ = ∑ₘ aₘ x₀ᵐ`:
`∑ₘ aₘ GCK_k[x₀ᵐ Pₖ]`, summed in coordinates. -/
def generalizedCKOrderEntire (n k : ℕ) (P : CliffordPolynomial n) (a : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∑' m, a m • euclideanCliffordCoordinateEquiv n
        (generalizedCKOrderPoly n k m P (fun t => t ^ m) p))

/-- **The series converges locally uniformly on `ℝ^{n+1}`** for `∑ₘ |aₘ| Rᵐ < ∞` for every `R`. -/
theorem tendstoLocallyUniformlyOn_generalizedCKOrderEntire (hn : 0 < n) {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, Summable fun m => |a m| * R ^ m) :
    TendstoLocallyUniformlyOn
      (fun N => ckCoordinates (fun p => ∑ m ∈ Finset.range N,
        a m • generalizedCKOrderPoly n k m P (fun t => t ^ m) p))
      (ckCoordinates (generalizedCKOrderEntire n k P a)) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro Q _ hQ
  have hc1 : Continuous fun p : ℝ × EuclideanPoint n => ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ :=
    ((cliffordPolynomialRealize_smooth P).continuous.comp continuous_snd).norm
  have hc2 : Continuous fun p : ℝ × EuclideanPoint n => |p.1| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖ :=
    continuous_fst.abs.add (continuous_const.mul
      (((cliffordVectorCoord n).continuous.comp continuous_snd).norm))
  obtain ⟨K, hK⟩ := hQ.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn hc2.continuousOn
  have hbound : ∀ m p, p ∈ Q →
      ‖a m • 𝔈 (generalizedCKOrderPoly n k m P (fun t => t ^ m) p)‖ ≤ K * (|a m| * R ^ m) := by
    intro m p hp
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_generalizedCKOrderPoly_pow_le (k := k) (P := P) hn m p
    have hK' : ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ ≤ K := by
      simpa using hK p hp
    have hR' : |p.1| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖ ≤ R := by
      have := hR p hp
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have hpow : (|p.1| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖) ^ m ≤ R ^ m :=
      pow_le_pow_left₀ (by positivity) hR' m
    calc |a m| * ‖𝔈 (generalizedCKOrderPoly n k m P (fun t => t ^ m) p)‖
        ≤ |a m| * (K * R ^ m) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul hK' hpow (by positivity) ((norm_nonneg _).trans hK')))
          (abs_nonneg _)
      _ = K * (|a m| * R ^ m) := by ring
  have hT := tendstoUniformlyOn_tsum_nat ((ha R).mul_left K) hbound
  refine hT.congr (Eventually.of_forall fun N p _ => ?_) |>.congr_right fun p _ => ?_
  · simp [ckCoordinates, map_sum]
  · simp [ckCoordinates, generalizedCKOrderEntire]

/-- **`GCK_k[φ Pₖ]` is monogenic on `ℝ^{n+1}`** for `φ = ∑ₘ aₘ x₀ᵐ` entire, `n ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKOrderEntire (hn : 1 ≤ n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, Summable fun m => |a m| * R ^ m) :
    SmoothCKMonogenicOnNhd (generalizedCKOrderEntire n k P a) univ :=
  (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum hn isOpen_univ
    (fun m => (smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow hn hP m).const_smul
        isOpen_univ (a m))
    (tendstoLocallyUniformlyOn_generalizedCKOrderEntire hn ha)).1

/-- The right version, the reverse of `GCK_k[φ Pₖ]`: the source's `ψ = T_k⁻¹(φ)`. -/
def generalizedCKOrderEntireRight (n k : ℕ) (P : CliffordPolynomial n) (a : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.reverse (generalizedCKOrderEntire n k P a p)

/-- **`ψ = T_k⁻¹(φ)` is right monogenic on `ℝ^{n+1}`** for `φ` entire, `n ≥ 1`. -/
theorem smoothCKRightDirac_generalizedCKOrderEntireRight (hn : 1 ≤ n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, Summable fun m => |a m| * R ^ m) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (generalizedCKOrderEntireRight n k P a) p = 0 := by
  have hmon := smoothCKMonogenicOnNhd_generalizedCKOrderEntire hn hP ha
  obtain ⟨t, x⟩ := p
  have hs : ContDiffAt ℝ ∞ (ckCoordinates (generalizedCKOrderEntire n k P a)) (t, x) :=
    (hmon (t, x) trivial).1
  have hd0 : DifferentiableAt ℝ
      (cliffordCoordinates fun y => generalizedCKOrderEntire n k P a (t, y)) x :=
    (hs.differentiableAt (by simp)).comp x
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hd : DifferentiableAt ℝ
      (cliffordCoordinates fun y => generalizedCKOrderEntireRight n k P a ((t, x).1, y))
          (t, x).2 := by
    have hc : (cliffordCoordinates fun y => generalizedCKOrderEntireRight n k P a ((t, x).1, y)) =
        cliffordCoordinates (smoothReverse fun y => generalizedCKOrderEntire n k P a (t, y)) := rfl
    rw [hc, cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv n).differentiableAt.comp _ hd0
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hd]
  have hrev : (fun q => CliffordAlgebra.reverse (generalizedCKOrderEntireRight n k P a q)) =
      generalizedCKOrderEntire n k P a := by
    funext q; simp [generalizedCKOrderEntireRight]
  rw [hrev, (hmon (t, x) trivial).2, map_zero]

end CliffordAnalysis
