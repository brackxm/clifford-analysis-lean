/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKAxisSeries
public import CliffordAnalysis.Spherical.HermiteNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Bessel closed form of the generalized CK extension

[DDG23, Theorem 2.10, (2.8), p. 7]. The source writes the generalized CK extension of a
real-analytic `f₀` as

`GCK[f₀](x₀, x) = Γ(m/2) (|x|∂₀/2)^{−m/2} [(|x|∂₀/2) J_{m/2−1}(|x|∂₀) + (x∂₀/2) J_{m/2}(|x|∂₀)] f₀`,

`J_ν` the Bessel function of the first kind, and the library's `m` is `n`. Mathlib has no Bessel
functions, so this file defines

`J_ν(z) = ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k+ν}`   (`besselJ`, for `z > 0`),

and reads (2.8) as the source's functional calculus in `∂₀`: the two functions of `z`
in the bracket, divided by `(z/2)^{m/2}`, are even entire functions,

`Γ(n/2) (z/2)^{−n/2} (z/2) J_{n/2−1}(z) = ∑ₖ (−1)ᵏ z^{2k}/P(2k)`
  (`generalizedCKBesselEven_eq_tsum`),
  `Γ(n/2) (z/2)^{−n/2} J_{n/2}(z)/2 = ∑ₖ (−1)ᵏ z^{2k}/P(2k + 1)`
    (`generalizedCKBesselOdd_eq_tsum`),

`P(j) = κ(1) ⋯ κ(j)` (`appellDenominator`), from `4ᵏ k! Γ(k + n/2) = Γ(n/2) P(2k)`
(`four_pow_mul_factorial_mul_Gamma`), and the operators of (2.8) are these series with
`z = |x|∂₀` (`generalizedCKBesselEvenOp`, `generalizedCKBesselOddOp`), the second applied to `∂₀ f₀`
and multiplied by `x` on the left. **The closed form** is then

`GCK[f₀](x₀, x) = Γ(n/2)(|x|∂₀/2)^{−n/2}(|x|∂₀/2)J_{n/2−1}(|x|∂₀) f₀
  + x Γ(n/2)(|x|∂₀/2)^{−n/2} J_{n/2}(|x|∂₀)/2 ∂₀f₀`

(`tsum_generalizedCK_eq_bessel`): the series `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` of
`CKSmooth/GeneralizedCKAxisSeries.lean` split by the parity of `j`, with `x²ᵏ = (−|x|²)ᵏ`. For a
real-analytic `f₀` near a set `Ω₁` of the axis, the extension is monogenic and given by (2.8) on one
open neighbourhood of `Ω₁ × {0}` (`generalizedCKAnalytic_eq_bessel`). For `f₀(x₀) = e^{s x₀} v`,
`s > 0`, the operator `∂₀` acts as `s` and (2.8) holds literally, with the Bessel functions
evaluated at `z = |x| s` (`generalizedCKAnalytic_exp_eq_bessel`).

The source's formula is formal at `x = 0`, where `(|x|∂₀/2)^{−m/2}` is undefined; here only the
power series of the two bracketed functions enter the operators, and the Bessel functions are
evaluated at `z > 0` only. The functional calculus itself (for which `f₀` the operator series
converge) is not developed beyond the extension: summability is that of the series of
`CKSmooth/GeneralizedCKAxisSeries.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The Bessel function of the first kind -/

/-- **The Bessel function of the first kind** [DDG23, Theorem 2.10, p. 7], by its series:
`J_ν(z) = ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k+ν}`, meant for `z > 0`. -/
def besselJ (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / (k.factorial * Gamma (k + ν + 1)) * (z / 2) ^ (((2 * k : ℕ) : ℝ) + ν)

/-- `J_ν(z) = (z/2)^ν ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k}` for `z > 0`. -/
theorem besselJ_eq_rpow_mul_tsum {ν z : ℝ} (hz : 0 < z) :
    besselJ ν z = (z / 2) ^ ν *
      ∑' k : ℕ, (-1) ^ k / (k.factorial * Gamma (k + ν + 1)) * (z / 2) ^ (2 * k) := by
  rw [besselJ, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [rpow_add (by positivity), rpow_natCast]
  ring

/-! ## `P(2k)` and `P(2k + 1)` through the Gamma function -/

/-- `P(2k + 1) = P(2k) (2k + n)`. -/
theorem appellDenominator_two_mul_add_one (k : ℕ) :
    appellDenominator n (2 * k + 1) = appellDenominator n (2 * k) * (2 * k + n) := by
  rw [appellDenominator, Finset.prod_range_succ, ← appellDenominator,
    positionPowerDiracConstant_two_mul_add_one]
  ring

/-- `P(2k + 2) = P(2k) (2k + n) (2k + 2)`. -/
theorem appellDenominator_two_mul_add_two (k : ℕ) :
    appellDenominator n (2 * (k + 1)) =
      appellDenominator n (2 * k) * (2 * k + n) * (2 * k + 2) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, appellDenominator, Finset.prod_range_succ,
    ← appellDenominator, appellDenominator_two_mul_add_one, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
    positionPowerDiracConstant_two_mul_add_two]

/-- **`4ᵏ k! Γ(k + n/2) = Γ(n/2) P(2k)`**, `n ≥ 1`: the even coefficients of the Bessel series
are those of the generalized CK extension. -/
theorem four_pow_mul_factorial_mul_Gamma (hn : n ≠ 0) (k : ℕ) :
    4 ^ k * k.factorial * Gamma (k + n / 2) = Gamma (n / 2) * appellDenominator n (2 * k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  induction k with
  | zero => simp [appellDenominator]
  | succ k ih =>
    have hG : Gamma (((k + 1 : ℕ) : ℝ) + n / 2) = (k + n / 2) * Gamma (k + n / 2) := by
      rw [← Gamma_add_one (by positivity)]
      congr 1
      push_cast
      ring
    rw [hG, appellDenominator_two_mul_add_two, Nat.factorial_succ]
    push_cast
    linear_combination (4 * ((k : ℝ) + 1) * (k + n / 2)) * ih

/-- **`2 · 4ᵏ k! Γ(k + n/2 + 1) = Γ(n/2) P(2k + 1)`**, `n ≥ 1`: the odd coefficients. -/
theorem two_mul_four_pow_mul_factorial_mul_Gamma (hn : n ≠ 0) (k : ℕ) :
    2 * 4 ^ k * k.factorial * Gamma (k + n / 2 + 1) =
      Gamma (n / 2) * appellDenominator n (2 * k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Gamma_add_one (by positivity), appellDenominator_two_mul_add_one]
  linear_combination (2 * ((k : ℝ) + n / 2)) * four_pow_mul_factorial_mul_Gamma hn k

/-! ## The two functions of (2.8) -/

/-- The coefficient `(−1)ᵏ/P(2k)` of `z^{2k}` in `Γ(n/2) (z/2)^{−n/2} (z/2) J_{n/2−1}(z)`. -/
def generalizedCKEvenCoeff (n k : ℕ) : ℝ :=
  (-1) ^ k / appellDenominator n (2 * k)

/-- The coefficient `(−1)ᵏ/P(2k + 1)` of `z^{2k}` in `Γ(n/2) (z/2)^{−n/2} J_{n/2}(z)/2`. -/
def generalizedCKOddCoeff (n k : ℕ) : ℝ :=
  (-1) ^ k / appellDenominator n (2 * k + 1)

/-- The first function of the bracket of (2.8) [DDG23, (2.8), p. 7]:
`Γ(n/2) (z/2)^{−n/2} (z/2) J_{n/2−1}(z)`. -/
def generalizedCKBesselEven (n : ℕ) (z : ℝ) : ℝ :=
  Gamma (n / 2) * (z / 2) ^ (-((n : ℝ) / 2)) * (z / 2 * besselJ ((n : ℝ) / 2 - 1) z)

/-- The second function of the bracket of (2.8) [DDG23, (2.8), p. 7], without its factor `x∂₀`:
`Γ(n/2) (z/2)^{−n/2} J_{n/2}(z)/2`. -/
def generalizedCKBesselOdd (n : ℕ) (z : ℝ) : ℝ :=
  Gamma (n / 2) * (z / 2) ^ (-((n : ℝ) / 2)) * (besselJ ((n : ℝ) / 2) z / 2)

/-- **The first Bessel function of (2.8) is an even power series** [DDG23, (2.8), p. 7],
`n ≥ 1`, `z > 0`: `Γ(n/2) (z/2)^{−n/2} (z/2) J_{n/2−1}(z) = ∑ₖ (−1)ᵏ z^{2k}/P(2k)`. -/
theorem generalizedCKBesselEven_eq_tsum (hn : n ≠ 0) {z : ℝ} (hz : 0 < z) :
    generalizedCKBesselEven n z = ∑' k, generalizedCKEvenCoeff n k * z ^ (2 * k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hw : 0 < z / 2 := by positivity
  rw [generalizedCKBesselEven, besselJ_eq_rpow_mul_tsum hz, rpow_neg hw.le, rpow_sub_one hw.ne']
  have hp : 0 < (z / 2) ^ ((n : ℝ) / 2) := rpow_pos_of_pos hw _
  rw [show ∀ S : ℝ, Gamma (n / 2) * ((z / 2) ^ ((n : ℝ) / 2))⁻¹ *
      (z / 2 * ((z / 2) ^ ((n : ℝ) / 2) / (z / 2) * S)) = Gamma (n / 2) * S from fun S => by
    field_simp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hP := appellDenominator_ne_zero hn (2 * k)
  have hG : 0 < Gamma (k + n / 2) := Gamma_pos_of_pos (by positivity)
  have h := four_pow_mul_factorial_mul_Gamma hn k
  rw [generalizedCKEvenCoeff, show (k : ℝ) + ((n : ℝ) / 2 - 1) + 1 = k + n / 2 by ring, div_pow,
      pow_mul,
    pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
  generalize Gamma (k + n / 2) = G at h hG ⊢
  generalize Gamma (n / 2) = G' at h ⊢
  field_simp
  linear_combination -h

/-- **The second Bessel function of (2.8) is an even power series** [DDG23, (2.8), p. 7],
`n ≥ 1`, `z > 0`: `Γ(n/2) (z/2)^{−n/2} J_{n/2}(z)/2 = ∑ₖ (−1)ᵏ z^{2k}/P(2k + 1)`. -/
theorem generalizedCKBesselOdd_eq_tsum (hn : n ≠ 0) {z : ℝ} (hz : 0 < z) :
    generalizedCKBesselOdd n z = ∑' k, generalizedCKOddCoeff n k * z ^ (2 * k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hw : 0 < z / 2 := by positivity
  rw [generalizedCKBesselOdd, besselJ_eq_rpow_mul_tsum hz, rpow_neg hw.le]
  have hp : 0 < (z / 2) ^ ((n : ℝ) / 2) := rpow_pos_of_pos hw _
  rw [show ∀ S : ℝ, Gamma (n / 2) * ((z / 2) ^ ((n : ℝ) / 2))⁻¹ *
      ((z / 2) ^ ((n : ℝ) / 2) * S / 2) = Gamma (n / 2) / 2 * S from fun S => by
    field_simp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hP := appellDenominator_ne_zero hn (2 * k + 1)
  have hG : 0 < Gamma (k + n / 2 + 1) := Gamma_pos_of_pos (by positivity)
  have h := two_mul_four_pow_mul_factorial_mul_Gamma hn k
  rw [generalizedCKOddCoeff, div_pow, pow_mul, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
  generalize Gamma (k + n / 2 + 1) = G at h hG ⊢
  generalize Gamma (n / 2) = G' at h ⊢
  field_simp
  linear_combination -h

/-- `|(−1)ᵏ z^{2k}/P k| ≤ |z|^{2k}/(2k)!` for `P k ≥ (2k)!`. -/
private theorem summable_neg_one_pow_div_mul {P : ℕ → ℝ}
    (hP : ∀ k, ((2 * k).factorial : ℝ) ≤ P k) (z : ℝ) :
    Summable fun k => (-1) ^ k / P k * z ^ (2 * k) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial |z|).comp_injective (mul_right_injective₀ two_ne_zero))
    fun k => ?_
  have hf : (0 : ℝ) < (2 * k).factorial := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (hf.trans_le (hP k)), abs_pow, Function.comp_apply, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) hf (hP k)

/-- `|(−1)ᵏ z^{2k}/P(2k)| ≤ |z|^{2k}/(2k)!`: the series converge for every `z`. -/
theorem summable_generalizedCKEvenCoeff_mul (hn : n ≠ 0) (z : ℝ) :
    Summable fun k => generalizedCKEvenCoeff n k * z ^ (2 * k) :=
  summable_neg_one_pow_div_mul (fun k => factorial_le_appellDenominator hn (2 * k)) z

/-- `|(−1)ᵏ z^{2k}/P(2k + 1)| ≤ |z|^{2k}/(2k)!`. -/
theorem summable_generalizedCKOddCoeff_mul (hn : n ≠ 0) (z : ℝ) :
    Summable fun k => generalizedCKOddCoeff n k * z ^ (2 * k) :=
  summable_neg_one_pow_div_mul (fun k => (Nat.cast_le.2 (Nat.factorial_le (by omega))).trans
    (factorial_le_appellDenominator hn (2 * k + 1))) z

/-! ## The operators of (2.8) -/

/-- `Γ(n/2) (r∂₀/2)^{−n/2} (r∂₀/2) J_{n/2−1}(r∂₀) g` [DDG23, (2.8), p. 7], by the power series of
`generalizedCKBesselEven` (`generalizedCKBesselEven_eq_tsum`): `∑ₖ (−1)ᵏ r^{2k} g⁽²ᵏ⁾(t)/P(2k)`. -/
def generalizedCKBesselEvenOp (n : ℕ) (r : ℝ) (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑' k, (generalizedCKEvenCoeff n k * r ^ (2 * k)) • iteratedDeriv (2 * k) g t

/-- `Γ(n/2) (r∂₀/2)^{−n/2} J_{n/2}(r∂₀)/2 g` [DDG23, (2.8), p. 7], by the power series of
`generalizedCKBesselOdd` (`generalizedCKBesselOdd_eq_tsum`): `∑ₖ (−1)ᵏ r^{2k} g⁽²ᵏ⁾(t)/P(2k + 1)`.
-/
def generalizedCKBesselOddOp (n : ℕ) (r : ℝ) (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑' k, (generalizedCKOddCoeff n k * r ^ (2 * k)) • iteratedDeriv (2 * k) g t

/-- The term `xʲ g⁽ʲ⁾(t)/P(j)` of the generalized CK extension, in coordinates. -/
def generalizedCKAxisTerm (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) (x : EuclideanPoint n)
    (j : ℕ) :
    EuclideanCliffordCoordinates n :=
  𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ j *
    (𝔈).symm ((appellDenominator n j)⁻¹ • iteratedDeriv j g t))

/-- Left multiplication by `x`, in coordinates. -/
def coordMulι (x : EuclideanPoint n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) x) ∘ₗ
      (𝔈).symm.toLinearMap)

/-- `coordMulι x w = x w`. -/
theorem coordMulι_apply (x : EuclideanPoint n) (w : EuclideanCliffordCoordinates n) :
    coordMulι x w = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm w) := rfl

/-- `x (x w) = −|x|² w`. -/
theorem coordMulι_coordMulι (x : EuclideanPoint n) (w : EuclideanCliffordCoordinates n) :
    coordMulι x (coordMulι x w) = -(euclideanNorm x ^ 2) • w := by
  have h := ι_pow_even x 1
  rw [mul_one, pow_one, pow_two] at h
  rw [coordMulι_apply, coordMulι_apply, LinearEquiv.symm_apply_apply, ← mul_assoc, h,
    smul_mul_assoc, one_mul, map_smul, LinearEquiv.apply_symm_apply, sq_euclideanNorm]

/-- `|x|² = euclideanSqNorm x`. -/
theorem sq_euclideanNorm_eq_euclideanSqNorm (x : EuclideanPoint n) :
    euclideanNorm x ^ 2 = euclideanSqNorm x :=
  sq_euclideanNorm x

/-- The even terms: `x²ᵏ g⁽²ᵏ⁾/P(2k) = (−1)ᵏ |x|^{2k} g⁽²ᵏ⁾/P(2k)`. -/
theorem generalizedCKAxisTerm_two_mul (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) (k : ℕ) :
    generalizedCKAxisTerm g t x (2 * k) =
      (generalizedCKEvenCoeff n k * euclideanNorm x ^ (2 * k)) • iteratedDeriv (2 * k) g t := by
  rw [generalizedCKAxisTerm, ι_pow_even, smul_mul_assoc, one_mul, map_smul,
      LinearEquiv.apply_symm_apply,
    smul_smul, generalizedCKEvenCoeff, ← sq_euclideanNorm_eq_euclideanSqNorm, pow_mul]
  congr 1
  rw [neg_pow]
  ring

/-- The odd terms: `x²ᵏ⁺¹ g⁽²ᵏ⁺¹⁾/P(2k + 1) = x ((−1)ᵏ |x|^{2k} (∂₀g)⁽²ᵏ⁾/P(2k + 1))`. -/
theorem generalizedCKAxisTerm_two_mul_add_one (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) (k : ℕ) :
    generalizedCKAxisTerm g t x (2 * k + 1) = coordMulι x
      ((generalizedCKOddCoeff n k * euclideanNorm x ^ (2 * k)) •
          iteratedDeriv (2 * k) (deriv g) t) := by
  rw [generalizedCKAxisTerm, ι_pow_odd, smul_mul_assoc, map_smul, ← coordMulι_apply, ← map_smul,
    smul_smul, iteratedDeriv_succ', generalizedCKOddCoeff, ← sq_euclideanNorm_eq_euclideanSqNorm,
        pow_mul]
  congr 2
  rw [neg_pow]
  ring

/-- **The Bessel closed form (2.8) of the generalized CK extension** [DDG23, Theorem 2.10, (2.8),
p. 7], at one point: whenever `∑ⱼ xʲ g⁽ʲ⁾(t)/P(j)` converges,
`∑ⱼ xʲ g⁽ʲ⁾(t)/P(j) = Γ(n/2)(|x|∂₀/2)^{−n/2}(|x|∂₀/2)J_{n/2−1}(|x|∂₀) g
  + x Γ(n/2)(|x|∂₀/2)^{−n/2} J_{n/2}(|x|∂₀)/2 ∂₀g`, at `t`, in coordinates. -/
theorem tsum_generalizedCK_eq_bessel (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) (hs : Summable (generalizedCKAxisTerm g t x)) :
    ∑' j, generalizedCKAxisTerm g t x j = generalizedCKBesselEvenOp n (euclideanNorm x) g t +
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        (𝔈).symm (generalizedCKBesselOddOp n (euclideanNorm x) (deriv g) t)) := by
  have he := hs.comp_injective (mul_right_injective₀ (two_ne_zero (α := ℕ)))
  have ho := hs.comp_injective (Nat.succ_injective.comp (mul_right_injective₀ two_ne_zero))
  have hy : Summable fun k => (generalizedCKOddCoeff n k * euclideanNorm x ^ (2 * k)) •
      iteratedDeriv (2 * k) (deriv g) t := by
    by_cases hr : euclideanNorm x = 0
    · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp [hr, zero_pow (show 2 * k ≠ 0 by simpa using hk)]
    · have h1 : Summable fun k => coordMulι x ((generalizedCKOddCoeff n k * euclideanNorm x ^
        (2 * k)) •
          iteratedDeriv (2 * k) (deriv g) t) :=
        ho.congr fun k => generalizedCKAxisTerm_two_mul_add_one g t x k
      refine (((coordMulι x).summable h1).const_smul (-(euclideanNorm x ^ 2)⁻¹)).congr
        fun k => ?_
      rw [coordMulι_coordMulι, smul_smul,
        show -(euclideanNorm x ^ 2)⁻¹ * -(euclideanNorm x ^ 2) = 1 by field_simp, one_smul]
  rw [← tsum_even_add_odd he ho, generalizedCKBesselOddOp, ← coordMulι_apply,
      (coordMulι x).map_tsum hy]
  congr 1
  · exact tsum_congr fun k => generalizedCKAxisTerm_two_mul g t x k
  · exact tsum_congr fun k => generalizedCKAxisTerm_two_mul_add_one g t x k

/-! ## Real-analytic data -/

/-- The terms `xʲ f₀⁽ʲ⁾(x₀)/P(j)` are summable on `|x₀ − t₀| + |x| < R` for
`f₀ = ∑ₖ (x₀ − t₀)ᵏ cₖ`, `n ≥ 1`. -/
theorem summable_generalizedCKAxisTerm (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    Summable (generalizedCKAxisTerm (fun t => ∑' k, (t - t₀) ^ k • 𝔈 (c k)) p.1 p.2) := by
  obtain ⟨hgs, -⟩ := summable_generalizedCKDouble_and_eq hn t₀ hc hp
  set u := p.1 - t₀
  set g := generalizedCKDouble t₀ c p
  have hinner : ∀ b, Summable fun a =>
      (((a + b).descFactorial b : ℝ) * u ^ a) • 𝔈 (c (a + b)) := by
    intro b
    obtain ⟨r, hur, hrR⟩ := exists_between (by linarith [euclideanNorm_nonneg p.2] : |u| < R)
    have hr : 0 < r := (abs_nonneg u).trans_lt hur
    refine Summable.of_norm_bounded (summable_shift_pow_mul hr hrR hc b b) fun a => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have h1 : ((a + b).descFactorial b : ℝ) ≤ ((a + b + b : ℕ) : ℝ) ^ b := by
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    calc ((a + b).descFactorial b : ℝ) * |u| ^ a * ‖𝔈 (c (a + b))‖
        ≤ ((a + b + b : ℕ) : ℝ) ^ b * r ^ a * ‖𝔈 (c (a + b))‖ := by
          gcongr
      _ = _ := by ring
  set L : ℕ → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n := fun b =>
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
      LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ b) ∘ₗ
        (𝔈).symm.toLinearMap)
  have hL : ∀ b w, L b w =
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ b * (𝔈).symm w) := fun b w => rfl
  have hrow : ∀ b, ∑' a, g (a, b) = generalizedCKAxisTerm (fun t => ∑' k, (t - t₀) ^ k • 𝔈 (c k))
      p.1 p.2 b := by
    intro b
    rw [generalizedCKAxisTerm, iteratedDeriv_powSeries hc b
      (lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp), ← hL, map_smul,
      powDerivSeries, (L b).map_tsum (hinner b), ← tsum_const_smul'']
    refine tsum_congr fun a => ?_
    simp only [g, generalizedCKDouble, map_smul, hL, LinearEquiv.symm_apply_apply, mul_smul_comm,
        smul_smul,
      appellCoeff_add hn]
    congr 1
    ring
  exact (hgs.prod_symm.prod).congr fun b => hrow b

/-- **The generalized CK extension of a real-analytic function in Bessel form** [DDG23,
Theorem 2.10, (2.8), p. 7], `n ≥ 1`: for `f₀` real-analytic near every point of `Ω₁ ⊆ ℝ`, there is
an open `U ⊆ ℝ^{n+1}` containing `Ω₁ × {0}` on which `GCK[f₀] = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` is
monogenic and equal to
`Γ(n/2)(|x|∂₀/2)^{−n/2}[(|x|∂₀/2)J_{n/2−1}(|x|∂₀) + (x∂₀/2)J_{n/2}(|x|∂₀)] f₀(x₀)`, read as
`generalizedCKBesselEvenOp` on `f₀` plus `x` times `generalizedCKBesselOddOp` on `∂₀f₀`, in
coordinates. -/
theorem generalizedCKAnalytic_eq_bessel (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {Ω₁ : Set ℝ} (hf : AnalyticOnNhd ℝ f₀ Ω₁) :
    ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ t ∈ Ω₁, ((t, 0) : ℝ × EuclideanPoint n) ∈ U) ∧
      SmoothCKMonogenicOnNhd (generalizedCKAnalytic f₀) U ∧ ∀ p ∈ U,
        𝔈 (generalizedCKAnalytic f₀ p) = generalizedCKBesselEvenOp n (euclideanNorm p.2) f₀ p.1 +
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
            (𝔈).symm (generalizedCKBesselOddOp n (euclideanNorm p.2) (deriv f₀) p.1)) := by
  obtain ⟨U, hU, hUax, hmono⟩ := smoothCKMonogenicOnNhd_generalizedCKAnalytic hn hf
  choose! R hR c hc hfc using fun t ht => exists_powSeries_of_analyticAt (hf t ht)
  set D : ℝ → Set (ℝ × EuclideanPoint n) := fun t => {p | |p.1 - t| + euclideanNorm p.2 < R t}
  have hDo : ∀ t, IsOpen (D t) := fun t =>
    isOpen_lt ((continuous_fst.sub continuous_const).abs.add
      (continuous_euclideanNorm.comp continuous_snd)) continuous_const
  refine ⟨U ∩ ⋃ t ∈ Ω₁, D t, hU.inter (isOpen_biUnion fun t _ => hDo t), fun t ht =>
    ⟨hUax t ht, Set.mem_biUnion ht (by simp [D, hR t ht, euclideanNorm, euclideanNormSq])⟩,
    fun p hp => hmono p hp.1, fun p hp => ?_⟩
  obtain ⟨t, ht, hpt⟩ := Set.mem_iUnion₂.1 hp.2
  -- the derivatives of `f₀` at `p.1` are those of its power series at `t`
  have hp1 : |p.1 - t| < R t :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpt
  have hI : IsOpen {s : ℝ | |s - t| < R t} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : (fun s => ∑' k, (s - t) ^ k • 𝔈 (c t k)) =ᶠ[𝓝 p.1] f₀ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hfc t ht s hs).symm
  have hterm : generalizedCKAxisTerm (fun s => ∑' k, (s - t) ^ k • 𝔈 (c t k)) p.1 p.2 =
      generalizedCKAxisTerm f₀ p.1 p.2 := by
    funext j
    rw [generalizedCKAxisTerm, generalizedCKAxisTerm, iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_eq_iteratedFDeriv, ((hev.iteratedFDeriv ℝ j).eq_of_nhds)]
  have hs := summable_generalizedCKAxisTerm hn t (hc t ht) hpt
  rw [hterm] at hs
  rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply]
  exact tsum_generalizedCK_eq_bessel f₀ p.1 p.2 hs

/-! ## Exponentials: `∂₀` acts as a number -/

/-- **(2.8) for `f₀(x₀) = e^{s x₀} v`** [DDG23, Theorem 2.10, (2.8), p. 7], `n ≥ 1`, `s > 0`,
`|x| > 0`: with `z = |x| s`,
`GCK[f₀](x₀, x) = e^{s x₀} Γ(n/2)(z/2)^{−n/2}[(z/2)J_{n/2−1}(z) + (x s/2)J_{n/2}(z)] v`,
the Bessel functions evaluated at `z`, in coordinates. -/
theorem generalizedCKAnalytic_exp_eq_bessel (hn : n ≠ 0) {s : ℝ} (hs : 0 < s)
    (v : EuclideanCliffordCoordinates n) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (generalizedCKAnalytic (fun u => exp (s * u) • v) (t, x)) = exp (s * t) •
      (generalizedCKBesselEven n (euclideanNorm x * s) • v +
        (s * generalizedCKBesselOdd n (euclideanNorm x * s)) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm v)) := by
  set g : ℝ → EuclideanCliffordCoordinates n := fun u => exp (s * u) • v
  have hD : ∀ j, iteratedDeriv j g t = (s ^ j * exp (s * t)) • v := fun j => by
    rw [show g = fun u => exp (s * u) • v from rfl, iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ j (fun u => exp (s * u)) t) v]
    simp
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  have hsum : Summable (generalizedCKAxisTerm g t x) := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial
      (euclideanNorm x * s)).mul_left (K * exp (s * t) * ‖v‖)) fun j => ?_
    have hP := factorial_le_appellDenominator hn j
    have hf : (0 : ℝ) < j.factorial := by positivity
    rw [generalizedCKAxisTerm]
    refine (norm_ι_pow_mul_le hK hKx x _ j).trans ?_
    rw [LinearEquiv.apply_symm_apply, hD, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hf.trans_le hP).le) (by positivity))]
    have hK0 : 0 ≤ K := by linarith
    calc K * euclideanNorm x ^ j * ((appellDenominator n j)⁻¹ * (s ^ j * exp (s * t)) * ‖v‖)
        ≤ K * euclideanNorm x ^ j * (((j.factorial : ℝ))⁻¹ * (s ^ j * exp (s * t)) * ‖v‖) := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have h := tsum_generalizedCK_eq_bessel g t x hsum
  have hrs : 0 < euclideanNorm x * s := mul_pos hx hs
  have hE : ∑' k, (generalizedCKEvenCoeff n k * euclideanNorm x ^ (2 * k)) •
      iteratedDeriv (2 * k) g t =
      (exp (s * t) * generalizedCKBesselEven n (euclideanNorm x * s)) • v := by
    rw [generalizedCKBesselEven_eq_tsum hn hrs, ← tsum_mul_left,
      ← ((summable_generalizedCKEvenCoeff_mul hn (euclideanNorm x * s)).mul_left
        (exp (s * t))).tsum_smul_const]
    refine tsum_congr fun k => ?_
    rw [hD, smul_smul, mul_pow]
    congr 1
    ring
  have hO : ∑' k, (generalizedCKOddCoeff n k * euclideanNorm x ^ (2 * k)) •
      iteratedDeriv (2 * k) (deriv g) t =
      (exp (s * t) * (s * generalizedCKBesselOdd n (euclideanNorm x * s))) • v := by
    rw [generalizedCKBesselOdd_eq_tsum hn hrs, ← tsum_mul_left, ← tsum_mul_left,
      ← (((summable_generalizedCKOddCoeff_mul hn (euclideanNorm x * s)).mul_left s).mul_left
        (exp (s * t))).tsum_smul_const]
    refine tsum_congr fun k => ?_
    rw [← iteratedDeriv_succ', hD, smul_smul, mul_pow]
    congr 1
    ring
  rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply]
  show ∑' j, generalizedCKAxisTerm g t x j = _
  rw [h, generalizedCKBesselEvenOp, generalizedCKBesselOddOp, hE, hO, ← coordMulι_apply,
      ← coordMulι_apply,
    map_smul, smul_add, smul_smul, smul_smul]

end CliffordAnalysis
