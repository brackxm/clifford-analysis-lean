/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import CliffordAnalysis.Harmonic.CauchyBall
public import CliffordAnalysis.Harmonic.OuterExpansion
public import CliffordAnalysis.FunctionTheory.OuterBasis

/-!
# Multiple Taylor series of monogenic functions

For `f` monogenic on a neighbourhood of the ball `|y| < R` in `ℝ^{n+1}`, `n + 1 ≥ 2`, the Taylor series of `f` at `0`,
read as a multiple power series `∑_α x^α a_α` in the real variables, converges absolutely on the ball of radius
`(√2 − 1) R` [BDS82, 11.5.3 (iii), pp. 83–84]; grouped by degree it is the Taylor series of
`Harmonic/MonogenicTaylor.lean`, `∑_{|α| = k} x^α a_α = D^k f(0)(x, …, x)/k!`, which converges on the whole ball.

* `hasSum_choose_mul_pow`, `summable_abs_choose_mul_pow` — the binomial series `(1 + z)^a = ∑ⱼ C(a, j) zʲ` for real
  exponents, absolutely for `|z| < 1`.
* `hasSum_kerCoef_mul_monomialPow` — **the Cauchy kernel as a multiple power series** [BDS82, (11.7′)]:
  `(yₗ − xₗ) |y − x|^{−N} = ∑_ι c_ι(y) x^{α(ι)}`, the absolute values summing to
  `(|yₗ| + |xₗ|) r^{−N} ∑ⱼ |C(−N/2, j)| ρʲ`, `ρ = ∑ᵢ (2|yᵢ||xᵢ| + xᵢ²)/r² < 1`, `|y| = r`.
* `hasSum_ballFluxMul_fundamentalSolution`, `hasSum_monomialPow_smul_cauchyMultiCoeff` — **the Cauchy integral as a
  multiple power series** [BDS82, (11.13′)], for `|x| < (√2 − 1) r`, collected by multi-index.
* `hasSum_smul_tsum_fiber` — regrouping an absolutely convergent series by a degree.
* `multiDegreePart_cauchyMultiCoeff` — the degree-`k` part is the `k`-th Taylor term;
  `eq_of_multiDegreePart_eq` — the coefficients of a homogeneous polynomial function are unique.
* `exists_hasSum_monomialPow_smul` — **multiple Taylor series** [BDS82, 11.5.3 (iii)].
* `hasSum_kerCoef_smul_laurentMoment`, `eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul` — **the multiple Laurent series** [BDS82, 12.2.3]: in the annulus
  `R₁ ≤ |y| ≤ R₂`, for `(√2 + 1) R₁ < |x| < (√2 − 1) R₂`, `f(x) = ∑_α x^α a_α + ∑_p W_p(x) μ_p`, the second the kernel
  expanded in the variable of the inner sphere, its coefficients `W_p(x)` the kernel coefficients at `x`.

## The argument

As [BDS82, 11.5.3 (iii)]: `|y − x|^{−N} = r^{−N} (1 + z)^{−N/2}`, `z = (|x|² − 2⟨x, y⟩)/r²`, is a binomial series
in `z`, and `zʲ` a sum over words of `j` letters `−2yᵢxᵢ/r²` and `xᵢ²/r²`. Each word is a monomial, and the absolute
values of the words of length `j` sum to `ρʲ` exactly; by Cauchy–Schwarz `ρ ≤ 2s + s²`, `s = |x|/r`, which is `< 1`
for `s < √2 − 1`. The expansion is integrated against the Cauchy integral formula on the sphere `|y| = r`
(`Harmonic/CauchyBall.lean`), the sum and the integral exchanged by the bound uniform on the sphere, and the terms
collected by multi-index. Grouping by degree and comparing with the Taylor series along rays
(`eq_of_hasSum_pow_smul`) identifies the degree-`k` part, which fixes the coefficients independently of `r`.

The outer part of the Laurent series is the same expansion with the roles of `x` and `y` exchanged, for `|y| = R₁`
small against `|x|`.

The source also remarks that this ball is smaller than the domain of convergence of the series of spherical monogenics;
that comparison is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

namespace CliffordAnalysis

variable {N : ℕ}

/-! ## Monomials and words -/

/-- The monomial `x^α = ∏ᵢ xᵢ^{αᵢ}`. -/
def monomialPow (α : Fin N → ℕ) (x : EuclideanPoint N) : ℝ := ∏ i, x i ^ α i

/-- `x^{α+β} = x^α x^β`. -/
theorem monomialPow_add (α β : Fin N → ℕ) (x : EuclideanPoint N) :
    monomialPow (α + β) x = monomialPow α x * monomialPow β x := by
  simp only [monomialPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- `x⁰ = 1`. -/
theorem monomialPow_zero (x : EuclideanPoint N) : monomialPow 0 x = 1 := by
  simp [monomialPow]

/-- `x^{eₗ} = xₗ`. -/
theorem monomialPow_single (l : Fin N) (x : EuclideanPoint N) : monomialPow (Pi.single l 1) x = x l := by
  classical
  rw [monomialPow, Finset.prod_eq_single l (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- The exponent of a letter `(i, b)`: `xᵢ` for `b = false`, `xᵢ²` for `b = true`. -/
def letterExp (a : Fin N × Bool) : ℕ := if a.2 then 2 else 1

/-- The coefficient of a letter: `−2yᵢ/r²` for `(i, false)`, `1/r²` for `(i, true)`, so that the letters sum to
`(|x|² − 2⟨x, y⟩)/r²`. -/
def letterCoef (r : ℝ) (y : EuclideanPoint N) (a : Fin N × Bool) : ℝ :=
  if a.2 then (r ^ 2)⁻¹ else -2 * y a.1 / r ^ 2

/-- The multi-index of a word: the exponents of its letters, collected. -/
def wordDeg {j : ℕ} (s : Fin j → Fin N × Bool) : Fin N → ℕ :=
  fun i => ∑ m, if (s m).1 = i then letterExp (s m) else 0

/-- The letters of a word multiply to the monomial of its multi-index. -/
theorem prod_pow_letterExp {j : ℕ} (s : Fin j → Fin N × Bool) (x : EuclideanPoint N) :
    ∏ m, x (s m).1 ^ letterExp (s m) = monomialPow (wordDeg s) x := by
  classical
  have h : ∀ m, x (s m).1 ^ letterExp (s m) = ∏ i, x i ^ (if (s m).1 = i then letterExp (s m) else 0) := by
    intro m
    rw [Finset.prod_eq_single (s m).1 (fun i _ hi => by rw [ite_eq_right (Ne.symm hi), pow_zero]) (by simp)]
    simp
  simp only [h, monomialPow, wordDeg]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum _ _ _

/-- The letters sum to `(|x|² − 2⟨x, y⟩)/r²`. -/
theorem sum_letterCoef_mul (r : ℝ) (y x : EuclideanPoint N) :
    ∑ a : Fin N × Bool, letterCoef r y a * x a.1 ^ letterExp a =
      (euclideanNormSq x - 2 * ∑ i, x i * y i) / r ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, letterCoef, letterExp, ite_true, Bool.false_eq_true, ite_false, euclideanNormSq,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- The absolute values of the letters sum to `∑ᵢ (2|yᵢ||xᵢ| + xᵢ²)/r²`. -/
theorem sum_abs_letterCoef_mul (r : ℝ) (y x : EuclideanPoint N) :
    ∑ a : Fin N × Bool, |letterCoef r y a * x a.1 ^ letterExp a| =
      ∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, letterCoef, letterExp, ite_true, Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [abs_mul, abs_inv, abs_div, abs_pow, sq_abs, abs_neg, abs_two, pow_one]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp
    ring

/-! ## The binomial series -/

/-- **The binomial series** for real exponents: `(1 + z)^a = ∑ⱼ C(a, j) zʲ` for `|z| < 1`. -/
theorem hasSum_choose_mul_pow (a : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j => Ring.choose a j * z ^ j) ((1 + z) ^ a) := by
  have hmem : (z : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe,
      coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one]
    exact hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))).hasSum hmem
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, zero_add, smul_eq_mul] at h
  rw [← Complex.hasSum_ofReal]
  have h1 : 0 ≤ 1 + z := by linarith [(abs_lt.1 hz).1]
  convert h using 1
  · funext j
    push_cast [Complex.ofReal_choose]
    rfl
  · rw [Complex.ofReal_cpow h1]
    push_cast
    rfl

/-- The binomial coefficients are absolutely summable against `ρʲ`, `0 ≤ ρ < 1`. -/
theorem summable_abs_choose_mul_pow (a : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun j => |Ring.choose a j| * ρ ^ j := by
  lift ρ to ℝ≥0 using hρ0
  have hr : (ρ : ℝ≥0∞) < (binomialSeries ℝ a).radius := by
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
    exact hρ1
  have h := (binomialSeries ℝ a).summable_norm_mul_pow hr
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_norm] using h

/-! ## The Cauchy kernel as a multiple power series -/

/-- The terms of the expansion of `(yₗ − xₗ) |y − x|^{−N}`: a choice of `yₗ` or `−xₗ`, and a word in the letters. -/
abbrev KerIndex (N : ℕ) := Bool × Σ j : ℕ, (Fin j → Fin N × Bool)

/-- The multi-index of a term. -/
def kerDeg (l : Fin N) (ι : KerIndex N) : Fin N → ℕ :=
  wordDeg ι.2.2 + if ι.1 then Pi.single l 1 else 0

/-- The coefficient of a term: `(−1 or yₗ) r^{−N} C(−N/2, j) ∏ (letter coefficients)`. -/
def kerCoef (l : Fin N) (r : ℝ) (y : EuclideanPoint N) (ι : KerIndex N) : ℝ :=
  (if ι.1 then -1 else y l) * ((r ^ 2) ^ (-(N : ℝ) / 2) *
    (Ring.choose (-(N : ℝ) / 2) ι.2.1 * ∏ m, letterCoef r y (ι.2.2 m)))

/-- A term of the kernel expansion: the chosen factor, `r^{−N}`, the binomial coefficient and the letters. -/
theorem kerCoef_mul_monomialPow (l : Fin N) (r : ℝ) (y x : EuclideanPoint N) (ι : KerIndex N) :
    kerCoef l r y ι * monomialPow (kerDeg l ι) x =
      (if ι.1 then -x l else y l) * ((r ^ 2) ^ (-(N : ℝ) / 2) *
        (Ring.choose (-(N : ℝ) / 2) ι.2.1 * ∏ m, (letterCoef r y (ι.2.2 m) * x (ι.2.2 m).1 ^ letterExp (ι.2.2 m)))) := by
  obtain ⟨b, j, s⟩ := ι
  rw [kerCoef, kerDeg, monomialPow_add, Finset.prod_mul_distrib, prod_pow_letterExp]
  cases b <;> simp [monomialPow_zero, monomialPow_single] <;> ring

/-- `r² (1 + (|x|² − 2⟨x, y⟩)/r²) = |y − x|²` for `|y| = r > 0`. -/
theorem euclideanNormSq_sub_eq {r : ℝ} (hr : 0 < r) {y : EuclideanPoint N} (hy : euclideanNormSq y = r ^ 2)
    (x : EuclideanPoint N) :
    euclideanNormSq (y - x) = r ^ 2 * (1 + (euclideanNormSq x - 2 * ∑ i, x i * y i) / r ^ 2) := by
  have hr2 : r ^ 2 ≠ 0 := by positivity
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr2, ← hy]
  simp only [euclideanNormSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑ᵢ |yᵢ| |xᵢ| ≤ |y| |x|`: the absolute letters sum to at most `(2 |y| |x| + |x|²)/r²`. -/
theorem sum_abs_mul_abs_le (y x : EuclideanPoint N) :
    ∑ i, |y i| * |x i| ≤ Real.sqrt (euclideanNormSq y) * Real.sqrt (euclideanNormSq x) := by
  rw [← Real.sqrt_mul (show 0 ≤ euclideanNormSq y from Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |y i|) (fun i => |x i|)
  simpa [euclideanNormSq, sq_abs] using h

/-- **The Cauchy kernel as a multiple power series** [BDS82, (11.7′), p. 83]: for `|y| = r > 0` and
`ρ = ∑ᵢ (2|yᵢ||xᵢ| + xᵢ²)/r² < 1`, `(yₗ − xₗ) |y − x|^{−N} = ∑_ι c_ι(y) x^{α(ι)}`, and the absolute values of the terms
sum to `(|yₗ| + |xₗ|) r^{−N} ∑ⱼ |C(−N/2, j)| ρʲ`. -/
theorem hasSum_kerCoef_mul_monomialPow (l : Fin N) {r : ℝ} (hr : 0 < r) {y : EuclideanPoint N}
    (hy : euclideanNormSq y = r ^ 2) {x : EuclideanPoint N} (hx : ∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2 < 1) :
    HasSum (fun ι => kerCoef l r y ι * monomialPow (kerDeg l ι) x)
        ((y l - x l) * euclideanNormSq (y - x) ^ (-(N : ℝ) / 2)) ∧
      HasSum (fun ι => |kerCoef l r y ι * monomialPow (kerDeg l ι) x|)
        ((|y l| + |x l|) * ((r ^ 2) ^ (-(N : ℝ) / 2) *
          ∑' j, |Ring.choose (-(N : ℝ) / 2) j| * (∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2) ^ j)) := by
  set ρ := ∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2 with hρdef
  set z := (euclideanNormSq x - 2 * ∑ i, x i * y i) / r ^ 2 with hzdef
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(N : ℝ) / 2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (r ^ 2) ^ a := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKdef ▸ Real.rpow_nonneg (by positivity) _
  rw [← ha]
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun i _ => by positivity
  have hzρ : |z| ≤ ρ := by
    rw [hzdef, ← sum_letterCoef_mul, hρdef, ← sum_abs_letterCoef_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  have hz : |z| < 1 := hzρ.trans_lt hx
  -- the words of length `j`
  have hword : ∀ j, ∑ s : Fin j → Fin N × Bool, ∏ m, (letterCoef r y (s m) * x (s m).1 ^ letterExp (s m)) = z ^ j :=
    fun j => by rw [hzdef, ← sum_letterCoef_mul, Fintype.sum_pow]
  have hwordabs : ∀ j, ∑ s : Fin j → Fin N × Bool, ∏ m, |letterCoef r y (s m) * x (s m).1 ^ letterExp (s m)| =
      ρ ^ j := fun j => by rw [hρdef, ← sum_abs_letterCoef_mul, Fintype.sum_pow]
  obtain ⟨F, hFdef⟩ : ∃ F : KerIndex N → ℝ, F = fun ι => kerCoef l r y ι * monomialPow (kerDeg l ι) x :=
    ⟨_, rfl⟩
  have hF : ∀ ι : KerIndex N, F ι = (if ι.1 then -x l else y l) * (K * (Ring.choose a ι.2.1 *
      ∏ m, (letterCoef r y (ι.2.2 m) * x (ι.2.2 m).1 ^ letterExp (ι.2.2 m)))) :=
    fun ι => by rw [hFdef, hKdef, ha]; exact kerCoef_mul_monomialPow l r y x ι
  rw [show (fun ι => |kerCoef l r y ι * monomialPow (kerDeg l ι) x|) = fun ι => |F ι| by rw [hFdef], ← hFdef]
  have hFa : ∀ ι : KerIndex N, |F ι| = |if ι.1 then -x l else y l| * (K * (|Ring.choose a ι.2.1| *
      ∏ m, |letterCoef r y (ι.2.2 m) * x (ι.2.2 m).1 ^ letterExp (ι.2.2 m)|)) := fun ι => by
    rw [hF, abs_mul, abs_mul, abs_mul, abs_of_nonneg hK, Finset.abs_prod]
  -- summability of the absolute values
  have hS := summable_abs_choose_mul_pow a hρ0 hx
  have hinner : ∀ b j, HasSum (fun s : Fin j → Fin N × Bool => |F (b, ⟨j, s⟩)|)
      (|if b then -x l else y l| * (K * (|Ring.choose a j| * ρ ^ j))) := fun b j => by
    convert hasSum_fintype _ using 1
    rw [← hwordabs j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => (hFa (b, ⟨j, s⟩)).symm
  have hb : ∀ b, Summable fun js : Σ j : ℕ, (Fin j → Fin N × Bool) => |F (b, js)| := fun b =>
    (summable_sigma_of_nonneg fun _ => abs_nonneg _).2 ⟨fun j => (hinner b j).summable, by
      simp_rw [fun j => (hinner b j).tsum_eq]
      exact (hS.mul_left K).mul_left |if b then -x l else y l|⟩
  have hsumm : Summable fun ι => |F ι| :=
    (summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨hb, (Summable.of_finite)⟩
  have hsummF : Summable F := hsumm.of_abs
  have htsum_abs : ∀ b, ∑' js : Σ j : ℕ, (Fin j → Fin N × Bool), |F (b, js)| =
      |if b then -x l else y l| * (K * ∑' j, |Ring.choose a j| * ρ ^ j) := fun b => by
    rw [Summable.tsum_sigma' (fun j => (hinner b j).summable) (hb b)]
    simp_rw [fun j => (hinner b j).tsum_eq]
    rw [tsum_mul_left, tsum_mul_left]
  have hinnerF : ∀ b j, HasSum (fun s : Fin j → Fin N × Bool => F (b, ⟨j, s⟩))
      ((if b then -x l else y l) * (K * (Ring.choose a j * z ^ j))) := fun b j => by
    convert hasSum_fintype _ using 1
    rw [← hword j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => (hF (b, ⟨j, s⟩)).symm
  have hbF : ∀ b, Summable fun js : Σ j : ℕ, (Fin j → Fin N × Bool) => F (b, js) := fun b =>
    (hb b).of_abs
  have htsumF : ∀ b, ∑' js : Σ j : ℕ, (Fin j → Fin N × Bool), F (b, js) =
      (if b then -x l else y l) * (K * (1 + z) ^ a) := fun b => by
    rw [Summable.tsum_sigma' (fun j => (hinnerF b j).summable) (hbF b)]
    simp_rw [fun j => (hinnerF b j).tsum_eq]
    rw [tsum_mul_left, tsum_mul_left, (hasSum_choose_mul_pow a hz).tsum_eq]
  refine ⟨?_, ?_⟩
  · convert hsummF.hasSum using 1
    rw [Summable.tsum_prod' hsummF hbF, tsum_bool]
    simp only [htsumF, ite_true, Bool.false_eq_true, ite_false]
    have h1z : 0 ≤ 1 + z := by linarith [(abs_lt.1 hz).1]
    rw [euclideanNormSq_sub_eq hr hy x, Real.mul_rpow (by positivity) h1z, hKdef]
    ring
  · convert hsumm.hasSum using 1
    rw [Summable.tsum_prod' hsumm hb, tsum_bool]
    simp only [htsum_abs, ite_true, Bool.false_eq_true, ite_false, abs_neg, hKdef]
    ring

/-- `|yₗ| ≤ |y|`. -/
theorem abs_le_sqrt_euclideanNormSq (y : EuclideanPoint N) (l : Fin N) : |y l| ≤ Real.sqrt (euclideanNormSq y) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l))

/-- The coefficients are continuous in `y`. -/
theorem continuous_kerCoef (l : Fin N) (r : ℝ) (ι : KerIndex N) : Continuous fun y => kerCoef l r y ι := by
  unfold kerCoef
  refine Continuous.mul ?_ (continuous_const.mul (continuous_const.mul (continuous_finsetProd _ fun m _ => ?_)))
  · split_ifs
    · exact continuous_const
    · exact continuous_apply l
  · unfold letterCoef
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul (continuous_apply _)).div_const _

/-! ## The Cauchy integral as a multiple power series -/

section Expansion

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The weight `Φₗ(ω) = −rⁿ σ⁻¹ eₗ ω f(rω)` of the `l`th component of the Cauchy kernel in the flux, in
coordinates. -/
def cauchyFluxWeight (r : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (l : Fin (n + 1))
    (u : unitSphere (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  (r ^ n * -((sphereMeasure (n + 1)).real univ)⁻¹) •
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector l) *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f (r • 𝔢 u))

/-- The coefficients `∫ c_ι(rω) Φₗ(ω) dσ(ω)` of the Cauchy integral as a multiple power series. -/
def cauchyFluxCoeff (r : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (p : Fin (n + 1) × KerIndex (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ∫ u, kerCoef p.1 r (r • 𝔢 u) p.2 • cauchyFluxWeight r f p.1 u ∂sphereMeasure (n + 1)

/-- The flux integrand of the Cauchy kernel splits along the components of the kernel. -/
theorem ballFluxMul_fundamentalSolution_integrand_eq (r : ℝ) (x : EuclideanPoint (n + 1))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (u : unitSphere (n + 1)) :
    r ^ n • cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y) (0 + r • 𝔢 u) =
      ∑ l, (((r • 𝔢 u) l - x l) * euclideanNormSq (r • 𝔢 u - x) ^ (-((n + 1 : ℕ) : ℝ) / 2)) •
        cauchyFluxWeight r f l u := by
  simp only [cliffordCoordinates_apply, zero_add, fundamentalSolution, cauchyKernel, cauchyKernelCoeff,
    cauchyFluxWeight, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [Pi.sub_apply]
  ring

/-- `|rω|² = r²` on the unit sphere. -/
theorem euclideanNormSq_smul_euclideanSpaceEquiv (r : ℝ) (u : unitSphere (n + 1)) :
    euclideanNormSq (r • 𝔢 u) = r ^ 2 := by
  have h := euclideanNormSq_euclideanSpaceEquiv u
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h ⊢
  rw [h, mul_one]

/-- `ρ = ∑ᵢ (2|yᵢ||xᵢ| + xᵢ²)/r² ≤ (2r|x| + |x|²)/r²` for `|y| = r`. -/
theorem sum_abs_letter_le {r : ℝ} (hr : 0 < r) {y : EuclideanPoint N} (hy : euclideanNormSq y = r ^ 2)
    (x : EuclideanPoint N) :
    ∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2 ≤ (2 * r * euclideanNorm x + euclideanNorm x ^ 2) / r ^ 2 := by
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_add_distrib, sq_euclideanNorm]
  have h := sum_abs_mul_abs_le y x
  rw [hy, Real.sqrt_sq hr.le] at h
  have h2 : ∑ i, 2 * |y i| * |x i| ≤ 2 * r * euclideanNorm x := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [euclideanNorm]
    linarith
  unfold euclideanNormSq
  linarith

/-- The radius condition: `(2 r s + s²)/r² < 1` for `s < (√2 − 1) r`. -/
theorem two_mul_add_sq_div_lt_one {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs : s < (Real.sqrt 2 - 1) * r) :
    (2 * r * s + s ^ 2) / r ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : s + r < Real.sqrt 2 * r := by linarith
  have h2 : (s + r) ^ 2 < (Real.sqrt 2 * r) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  nlinarith

/-- **The kernel expansion is uniformly absolutely convergent**: for `|y| = r`, `|x| = s < (√2 − 1) r`, the absolute
values of the terms sum to at most `(r + s) r^{−N} ∑ⱼ |C(−N/2, j)| ρ₀ʲ`, `ρ₀ = (2rs + s²)/r²`. -/
theorem tsum_abs_kerCoef_mul_monomialPow_le (l : Fin N) {r : ℝ} (hr : 0 < r) {y : EuclideanPoint N}
    (hy : euclideanNormSq y = r ^ 2) {x : EuclideanPoint N} (hx : euclideanNorm x < (Real.sqrt 2 - 1) * r) :
    Summable (fun ι => |kerCoef l r y ι * monomialPow (kerDeg l ι) x|) ∧
      ∑' ι, |kerCoef l r y ι * monomialPow (kerDeg l ι) x| ≤ (r + euclideanNorm x) * ((r ^ 2) ^ (-(N : ℝ) / 2) *
        ∑' j, |Ring.choose (-(N : ℝ) / 2) j| * ((2 * r * euclideanNorm x + euclideanNorm x ^ 2) / r ^ 2) ^ j) := by
  have hx0 := euclideanNorm_nonneg x
  have hρ₀1 := two_mul_add_sq_div_lt_one hr hx0 hx
  have hρ := sum_abs_letter_le hr hy x
  have h0 : 0 ≤ ∑ i, (2 * |y i| * |x i| + x i ^ 2) / r ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hexp := hasSum_kerCoef_mul_monomialPow l hr hy (hρ.trans_lt hρ₀1)
  refine ⟨hexp.2.summable, ?_⟩
  rw [hexp.2.tsum_eq]
  have hyl : |y l| ≤ r := by
    have := abs_le_sqrt_euclideanNormSq y l
    rwa [hy, Real.sqrt_sq hr.le] at this
  have hK0 : 0 ≤ (r ^ 2) ^ (-(N : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  refine mul_le_mul (add_le_add hyl (abs_le_sqrt_euclideanNormSq x l)) (mul_le_mul_of_nonneg_left ?_ hK0)
    (mul_nonneg hK0 (tsum_nonneg fun j => by positivity)) (by positivity)
  exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hρ j) (abs_nonneg _))
    (summable_abs_choose_mul_pow _ h0 (hρ.trans_lt hρ₀1))
    (summable_abs_choose_mul_pow _ (by positivity) hρ₀1)

/-- The weights are continuous on the sphere for `f` continuous there. -/
theorem continuous_cauchyFluxWeight {r : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) (l : Fin (n + 1)) :
    Continuous (cauchyFluxWeight r f l) := by
  rw [show cauchyFluxWeight r f l = fun u : unitSphere (n + 1) => (r ^ n * -((sphereMeasure (n + 1)).real univ)⁻¹) •
      cliffordMulCoord (n + 1) (cliffordMulCoord (n + 1)
        (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector l)))
        (cliffordVectorCoord (n + 1) (𝔢 u))) (𝔈 (f (r • 𝔢 u))) from
    funext fun u => by rw [cliffordVectorCoord_apply, cliffordMulCoord_apply, cliffordMulCoord_apply]; rfl]
  refine Continuous.fun_const_smul ?_ _
  refine (cliffordMulCoord (n + 1)).continuous₂.comp₂ ?_ hfc
  refine (cliffordMulCoord (n + 1)).continuous₂.comp₂ continuous_const ?_
  exact (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)

/-- The weights are bounded on the sphere, uniformly in `l`. -/
theorem exists_norm_cauchyFluxWeight_le {r : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) :
    ∃ M, 0 ≤ M ∧ ∀ l u, ‖cauchyFluxWeight r f l u‖ ≤ M := by
  have hb : ∀ l, ∃ M, ∀ u, ‖cauchyFluxWeight r f l u‖ ≤ M := fun l => by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_cauchyFluxWeight hfc l).norm).bddAbove
    exact ⟨M, fun u => hM ⟨u, rfl⟩⟩
  choose Ml hMl using hb
  refine ⟨∑ l, |Ml l|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun l u => ?_⟩
  exact (hMl l u).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |Ml l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)))

/-- **Integrating a series over the sphere term by term**: for continuous terms whose norms sum to at most `B` at
every point, the integrals sum to the integral of the sum, absolutely. -/
theorem hasSum_integral_of_tsum_norm_le {ι : Type*} [Countable ι]
    {F : ι → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hFc : ∀ i, Continuous (F i))
    {G : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hG : ∀ u, HasSum (fun i => F i u) (G u))
    (hs : ∀ u, Summable fun i => ‖F i u‖) {B : ℝ} (hB : ∀ u, ∑' i, ‖F i u‖ ≤ B) :
    HasSum (fun i => ∫ u, F i u ∂sphereMeasure (n + 1)) (∫ u, G u ∂sphereMeasure (n + 1)) ∧
      Summable fun i => ‖∫ u, F i u ∂sphereMeasure (n + 1)‖ := by
  have hFi : ∀ i, Integrable (F i) (sphereMeasure (n + 1)) := fun i =>
    (hFc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin : ∑' i, ENNReal.ofReal (∫ u, ‖F i u‖ ∂sphereMeasure (n + 1)) ≠ ⊤ := by
    have h1 : ∀ i, ENNReal.ofReal (∫ u, ‖F i u‖ ∂sphereMeasure (n + 1)) =
        ∫⁻ u, ENNReal.ofReal ‖F i u‖ ∂sphereMeasure (n + 1) := fun i =>
      ofReal_integral_eq_lintegral_ofReal (hFi i).norm (Eventually.of_forall fun _ => norm_nonneg _)
    simp_rw [h1]
    rw [← lintegral_tsum fun i => ((hFc i).norm.measurable.ennreal_ofReal).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal B ∂sphereMeasure (n + 1)) ?_ (lintegral_mono fun u => ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hs u)]
      exact ENNReal.ofReal_le_ofReal (hB u)
  have hsumint : Summable fun i => ∫ u, ‖F i u‖ ∂sphereMeasure (n + 1) :=
    (ENNReal.summable_toReal hlin).congr fun i =>
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨?_, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_integral_le_integral_norm _)
    hsumint⟩
  convert hasSum_integral_of_summable_integral_norm hFi hsumint using 1
  exact integral_congr_ae (Eventually.of_forall fun u => ((hG u).tsum_eq).symm)

/-- **The Cauchy integral as a multiple power series** [BDS82, (11.13′), p. 84]: for `f` continuous on the sphere
`|y| = r` and `|x| < (√2 − 1) r`, the flux `∫_{|y|=r} E(y − x) dσ_y f(y)` is `∑ x^{α(p)} A_p`, absolutely. -/
theorem hasSum_ballFluxMul_fundamentalSolution {r : ℝ} (hr : 0 < r)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNorm x < (Real.sqrt 2 - 1) * r) :
    HasSum (fun p => monomialPow (kerDeg p.1 p.2) x • cauchyFluxCoeff r f p)
        (ballFluxMul 0 r (fun y => fundamentalSolution (n + 1) (y - x)) f) ∧
      Summable fun p => ‖monomialPow (kerDeg p.1 p.2) x • cauchyFluxCoeff r f p‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_cauchyFluxWeight_le hfc
  have hy : ∀ u : unitSphere (n + 1), euclideanNormSq (r • 𝔢 u) = r ^ 2 :=
    euclideanNormSq_smul_euclideanSpaceEquiv r
  have hρ := fun (u : unitSphere (n + 1)) => (sum_abs_letter_le hr (hy u) x).trans_lt
    (two_mul_add_sq_div_lt_one hr (euclideanNorm_nonneg x) hx)
  have hexp := fun l (u : unitSphere (n + 1)) => hasSum_kerCoef_mul_monomialPow l hr (hy u) (hρ u)
  have habs := fun l (u : unitSphere (n + 1)) => tsum_abs_kerCoef_mul_monomialPow_le l hr (hy u) hx
  obtain ⟨F, hFdef⟩ : ∃ F : Fin (n + 1) × KerIndex (n + 1) → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      F = fun (p : Fin (n + 1) × KerIndex (n + 1)) (u : unitSphere (n + 1)) =>
        (kerCoef p.1 r (r • 𝔢 u) p.2 * monomialPow (kerDeg p.1 p.2) x) • cauchyFluxWeight r f p.1 u :=
    ⟨_, rfl⟩
  have hFn : ∀ p u, ‖F p u‖ ≤ |kerCoef p.1 r (r • 𝔢 u) p.2 * monomialPow (kerDeg p.1 p.2) x| * M := fun p u => by
    rw [hFdef, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _ _) (abs_nonneg _)
  have hl : ∀ l u, Summable fun ι => ‖F (l, ι) u‖ := fun l u =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ι => hFn (l, ι) u) ((habs l u).1.mul_right M)
  have hsummu : ∀ u, Summable fun p => ‖F p u‖ := fun u =>
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun l => hl l u, Summable.of_finite⟩
  have hFc : ∀ p, Continuous (F p) := fun p => by
    rw [hFdef]
    refine Continuous.fun_smul (Continuous.fun_mul ?_ continuous_const) (continuous_cauchyFluxWeight hfc p.1)
    exact (continuous_kerCoef p.1 r p.2).comp (((𝔢).continuous.comp continuous_subtype_val).fun_const_smul r)
  have h := hasSum_integral_of_tsum_norm_le hFc (G := fun u => r ^ n • cliffordCoordinates (fun y =>
      fundamentalSolution (n + 1) (y - x) * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y)
      (0 + r • 𝔢 u))
    (fun u => by
      convert (hsummu u).of_norm.hasSum using 1
      rw [Summable.tsum_prod' (hsummu u).of_norm fun l => (hl l u).of_norm, tsum_fintype,
        ballFluxMul_fundamentalSolution_integrand_eq]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFdef]
      exact ((hexp l u).1.smul_const _).tsum_eq.symm)
    hsummu (B := (n + 1) * (M * ((r + euclideanNorm x) * ((r ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
      ∑' j, |Ring.choose (-((n + 1 : ℕ) : ℝ) / 2) j| *
        ((2 * r * euclideanNorm x + euclideanNorm x ^ 2) / r ^ 2) ^ j))))
    (fun u => by
      rw [Summable.tsum_prod' (hsummu u) fun l => hl l u, tsum_fintype]
      calc ∑ l, ∑' ι, ‖F (l, ι) u‖ ≤ ∑ l, ∑' ι, |kerCoef l r (r • 𝔢 u) ι * monomialPow (kerDeg l ι) x| * M :=
            Finset.sum_le_sum fun l _ => Summable.tsum_le_tsum (fun ι => hFn (l, ι) u) (hl l u)
              ((habs l u).1.mul_right M)
        _ ≤ ∑ _l : Fin (n + 1), M * ((r + euclideanNorm x) * ((r ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              ∑' j, |Ring.choose (-((n + 1 : ℕ) : ℝ) / 2) j| *
                ((2 * r * euclideanNorm x + euclideanNorm x ^ 2) / r ^ 2) ^ j)) :=
            Finset.sum_le_sum fun l _ => by
              rw [tsum_mul_right, mul_comm]
              exact mul_le_mul_of_nonneg_left (habs l u).2 hM0
        _ = _ := by simp)
  have hFint : ∀ p, ∫ u, F p u ∂sphereMeasure (n + 1) = monomialPow (kerDeg p.1 p.2) x • cauchyFluxCoeff r f p :=
    fun p => by
      rw [cauchyFluxCoeff, ← integral_smul, hFdef]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [mul_comm, mul_smul]
  simp only [hFint] at h
  rwa [ballFluxMul]

/-! ## The multiple Laurent series -/

/-- The moments `μ_p = ∫ (rω)^{α(p)} Φₗ(ω) dσ(ω)` of the outer part of the multiple Laurent series. -/
def laurentMoment (r : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (p : Fin (n + 1) × KerIndex (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ∫ u, monomialPow (kerDeg p.1 p.2) (r • 𝔢 u) • cauchyFluxWeight r f p.1 u ∂sphereMeasure (n + 1)

/-- **The outer Cauchy integral as a multiple series** [BDS82, 12.2.3, pp. 92–93]: for `f` continuous on the sphere
`|y| = r` and `r < (√2 − 1)|x|`, i.e. `|x| > (√2 + 1) r`, the flux `∫_{|y|=r} E(y − x) dσ_y f(y)` is
`−∑_p W_p(x) μ_p`, absolutely, with `W_p(x) = c_p(x)` the kernel coefficients at `x` and `μ_p` the moments. -/
theorem hasSum_kerCoef_smul_laurentMoment {r : ℝ} (hr : 0 < r)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) {x : EuclideanPoint (n + 1)}
    (hx : r < (Real.sqrt 2 - 1) * euclideanNorm x) :
    HasSum (fun p => kerCoef p.1 (euclideanNorm x) x p.2 • laurentMoment r f p)
        (-ballFluxMul 0 r (fun y => fundamentalSolution (n + 1) (y - x)) f) ∧
      Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • laurentMoment r f p‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_cauchyFluxWeight_le hfc
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : 0 < euclideanNorm x := by
    by_contra h
    have : euclideanNorm x = 0 := le_antisymm (not_lt.1 h) (euclideanNorm_nonneg x)
    rw [this, mul_zero] at hx
    linarith
  have hxs : euclideanNormSq x = euclideanNorm x ^ 2 := (sq_euclideanNorm x).symm
  have hyr : ∀ u : unitSphere (n + 1), euclideanNorm (r • 𝔢 u) < (Real.sqrt 2 - 1) * euclideanNorm x := fun u => by
    rwa [euclideanNorm_smul_euclideanSpaceEquiv hr.le]
  have hρ := fun (u : unitSphere (n + 1)) => (sum_abs_letter_le hs hxs (r • 𝔢 u)).trans_lt
    (two_mul_add_sq_div_lt_one hs (euclideanNorm_nonneg _) (hyr u))
  have hexp := fun l (u : unitSphere (n + 1)) => hasSum_kerCoef_mul_monomialPow l hs hxs (hρ u)
  have habs := fun l (u : unitSphere (n + 1)) => tsum_abs_kerCoef_mul_monomialPow_le l hs hxs (hyr u)
  obtain ⟨F, hFdef⟩ : ∃ F : Fin (n + 1) × KerIndex (n + 1) → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      F = fun (p : Fin (n + 1) × KerIndex (n + 1)) (u : unitSphere (n + 1)) =>
        (-(kerCoef p.1 (euclideanNorm x) x p.2 * monomialPow (kerDeg p.1 p.2) (r • 𝔢 u))) • cauchyFluxWeight r f p.1 u :=
    ⟨_, rfl⟩
  have hFn : ∀ p u, ‖F p u‖ ≤ |kerCoef p.1 (euclideanNorm x) x p.2 * monomialPow (kerDeg p.1 p.2) (r • 𝔢 u)| * M :=
    fun p u => by
      rw [hFdef, norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (hM _ _) (abs_nonneg _)
  have hl : ∀ l u, Summable fun ι => ‖F (l, ι) u‖ := fun l u =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ι => hFn (l, ι) u) ((habs l u).1.mul_right M)
  have hsummu : ∀ u, Summable fun p => ‖F p u‖ := fun u =>
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun l => hl l u, Summable.of_finite⟩
  have hFc : ∀ p, Continuous (F p) := fun p => by
    rw [hFdef]
    refine Continuous.fun_smul (Continuous.fun_neg (Continuous.fun_mul continuous_const ?_))
      (continuous_cauchyFluxWeight hfc p.1)
    exact continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp (((𝔢).continuous.comp continuous_subtype_val).fun_const_smul r)).pow _
  have h := hasSum_integral_of_tsum_norm_le hFc (G := fun u => r ^ n • cliffordCoordinates (fun y =>
      fundamentalSolution (n + 1) (y - x) * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y)
      (0 + r • 𝔢 u))
    (fun u => by
      convert (hsummu u).of_norm.hasSum using 1
      rw [Summable.tsum_prod' (hsummu u).of_norm fun l => (hl l u).of_norm, tsum_fintype,
        ballFluxMul_fundamentalSolution_integrand_eq]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFdef]
      simp only [neg_smul]
      rw [tsum_neg, ((hexp l u).1.smul_const _).tsum_eq, euclideanNormSq_sub_comm, ← neg_smul]
      congr 1
      ring)
    hsummu (B := (n + 1) * (M * ((euclideanNorm x + r) * ((euclideanNorm x ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
      ∑' j, |Ring.choose (-((n + 1 : ℕ) : ℝ) / 2) j| *
        ((2 * euclideanNorm x * r + r ^ 2) / euclideanNorm x ^ 2) ^ j))))
    (fun u => by
      rw [Summable.tsum_prod' (hsummu u) fun l => hl l u, tsum_fintype]
      calc ∑ l, ∑' ι, ‖F (l, ι) u‖ ≤
            ∑ l, ∑' ι, |kerCoef l (euclideanNorm x) x ι * monomialPow (kerDeg l ι) (r • 𝔢 u)| * M :=
            Finset.sum_le_sum fun l _ => Summable.tsum_le_tsum (fun ι => hFn (l, ι) u) (hl l u)
              ((habs l u).1.mul_right M)
        _ ≤ ∑ _l : Fin (n + 1), M * ((euclideanNorm x + r) * ((euclideanNorm x ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              ∑' j, |Ring.choose (-((n + 1 : ℕ) : ℝ) / 2) j| *
                ((2 * euclideanNorm x * r + r ^ 2) / euclideanNorm x ^ 2) ^ j)) :=
            Finset.sum_le_sum fun l _ => by
              rw [tsum_mul_right, mul_comm]
              have h' := (habs l u).2
              rw [euclideanNorm_smul_euclideanSpaceEquiv hr.le] at h'
              exact mul_le_mul_of_nonneg_left h' hM0
        _ = _ := by simp)
  have hFint : ∀ p, ∫ u, F p u ∂sphereMeasure (n + 1) = -(kerCoef p.1 (euclideanNorm x) x p.2 • laurentMoment r f p) :=
    fun p => by
      rw [laurentMoment, ← integral_smul, ← integral_neg, hFdef]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [neg_smul, mul_smul]
  simp only [hFint, norm_neg] at h
  refine ⟨?_, h.2⟩
  have h1 := h.1.neg
  simp only [neg_neg] at h1
  rwa [ballFluxMul]

end Expansion

/-! ## Regrouping an absolutely convergent series -/

/-- **Regrouping by a degree**: an absolutely summable family `w(deg i) gᵢ`, whose fibres `∑_{deg i = b} gᵢ` converge
absolutely, sums to `∑_b w(b) ∑_{deg i = b} gᵢ`, again absolutely. -/
theorem hasSum_smul_tsum_fiber {ι β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (deg : ι → β) (g : ι → E) (w : β → ℝ) (hfib : ∀ b, Summable fun i : {i // deg i = b} => ‖g i‖)
    (hs : Summable fun i => ‖w (deg i) • g i‖) :
    HasSum (fun b => w b • ∑' i : {i // deg i = b}, g i) (∑' i, w (deg i) • g i) ∧
      Summable fun b => ‖w b • ∑' i : {i // deg i = b}, g i‖ := by
  have hsum : Summable fun i => w (deg i) • g i := hs.of_norm
  have hterm : ∀ b (c : {i // deg i = b}), w (deg c.1) • g c.1 = w b • g c.1 := fun b c => by rw [c.2]
  have hfibsum : ∀ b, HasSum (fun c : {i // deg i = b} =>
      (fun i => w (deg i) • g i) (Equiv.sigmaFiberEquiv deg ⟨b, c⟩)) (w b • ∑' i : {i // deg i = b}, g i) :=
    fun b => by
      simp only [Equiv.sigmaFiberEquiv_apply, hterm]
      exact ((hfib b).of_norm.hasSum).const_smul (w b)
  have hs' : Summable fun q : Σ b, {i // deg i = b} =>
      ‖(fun i => w (deg i) • g i) (Equiv.sigmaFiberEquiv deg q)‖ :=
    (Equiv.sigmaFiberEquiv deg).summable_iff.2 hs
  refine ⟨((Equiv.sigmaFiberEquiv deg).hasSum_iff.2 hsum.hasSum).sigma hfibsum, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hs').2
  rw [← (hfibsum b).tsum_eq]
  exact norm_tsum_le_tsum_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hs' |>.1 b)

/-- `(tx)^α = t^{|α|} x^α`. -/
theorem monomialPow_smul (α : Fin N → ℕ) (t : ℝ) (x : EuclideanPoint N) :
    monomialPow α (t • x) = t ^ (∑ i, α i) * monomialPow α x := by
  simp only [monomialPow, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- `(t, …, t)^α = t^{|α|}`. -/
theorem monomialPow_const (α : Fin N → ℕ) (t : ℝ) : monomialPow α (fun _ => t) = t ^ (∑ i, α i) := by
  simp only [monomialPow, Finset.prod_pow_eq_pow_sum]

section Coefficients

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The coefficient of `x^α` in the Cauchy integral over the sphere of radius `r`: the terms of the kernel expansion
of multi-index `α`, collected. -/
def cauchyMultiCoeff (r : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (α : Fin (n + 1) → ℕ) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∑' p : {p : Fin (n + 1) × KerIndex (n + 1) // kerDeg p.1 p.2 = α}, cauchyFluxCoeff r f p

/-- The terms of each multi-index are absolutely summable: evaluate at a point with equal positive coordinates. -/
theorem summable_norm_cauchyFluxCoeff_fiber {r : ℝ} (hr : 0 < r)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) (α : Fin (n + 1) → ℕ) :
    Summable fun p : {p : Fin (n + 1) × KerIndex (n + 1) // kerDeg p.1 p.2 = α} => ‖cauchyFluxCoeff r f p‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Real.sqrt 2 - 1) * r / (2 * (n + 1)) := ⟨_, rfl⟩
  have hs2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht0 : 0 < t := ht ▸ div_pos (mul_pos (by linarith) hr) (by positivity)
  have hxt : euclideanNorm (fun _ : Fin (n + 1) => t) < (Real.sqrt 2 - 1) * r := by
    have h1 : euclideanNormSq (fun _ : Fin (n + 1) => t) ≤ ((Real.sqrt 2 - 1) * r / 2) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hnt : ((n : ℝ) + 1) * t = (Real.sqrt 2 - 1) * r / 2 := by rw [ht]; field_simp
      have he : euclideanNormSq (fun _ : Fin (n + 1) => t) = ((n : ℝ) + 1) * t ^ 2 := by
        simp [euclideanNormSq]
      rw [he, ← hnt]
      nlinarith [sq_nonneg t]
    rw [euclideanNorm]
    calc Real.sqrt _ ≤ Real.sqrt (((Real.sqrt 2 - 1) * r / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (Real.sqrt 2 - 1) * r / 2 := Real.sqrt_sq (by have := hr.le; nlinarith)
      _ < (Real.sqrt 2 - 1) * r := by nlinarith
  have h := (hasSum_ballFluxMul_fundamentalSolution hr hfc hxt).2.subtype
    {p : Fin (n + 1) × KerIndex (n + 1) | kerDeg p.1 p.2 = α}
  have hpos : 0 < t ^ (∑ i, α i) := pow_pos ht0 _
  refine (h.mul_left (t ^ (∑ i, α i))⁻¹).congr fun p => ?_
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
  rw [p.2, monomialPow_const, abs_of_pos hpos, inv_mul_cancel_left₀ hpos.ne']

/-- **The Cauchy integral as a multiple power series, collected by multi-index**: for `f` continuous on the sphere
`|y| = r` and `|x| < (√2 − 1) r`, the flux `∫_{|y|=r} E(y − x) dσ_y f(y)` is `∑_α x^α a_α`, absolutely. -/
theorem hasSum_monomialPow_smul_cauchyMultiCoeff {r : ℝ} (hr : 0 < r)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u))) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNorm x < (Real.sqrt 2 - 1) * r) :
    HasSum (fun α => monomialPow α x • cauchyMultiCoeff r f α)
        (ballFluxMul 0 r (fun y => fundamentalSolution (n + 1) (y - x)) f) ∧
      Summable fun α => ‖monomialPow α x • cauchyMultiCoeff r f α‖ := by
  obtain ⟨h1, h2⟩ := hasSum_ballFluxMul_fundamentalSolution hr hfc hx
  have h := hasSum_smul_tsum_fiber (fun p : Fin (n + 1) × KerIndex (n + 1) => kerDeg p.1 p.2) (cauchyFluxCoeff r f)
    (fun α => monomialPow α x) (summable_norm_cauchyFluxCoeff_fiber hr hfc) h2
  rw [h1.tsum_eq] at h
  exact h

/-- The degree-`k` part `∑_{|α| = k} x^α a_α` of a multiple power series. -/
def multiDegreePart (a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple (n + 1) k, monomialPow α x • a α

/-- The degree-`k` part is homogeneous of degree `k`. -/
theorem multiDegreePart_smul (a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ) (t : ℝ)
    (x : EuclideanPoint (n + 1)) : multiDegreePart a k (t • x) = t ^ k • multiDegreePart a k x := by
  rw [multiDegreePart, multiDegreePart, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [monomialPow_smul, (Finset.Nat.mem_antidiagonalTuple.1 hα), mul_smul]

/-- The fibre sum over `|α| = k` is the degree-`k` part. -/
theorem tsum_fiber_eq_multiDegreePart (a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) :
    ∑' α : {α : Fin (n + 1) → ℕ // ∑ i, α i = k}, monomialPow α.1 x • a α.1 = multiDegreePart a k x := by
  rw [multiDegreePart, ← Finset.tsum_subtype]
  exact (Equiv.subtypeEquivRight fun α => Finset.Nat.mem_antidiagonalTuple.symm).tsum_eq
    (fun α => monomialPow α.1 x • a α.1)

/-- **The Cauchy integral formula as a multiple power series**: for `f` monogenic and `C¹` on an open set containing
the closed ball `|y| ≤ r`, and `|x| < (√2 − 1) r`, `f(x) = ∑_α x^α a_α`, absolutely, in coordinates. -/
theorem hasSum_monomialPow_smul_cauchyMultiCoeff_of_monogenic
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) {r : ℝ} (hr : 0 < r)
    (hB : euclideanClosedBall 0 r ⊆ U) {x : EuclideanPoint (n + 1)} (hx : euclideanNorm x < (Real.sqrt 2 - 1) * r) :
    HasSum (fun α => monomialPow α x • cauchyMultiCoeff r f α) (𝔈 (f x)) ∧
      Summable fun α => ‖monomialPow α x • cauchyMultiCoeff r f α‖ := by
  have hfc : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u)) := by
    refine hf.continuousOn.comp_continuous (((𝔢).continuous.comp continuous_subtype_val).const_smul r)
      fun u => hB ?_
    change euclideanNorm (r • 𝔢 u - 0) ≤ r
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hr.le]
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hxb : x ∈ euclideanBall 0 r := by
    change euclideanNorm (x - 0) < r
    rw [sub_zero]
    nlinarith
  obtain ⟨h1, h2⟩ := hasSum_monomialPow_smul_cauchyMultiCoeff hr hfc hx
  refine ⟨?_, h2⟩
  rw [ballFluxMul_fundamentalSolution_sub hxb hU hB hf hD] at h1
  exact h1

/-- The multiple series of `f(tz)`, `0 < t ≤ 1`, grouped by degree: `∑ₖ tᵏ Hₖ(z)`, absolutely. -/
theorem hasSum_pow_smul_multiDegreePart
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) {r : ℝ} (hr : 0 < r)
    (hB : euclideanClosedBall 0 r ⊆ U) {z : EuclideanPoint (n + 1)} (hz : euclideanNorm z < (Real.sqrt 2 - 1) * r)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasSum (fun k => t ^ k • multiDegreePart (cauchyMultiCoeff r f) k z) (𝔈 (f (t • z))) ∧
      Summable fun k => ‖t ^ k • multiDegreePart (cauchyMultiCoeff r f) k z‖ := by
  have hA := fun {x} hx => hasSum_monomialPow_smul_cauchyMultiCoeff_of_monogenic hU hf hD hr hB (x := x) hx
  have htz : euclideanNorm (t • z) < (Real.sqrt 2 - 1) * r := by
    rw [euclideanNorm_smul, abs_of_pos ht0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (euclideanNorm_nonneg z) ht1) hz
  have hterm : ∀ α : Fin (n + 1) → ℕ, t ^ (∑ i, α i) • (monomialPow α z • cauchyMultiCoeff r f α) =
      monomialPow α (t • z) • cauchyMultiCoeff r f α := fun α => by
    rw [monomialPow_smul, mul_smul]
  have h := hasSum_smul_tsum_fiber (fun α : Fin (n + 1) → ℕ => ∑ i, α i)
    (fun α => monomialPow α z • cauchyMultiCoeff r f α) (fun k => t ^ k)
    (fun k => (hA hz).2.subtype _) (by simpa only [hterm] using (hA htz).2)
  simp only [hterm, (hA htz).1.tsum_eq] at h
  simp only [tsum_fiber_eq_multiDegreePart (cauchyMultiCoeff r f)] at h
  exact h

/-- **The multiple series is the Taylor series**: the degree-`k` part of `∑_α x^α a_α` is the `k`-th Taylor term
`D^k f(0)(x, …, x)/k!`, `n + 1 ≥ 2`. -/
theorem multiDegreePart_cauchyMultiCoeff (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) (hD : EqOn (smoothDirac f) 0 U) {r : ℝ} (hr : 0 < r)
    (hB : euclideanClosedBall 0 r ⊆ U) (k : ℕ) (x : EuclideanPoint (n + 1)) :
    multiDegreePart (cauchyMultiCoeff r f) k x =
      ((k.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 k x) := by
  have hf1 : CliffordContDiffOn 1 f U := hf.of_le (by norm_num)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ 𝔢 ⁻¹' U := fun y hy =>
    hB (euclideanBall_subset_euclideanClosedBall _ _ (by rw [mem_euclideanBall_iff, map_zero]; exact hy))
  have hnorm : ∀ z : EuclideanPoint (n + 1), ‖(𝔢).symm z‖ = euclideanNorm z := fun z => by
    rw [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
  have htay : ∀ z, euclideanNorm z < r →
      HasSum (fun k => ((k.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 k z)) (𝔈 (f z)) := fun z hz => by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hU hf hD hball (x := (𝔢).symm z)
      (by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hz)
    simpa [cliffordCoordinatesL2, cliffordCoordinates_apply] using h
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- the identity for small `z`
  have hsmall : ∀ z, euclideanNorm z < (Real.sqrt 2 - 1) * r →
      multiDegreePart (cauchyMultiCoeff r f) k z = ((k.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 k z) := by
    intro z hz
    have hzr : euclideanNorm z < r := by nlinarith [euclideanNorm_nonneg z]
    obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ j, ‖multiDegreePart (cauchyMultiCoeff r f) j z‖ ≤ C₁ := by
      have h := (hasSum_pow_smul_multiDegreePart hU hf1 hD hr hB hz one_pos le_rfl).2
      simp only [one_pow, one_smul] at h
      exact ⟨_, fun j => h.le_tsum j fun _ _ => norm_nonneg _⟩
    obtain ⟨C₂, hC₂⟩ : ∃ C₂, ∀ j, ‖((j.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 j z)‖ ≤ C₂ := by
      obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hU hf hD hball hzr
      have hb : ∀ j, ‖((j.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 j z)‖ ≤ C j := fun j => by
        have := hCb j ((𝔢).symm z) (by rw [Metric.mem_closedBall, dist_zero_right, hnorm])
        simpa [cliffordCoordinatesL2, cliffordCoordinates_apply] using this
      exact ⟨_, fun j => (hb j).trans (hC.le_tsum j fun i _ => (norm_nonneg _).trans (hb i))⟩
    have heq := eq_of_hasSum_pow_smul (V := EuclideanCliffordCoordinates (n + 1))
      (a := fun j => multiDegreePart (cauchyMultiCoeff r f) j z - ((j.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 j z))
      (b := 0) (k := 0) (ρ := 1) (C := C₁ + C₂) (r := 1) one_pos zero_le_one
      (fun j => by rw [one_pow, mul_one]; exact (norm_sub_le _ _).trans (add_le_add (hC₁ j) (hC₂ j)))
      (fun R hR hR1 => by
        have h1 := (hasSum_pow_smul_multiDegreePart hU hf1 hD hr hB hz hR hR1.le).1
        have h2 := htay (R • z) (by
          rw [euclideanNorm_smul, abs_of_pos hR]
          nlinarith [euclideanNorm_nonneg z])
        simp only [cliffordTaylorTerm_smul, map_smul, smul_comm ((_ : ℕ).factorial : ℝ)⁻¹] at h2
        simpa [smul_sub] using h1.sub h2)
    have := heq k
    simp only [ite_self] at this
    exact sub_eq_zero.1 this
  -- homogeneity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Real.sqrt 2 - 1) * r / (2 * (euclideanNorm x + 1)) := ⟨_, rfl⟩
  have hx0 := euclideanNorm_nonneg x
  have hs0 : 0 < s := hs ▸ div_pos (mul_pos (by linarith) hr) (by positivity)
  have hsx : euclideanNorm (s • x) < (Real.sqrt 2 - 1) * r := by
    rw [euclideanNorm_smul, abs_of_pos hs0, hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hc : 0 < (Real.sqrt 2 - 1) * r := mul_pos (by linarith) hr
    nlinarith
  have h := hsmall (s • x) hsx
  rw [multiDegreePart_smul, cliffordTaylorTerm_smul, map_smul, smul_comm] at h
  exact smul_right_injective _ (pow_ne_zero k hs0.ne') h

/-- **The coefficients of a homogeneous polynomial function are unique**: if `∑_{|α| = k} x^α aα = ∑_{|α| = k} x^α bα`
for every `x`, then `aα = bα` for `|α| = k`. -/
theorem eq_of_multiDegreePart_eq {a b : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)} {k : ℕ}
    (h : ∀ x, multiDegreePart a k x = multiDegreePart b k x) {α : Fin (n + 1) → ℕ} (hα : ∑ i, α i = k) :
    a α = b α := by
  classical
  funext s
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin (n + 1)) ℝ, P = ∑ β ∈ Finset.Nat.antidiagonalTuple (n + 1) k,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (a β s - b β s) := ⟨_, rfl⟩
  have heval : ∀ x, MvPolynomial.eval x P = MvPolynomial.eval x 0 := fun x => by
    have hx := congrFun (h x) s
    simp only [multiDegreePart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hP, map_sum, map_zero]
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i)),
      Finsupp.coe_equivFunOnFinite_symm]
    rw [← sub_eq_zero.2 hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by rw [monomialPow]; ring
  have hP0 : P = 0 := MvPolynomial.funext heval
  have hc := congrArg (fun q : MvPolynomial (Fin (n + 1)) ℝ => q.coeff (Finsupp.equivFunOnFinite.symm α)) hP0
  rw [hP, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_eq_single α (fun β _ hβ => by
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      exact fun h' => hβ (Finsupp.equivFunOnFinite.symm.injective h'))
      (fun h' => absurd (Finset.Nat.mem_antidiagonalTuple.2 hα) h'),
    MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
  exact sub_eq_zero.1 hc

/-- **Multiple Taylor series** [BDS82, 11.5.3 (iii), pp. 83–84], `n + 1 ≥ 2`: for `f` monogenic and `C²` on an open
set containing the ball `|y| < R`, there are coefficients `a_α` whose degree-`k` part `∑_{|α|=k} x^α a_α` is the
Taylor term `D^k f(0)(x, …, x)/k!` — the multiple Taylor series of `f` at `0` — and the series `∑_α x^α a_α`
converges absolutely to `f(x)` for `|x| < (√2 − 1) R`, in coordinates. -/
theorem exists_hasSum_monomialPow_smul (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) (hD : EqOn (smoothDirac f) 0 U) {R : ℝ} (hR : 0 < R)
    (hB : euclideanBall 0 R ⊆ U) :
    ∃ a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1),
      (∀ k x, multiDegreePart a k x = ((k.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm f 0 k x)) ∧
      ∀ x, euclideanNorm x < (Real.sqrt 2 - 1) * R →
        HasSum (fun α => monomialPow α x • a α) (𝔈 (f x)) ∧ Summable fun α => ‖monomialPow α x • a α‖ := by
  have hsub : ∀ {r : ℝ}, r < R → euclideanClosedBall 0 r ⊆ U := fun hr y hy =>
    hB (show euclideanNorm (y - 0) < R from lt_of_le_of_lt hy hr)
  have hid := fun {r : ℝ} (hr0 : 0 < r) (hr : r < R) =>
    multiDegreePart_cauchyMultiCoeff hn hU hf hD hr0 (hsub hr)
  refine ⟨cauchyMultiCoeff (R / 2) f, hid (by positivity) (by linarith), fun x hx => ?_⟩
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx0 := euclideanNorm_nonneg x
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (euclideanNorm x / (Real.sqrt 2 - 1) + R) / 2 := ⟨_, rfl⟩
  have hq : euclideanNorm x / (Real.sqrt 2 - 1) < R := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hr0 : 0 < r := by
    rw [hr]; have : 0 ≤ euclideanNorm x / (Real.sqrt 2 - 1) := div_nonneg hx0 (by linarith)
    linarith
  have hrR : r < R := by rw [hr]; linarith
  have hxr : euclideanNorm x < (Real.sqrt 2 - 1) * r := by
    have h1 : euclideanNorm x / (Real.sqrt 2 - 1) < r := by rw [hr]; linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have heq : cauchyMultiCoeff r f = cauchyMultiCoeff (R / 2) f := by
    funext α
    exact eq_of_multiDegreePart_eq (k := ∑ i, α i)
      (fun x => by rw [hid hr0 hrR, hid (by positivity) (by linarith)]) rfl
  rw [← heq]
  exact hasSum_monomialPow_smul_cauchyMultiCoeff_of_monogenic hU (hf.of_le (by norm_num)) hD hr0 (hsub hrR) hxr

/-- **The multiple Laurent series** [BDS82, 12.2.3, pp. 92–93]: for `f` monogenic and `C¹` on an open set containing
the closed annulus `R₁ ≤ |y| ≤ R₂`, and `(√2 + 1) R₁ < |x| < (√2 − 1) R₂` (that is, `R₁ < (√2 − 1)|x|`),
`f(x) = ∑_α x^α a_α + ∑_p W_p(x) μ_p`, both series absolutely convergent, in coordinates: the first the multiple series
of the Cauchy integral over the outer sphere, the second that over the inner one. -/
theorem eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hsub : euclideanClosedAnnulus 0 R₁ R₂ ⊆ U)
    {x : EuclideanPoint (n + 1)} (h₁ : R₁ < (Real.sqrt 2 - 1) * euclideanNorm x)
    (h₂ : euclideanNorm x < (Real.sqrt 2 - 1) * R₂) :
    Summable (fun α => ‖monomialPow α x • cauchyMultiCoeff R₂ f α‖) ∧
      Summable (fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • laurentMoment R₁ f p‖) ∧
      𝔈 (f x) = ∑' α, monomialPow α x • cauchyMultiCoeff R₂ f α +
        ∑' p, kerCoef p.1 (euclideanNorm x) x p.2 • laurentMoment R₁ f p := by
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx0 := euclideanNorm_nonneg x
  have hxR₁ : R₁ < euclideanNorm x := by nlinarith
  have hxR₂ : euclideanNorm x < R₂ := by nlinarith
  have hR₂ : 0 < R₂ := by linarith
  have hsph : ∀ {r : ℝ}, 0 < r → (r = R₁ ∨ r = R₂) → Continuous fun u : unitSphere (n + 1) => 𝔈 (f (r • 𝔢 u)) :=
    fun hr hr' => hf.continuousOn.comp_continuous (((𝔢).continuous.comp continuous_subtype_val).fun_const_smul _)
      fun u => hsub (by
        change R₁ ≤ euclideanNorm (_ - 0) ∧ euclideanNorm (_ - 0) ≤ R₂
        rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hr.le]
        rcases hr' with rfl | rfl <;> constructor <;> linarith)
  obtain ⟨hin, hin'⟩ := hasSum_monomialPow_smul_cauchyMultiCoeff hR₂ (hsph hR₂ (Or.inr rfl)) h₂
  obtain ⟨hout, hout'⟩ := hasSum_kerCoef_smul_laurentMoment hR₁ (hsph hR₁ (Or.inl rfl)) h₁
  refine ⟨hin', hout', ?_⟩
  have hc := ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub (c := 0) hR₁
    (show x ∈ euclideanAnnulus 0 R₁ R₂ by
      change R₁ < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < R₂
      rw [sub_zero]; exact ⟨hxR₁, hxR₂⟩) hU hsub hf hD
  rw [hin.tsum_eq, hout.tsum_eq, ← sub_eq_add_neg, hc, cliffordCoordinates_apply]

end Coefficients

end CliffordAnalysis
