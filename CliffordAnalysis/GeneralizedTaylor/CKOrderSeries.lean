/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKOrderAnalytic
public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientTube
public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionals
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# The generalized CK extension of order `k` as a series in the derivatives of `φ`

[DSS92, II.5.4, proof of Theorem 5.4.2, p. 276; II.5.3, (5.3), p. 274], in the `(x₀, x)` model.
For `φ` given near a point by a power series `∑ₘ aₘ (x₀ − t₀)ᵐ`, the extension
`GCK_k[φ Pₖ] = ∑ₘ aₘ GCK_k[(x₀ − t₀)ᵐ Pₖ]` of `GeneralizedTaylor/CKOrderAnalytic.lean` is the series
`∑_j φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)`, which no longer refers to the centre `t₀`. Extensions about
different centres therefore agree where both are defined, and glue:

* `descFactorial_mul_pow_le`, `summable_descFactorial_mul_pow` — `m(m − 1)⋯(m − j + 1) sᵐ⁻ʲ εʲ
  ≤ j! (s + ε)ᵐ`, so the derived series converge on the same interval.
* `iteratedDeriv_eq_tsum_descFactorial` — **termwise differentiation**: `φ⁽ʲ⁾(t) =
  ∑ₘ aₘ m(m − 1)⋯(m − j + 1) (t − t₀)ᵐ⁻ʲ` for `|t − t₀| < r`.
* `abs_iteratedDeriv_le_of_tsum` — **the Cauchy estimate** `|φ⁽ʲ⁾(t)| ≤ j! ε⁻ʲ ∑ₘ |aₘ| (s + ε)ᵐ`
  for `|t − t₀| ≤ s`, `s + ε < r`.
* `continuousAt_iteratedDeriv_of_tsum` — the derivatives are continuous on the interval.
* `generalizedCKOrderSeries`, `generalizedCKOrderSeriesRight` — `∑_j φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)`, summed
  in coordinates, and its reverse.
* `hasSum_generalizedCKOrderAnalytic` — **the two series agree**: on the region
  `|x₀ − t₀| + ‖𝕄‖ |x| < r`, `∑_j φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)` converges to `GCK_k[φ Pₖ]`, by exchanging
  the double series; `generalizedCKOrderSeries_eq_generalizedCKOrderAnalytic`,
  `generalizedCKOrderSeriesRight_eventuallyEq`.
* `smoothCKRightDirac_congr_of_eventuallyEq` — `∂₀ + D_r` only sees the germ.
* `contDiffOn_ckCoordinates_generalizedCKOrderSeriesRight`,
  `smoothCKRightDirac_generalizedCKOrderSeriesRight` — **`ψ = T_k⁻¹(φ)` for `φ` analytic about
  several centres**: `∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ` is smooth and right monogenic on the union of the regions
  of the centres.
* `generalizedCKSeriesEvenCoeff`, `generalizedCKSeriesOddCoeff`,
  `generalizedCKOrderSeriesRight_smul_unit` — on the sphere `{t} × S_ρ`,
  `ψ(t, ρξ) = ρᵏ (A_ρ(t) P̃ₖ(ξ) + B_ρ(t) P̃ₖ(ξ) ξ)` with the real series
  `A_ρ = ∑_{j even} ρʲ (−1)^{j/2} φ⁽ʲ⁾/Π_j` and `B_ρ` its odd counterpart.

## Deviations from the source

The source takes `φ` analytic on a neighbourhood of `K` and `ψ = T_k⁻¹(φ)` without further comment;
here the analytic germ is given by power series about centres `tᵢ`, the extension about each centre
is the one of `GeneralizedTaylor/CKOrderAnalytic.lean`, and the extension used is the series in the
derivatives of `φ`, which equals each of them on its region.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Power series in one variable -/

section PowerSeries

theorem descFactorial_mul_pow_le (m j : ℕ) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    (m.descFactorial j : ℝ) * s ^ (m - j) * ε ^ j ≤ j.factorial * (s + ε) ^ m := by
  rcases le_or_gt j m with hjm | hjm
  · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_comm s ε, add_pow]
    have h := Finset.single_le_sum (f := fun l => ε ^ l * s ^ (m - l) * (m.choose l : ℝ))
      (fun l _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hjm))
    calc (m.choose j : ℝ) * (s ^ (m - j) * ε ^ j) = ε ^ j * s ^ (m - j) * (m.choose j : ℝ) := by
          ring
      _ ≤ _ := h
  · rw [Nat.descFactorial_of_lt hjm]
    simp only [Nat.cast_zero, zero_mul]
    positivity

variable {r t₀ : ℝ} {a : ℕ → ℝ}

theorem summable_descFactorial_mul_pow
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) (j : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) :
    Summable fun m => |a m| * ((m.descFactorial j : ℝ) * s ^ (m - j)) := by
  set ε := (r - s) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((ha (s + ε) (by positivity) (by rw [hεdef]; linarith)).mul_left (j.factorial / ε ^ j))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h := descFactorial_mul_pow_le m j hs hε.le
  calc |a m| * ((m.descFactorial j : ℝ) * s ^ (m - j)) * ε ^ j =
        |a m| * ((m.descFactorial j : ℝ) * s ^ (m - j) * ε ^ j) := by ring
    _ ≤ |a m| * (j.factorial * (s + ε) ^ m) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = j.factorial * (|a m| * (s + ε) ^ m) := by ring

theorem iteratedDeriv_mul_sub_pow (c t₀ : ℝ) (m i : ℕ) (y : ℝ) :
    iteratedDeriv i (fun y => c * (y - t₀) ^ m) y =
      c * ((m.descFactorial i : ℝ) * (y - t₀) ^ (m - i)) := by
  rw [iteratedDeriv_const_mul_field]
  congr 1
  have h := congrFun (iteratedDeriv_comp_sub_const (n := i) (s := t₀) (f := fun y : ℝ => y ^ m)) y
  rw [h, iteratedDeriv_pow]

/-- **Termwise differentiation of a power series**: `φ⁽ʲ⁾(t) = ∑ₘ aₘ m(m − 1)⋯(m − j + 1)
(t − t₀)ᵐ⁻ʲ` for `|t − t₀| < r`, if `φ = ∑ₘ aₘ (· − t₀)ᵐ` there. -/
theorem iteratedDeriv_eq_tsum_descFactorial
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) {φ : ℝ → ℝ}
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m) (j : ℕ) {t : ℝ}
    (ht : |t - t₀| < r) :
    iteratedDeriv j φ t = ∑' m, a m * ((m.descFactorial j : ℝ) * (t - t₀) ^ (m - j)) := by
  set B := ball t₀ r with hBdef
  have hB : IsOpen B := isOpen_ball
  have hmemB : ∀ {y}, y ∈ B ↔ |y - t₀| < r := by simp [hBdef, Real.dist_eq]
  have htB : t ∈ B := hmemB.2 ht
  have hev : φ =ᶠ[𝓝 t] fun y => ∑' m, a m * (y - t₀) ^ m :=
    Filter.eventually_of_mem (hB.mem_nhds htB) fun y hy => hφ y (hmemB.1 hy)
  have hdw : ∀ m i, ∀ y ∈ B, iteratedDerivWithin i (fun y => a m * (y - t₀) ^ m) B y =
      a m * ((m.descFactorial i : ℝ) * (y - t₀) ^ (m - i)) := fun m i y hy => by
    rw [iteratedDerivWithin_of_isOpen hB hy, iteratedDeriv_mul_sub_pow]
  rw [hev.iteratedDeriv_eq, ← iteratedDerivWithin_of_isOpen hB htB,
    iteratedDerivWithin_tsum (f := fun m y => a m * (y - t₀) ^ m) j hB htB]
  · exact tsum_congr fun m => hdw m j t htB
  · intro y hy
    refine Summable.of_norm_bounded (ha _ (abs_nonneg _) (hmemB.1 hy)) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  · intro i _ _
    refine SummableLocallyUniformlyOn_of_locally_bounded hB fun K hKB hK => ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, summable_zero, fun _ _ hk => hk.elim⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
    refine ⟨_, summable_descFactorial_mul_pow ha i (abs_nonneg (y₀ - t₀)) (hmemB.1 (hKB hy₀)),
      fun m y hy => ?_⟩
    rw [hdw m i y (hKB hy), Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have hy' : |y - t₀| ≤ |y₀ - t₀| := hmax hy
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hy' _) (by positivity)) (abs_nonneg _)
  · intro m i y _ hy
    have h : iteratedDerivWithin i (fun y => a m * (y - t₀) ^ m) B =ᶠ[𝓝 y]
        fun y => a m * ((m.descFactorial i : ℝ) * (y - t₀) ^ (m - i)) :=
      Filter.eventually_of_mem (hB.mem_nhds hy) fun z hz => hdw m i z hz
    exact ((by fun_prop : Differentiable ℝ fun y : ℝ =>
      a m * ((m.descFactorial i : ℝ) * (y - t₀) ^ (m - i))) y).congr_of_eventuallyEq h

/-- **The Cauchy estimate**: `|φ⁽ʲ⁾(t)| ≤ j! ε⁻ʲ ∑ₘ |aₘ| (s + ε)ᵐ` for `|t − t₀| ≤ s`,
`s + ε < r`. -/
theorem abs_iteratedDeriv_le_of_tsum
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) {φ : ℝ → ℝ}
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m) (j : ℕ) {t s ε : ℝ}
    (hts : |t - t₀| ≤ s) (hε : 0 < ε) (hsr : s + ε < r) :
    |iteratedDeriv j φ t| ≤ j.factorial / ε ^ j * ∑' m, |a m| * (s + ε) ^ m := by
  have hs : 0 ≤ s := (abs_nonneg _).trans hts
  rw [iteratedDeriv_eq_tsum_descFactorial ha hφ j (by linarith)]
  have hsum := summable_descFactorial_mul_pow ha j hs (by linarith)
  have hsum' : Summable fun m => ‖a m * ((m.descFactorial j : ℝ) * (t - t₀) ^ (m - j))‖ :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hts _) (by positivity)) (abs_nonneg _)) hsum
  have hsε : Summable fun m => |a m| * (s + ε) ^ m := ha _ (by positivity) hsr
  rw [← tsum_mul_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum').trans (Summable.tsum_le_tsum (fun m => ?_) hsum'
    (hsε.mul_left _))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h := descFactorial_mul_pow_le m j hs hε.le
  calc |a m| * ((m.descFactorial j : ℝ) * |t - t₀| ^ (m - j)) * ε ^ j
      ≤ |a m| * ((m.descFactorial j : ℝ) * s ^ (m - j)) * ε ^ j := by gcongr
    _ = |a m| * ((m.descFactorial j : ℝ) * s ^ (m - j) * ε ^ j) := by ring
    _ ≤ |a m| * (j.factorial * (s + ε) ^ m) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = j.factorial * (|a m| * (s + ε) ^ m) := by ring

/-- The derivatives of a power series are continuous inside its interval. -/
theorem continuousAt_iteratedDeriv_of_tsum
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) {φ : ℝ → ℝ}
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m) (j : ℕ) {t : ℝ}
    (ht : |t - t₀| < r) : ContinuousAt (iteratedDeriv j φ) t := by
  set s := (|t - t₀| + r) / 2 with hsdef
  have hs : 0 ≤ s := by rw [hsdef]; have := abs_nonneg (t - t₀); linarith
  have hsr : s < r := by rw [hsdef]; linarith
  have hts : |t - t₀| < s := by rw [hsdef]; linarith
  set I := Icc (t₀ - s) (t₀ + s) with hIdef
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith [neg_abs_le (t - t₀)])
    (by linarith [le_abs_self (t - t₀)])
  have hmemI : ∀ y ∈ I, |y - t₀| ≤ s := fun y hy => abs_le.2 ⟨by linarith [hy.1], by
    linarith [hy.2]⟩
  have hc : ContinuousOn (fun y => ∑' m, a m * ((m.descFactorial j : ℝ) * (y - t₀) ^ (m - j)))
      I := by
    refine continuousOn_tsum (fun m => by fun_prop) (summable_descFactorial_mul_pow ha j hs hsr)
      fun m y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hmemI y hy) _) (by positivity)) (abs_nonneg _)
  refine (hc.continuousAt hI).congr (Filter.eventually_of_mem hI fun y hy => ?_)
  exact (iteratedDeriv_eq_tsum_descFactorial ha hφ j ((hmemI y hy).trans_lt hsr)).symm

end PowerSeries

/-! ## The extension as a series in the derivatives -/

section Series

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`GCK_k[φ Pₖ] = ∑_j φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)`**, summed in coordinates. -/
def generalizedCKOrderSeries (n k : ℕ) (P : CliffordPolynomial n) (φ : ℝ → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∑' j, (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) •
      euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPositionPower j P) p.2))

/-- Its reverse `∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ`, the source's `ψ = T_k⁻¹(φ)`. -/
def generalizedCKOrderSeriesRight (n k : ℕ) (P : CliffordPolynomial n) (φ : ℝ → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.reverse (generalizedCKOrderSeries n k P φ p)

variable {k : ℕ} {P : CliffordPolynomial n} {r t₀ : ℝ} {a : ℕ → ℝ} {φ : ℝ → ℝ}

/-- **The two series agree** on the region `|x₀ − t₀| + ‖𝕄‖ |x| < r`: if `φ = ∑ₘ aₘ (· − t₀)ᵐ`
on `|t − t₀| < r`, then `∑_j φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)` converges to `∑ₘ aₘ GCK_k[(x₀ − t₀)ᵐ Pₖ]`. -/
theorem hasSum_generalizedCKOrderAnalytic (hn : 0 < n)
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ generalizedCKRegion n t₀ r) :
    HasSum (fun j => (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) •
      𝔈 (cliffordPolynomialRealize n (polynomialPositionPower j P) p.2))
      (𝔈 (generalizedCKOrderAnalytic n k P t₀ a p)) := by
  set u := p.1 - t₀ with hu
  set b := ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖ with hb
  set K := ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ with hK
  set X : ℕ → EuclideanCliffordCoordinates n := fun j =>
    𝔈 (cliffordPolynomialRealize n (polynomialPositionPower j P) p.2) with hXdef
  have hp' : |u| + b < r := hp
  have hb0 : 0 ≤ b := by positivity
  have hu0 : |u| < r := by linarith
  have hX : ∀ j, ‖X j‖ ≤ b ^ j * K := fun j => by
    simp only [hXdef, cliffordPolynomialRealize_polynomialPositionPower]
    exact norm_coord_ι_pow_mul_le _ _ j
  set G : ℕ × ℕ → EuclideanCliffordCoordinates n := fun q =>
    (a q.1 * ((q.1.descFactorial q.2 : ℝ) * u ^ (q.1 - q.2)) /
        generalizedCKOrderConst n k q.2) • X q.2
    with hGdef
  set g : ℕ × ℕ → ℝ := fun q =>
    |a q.1| * ((q.1.choose q.2 : ℝ) * |u| ^ (q.1 - q.2) * b ^ q.2 * K) with hgdef
  have hGg : ∀ q, ‖G q‖ ≤ g q := fun ⟨m, j⟩ => by
    have hPi := generalizedCKOrderConst_pos hn k j
    have hfac := generalizedCKOrderConst_ge_factorial hn k j
    have hc : |a m * ((m.descFactorial j : ℝ) * u ^ (m - j)) / generalizedCKOrderConst n k j| ≤
        |a m| * ((m.choose j : ℝ) * |u| ^ (m - j)) := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hPi, Nat.abs_cast,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_le_iff₀ hPi]
      have h0 : (0 : ℝ) ≤ |a m| * ((m.choose j : ℝ) * |u| ^ (m - j)) := by positivity
      calc |a m| * ((j.factorial : ℝ) * (m.choose j) * |u| ^ (m - j))
          = (j.factorial : ℝ) * (|a m| * ((m.choose j : ℝ) * |u| ^ (m - j))) := by ring
        _ ≤ generalizedCKOrderConst n k j * (|a m| * ((m.choose j : ℝ) * |u| ^ (m - j))) :=
            mul_le_mul_of_nonneg_right hfac h0
        _ = _ := by ring
    simp only [hGdef, hgdef, norm_smul, Real.norm_eq_abs]
    calc _ ≤ |a m| * ((m.choose j : ℝ) * |u| ^ (m - j)) * (b ^ j * K) :=
          mul_le_mul hc (hX j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hg0 : 0 ≤ g := fun q => by simp only [hgdef, Pi.zero_apply]; positivity
  have hzero : ∀ m j, m < j → g (m, j) = 0 := fun m j hmj => by
    simp [hgdef, Nat.choose_eq_zero_of_lt hmj]
  have hrow : ∀ m, ∑' j, g (m, j) = |a m| * K * (b + |u|) ^ m := fun m => by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun j hj => hzero m j (by
      simp only [Finset.mem_range, not_lt] at hj; omega)), add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hgdef]; ring
  have hgs : Summable g := by
    refine (summable_prod_of_nonneg hg0).2 ⟨fun m => summable_of_ne_finset_zero
      (s := Finset.range (m + 1)) fun j hj => hzero m j (by
        simp only [Finset.mem_range, not_lt] at hj; omega), ?_⟩
    simp only [hrow]
    exact ((ha (b + |u|) (by positivity) (by linarith)).mul_left K).congr fun m => by ring
  have hGs : Summable G := Summable.of_norm_bounded hgs hGg
  have hiter : ∀ m j, iteratedDeriv j (fun t => (t - t₀) ^ m) p.1 =
      (m.descFactorial j : ℝ) * u ^ (m - j) := fun m j => by
    have h := iteratedDeriv_mul_sub_pow 1 t₀ m j p.1
    simp only [one_mul] at h
    exact h
  have hrowG : ∀ m, a m • 𝔈 (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p) =
      ∑' j, G (m, j) := fun m => by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun j hj => by
      simp only [Finset.mem_range, not_lt] at hj
      simp [hGdef, Nat.descFactorial_of_lt (by omega : m < j)])]
    simp only [generalizedCKOrderPoly, map_sum, map_smul, Finset.smul_sum, smul_smul, hiter,
        hGdef, hXdef]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hcol : ∀ j, ∑' m, G (m, j) = (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) • X j :=
    fun j => by
      have hs : Summable fun m => a m * ((m.descFactorial j : ℝ) * u ^ (m - j)) :=
        Summable.of_norm_bounded (summable_descFactorial_mul_pow ha j (abs_nonneg u) hu0)
          fun m => by rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      simp only [hGdef]
      rw [Summable.tsum_smul_const (hs.div_const _), tsum_div_const,
        iteratedDeriv_eq_tsum_descFactorial ha hφ j hu0]
  have hsum : Summable fun j => ∑' m, G (m, j) := hGs.prod_symm.prod
  have heq : 𝔈 (generalizedCKOrderAnalytic n k P t₀ a p) = ∑' j, ∑' m, G (m, j) := by
    simp only [generalizedCKOrderAnalytic, LinearEquiv.apply_symm_apply]
    rw [tsum_congr hrowG]
    exact (Summable.tsum_comm (f := fun m j => G (m, j)) hGs).symm
  rw [heq]
  convert hsum.hasSum using 1
  exact funext fun j => (hcol j).symm

theorem generalizedCKOrderSeries_eq_generalizedCKOrderAnalytic (hn : 0 < n)
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ generalizedCKRegion n t₀ r) :
    generalizedCKOrderSeries n k P φ p = generalizedCKOrderAnalytic n k P t₀ a p := by
  rw [generalizedCKOrderSeries, (hasSum_generalizedCKOrderAnalytic (k := k) (P := P) hn ha hφ
      hp).tsum_eq,
    LinearEquiv.symm_apply_apply]

/-- Near a point of the region, `ψ` is the extension about `t₀`. -/
theorem generalizedCKOrderSeriesRight_eventuallyEq (hn : 0 < n)
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    (hφ : ∀ t, |t - t₀| < r → φ t = ∑' m, a m * (t - t₀) ^ m)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ generalizedCKRegion n t₀ r) :
    generalizedCKOrderSeriesRight n k P φ =ᶠ[𝓝 p] generalizedCKOrderAnalyticRight n k P t₀ a :=
  Filter.eventually_of_mem ((isOpen_generalizedCKRegion t₀ r).mem_nhds hp) fun q hq => by
    simp only [generalizedCKOrderSeriesRight, generalizedCKOrderAnalyticRight,
      generalizedCKOrderSeries_eq_generalizedCKOrderAnalytic hn ha hφ hq]

end Series

/-! ## Several centres -/

section Glue

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- `∂₀ + D_r` only sees the germ of its argument. -/
theorem smoothCKRightDirac_congr_of_eventuallyEq
    {F G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {p : ℝ × EuclideanPoint (n + 1)} (h : F =ᶠ[𝓝 p] G) :
    smoothCKRightDirac F p = smoothCKRightDirac G p := by
  obtain ⟨t, x⟩ := p
  have ht : Tendsto (fun y : EuclideanPoint (n + 1) => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have hx : (fun y => F (t, y)) =ᶠ[𝓝 x] fun y => G (t, y) := ht.eventually h
  simp only [smoothCKRightDirac]
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq h, smoothRightDirac_congr_of_eventuallyEq hx]

variable {k : ℕ} {P : CliffordPolynomial (n + 1)} {φ : ℝ → ℝ} {ι : Type*} {t₀ r : ι → ℝ}
  {a : ι → ℕ → ℝ}

theorem contDiffAt_ckCoordinates_generalizedCKOrderAnalyticRight
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {t₀ r : ℝ} {a : ℕ → ℝ}
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    {p : ℝ × EuclideanPoint (n + 1)} (hp : p ∈ generalizedCKRegion (n + 1) t₀ r) :
    ContDiffAt ℝ ∞ (ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a)) p := by
  have hmon := smoothCKMonogenicOnNhd_generalizedCKOrderAnalytic (t₀ := t₀) (Nat.succ_pos n) hP ha
  have he : ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a) =
      reverseCoordEquiv (n + 1) ∘ ckCoordinates (generalizedCKOrderAnalytic (n + 1) k P t₀ a) := by
    funext q
    simp only [ckCoordinates, generalizedCKOrderAnalyticRight, Function.comp_apply,
      euclideanCliffordCoordinateEquiv_reverse_eq]
  rw [he]
  exact (reverseCoordEquiv (n + 1)).contDiff.contDiffAt.comp p (hmon p hp).1

/-- **`ψ = T_k⁻¹(φ)` is smooth on the union of the regions**, for `φ` given about each centre
`tᵢ` by a power series converging on `|t − tᵢ| < rᵢ`. -/
theorem contDiffOn_ckCoordinates_generalizedCKOrderSeriesRight
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m) :
    ContDiffOn ℝ ∞ (ckCoordinates (generalizedCKOrderSeriesRight (n + 1) k P φ))
      (⋃ i, generalizedCKRegion (n + 1) (t₀ i) (r i)) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  have hev := generalizedCKOrderSeriesRight_eventuallyEq (k := k) (P := P) (Nat.succ_pos n) (ha i)
      (hφ i) hi
  have hev' : ckCoordinates (generalizedCKOrderSeriesRight (n + 1) k P φ) =ᶠ[𝓝 p]
      ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P (t₀ i) (a i)) :=
    hev.mono fun q hq => by simp only [ckCoordinates, hq]
  exact ((contDiffAt_ckCoordinates_generalizedCKOrderAnalyticRight hP (ha i)
      hi).congr_of_eventuallyEq
    hev').contDiffWithinAt

/-- **`ψ = T_k⁻¹(φ)` is right monogenic on the union of the regions.** -/
theorem smoothCKRightDirac_generalizedCKOrderSeriesRight
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m)
    {p : ℝ × EuclideanPoint (n + 1)} (hp : p ∈ ⋃ i, generalizedCKRegion (n + 1) (t₀ i) (r i)) :
    smoothCKRightDirac (generalizedCKOrderSeriesRight (n + 1) k P φ) p = 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  rw [smoothCKRightDirac_congr_of_eventuallyEq
    (generalizedCKOrderSeriesRight_eventuallyEq (k := k) (P := P) (Nat.succ_pos n) (ha i)
        (hφ i) hi)]
  exact smoothCKRightDirac_generalizedCKOrderAnalyticRight (Nat.succ_le_succ (Nat.zero_le n)) hP
      (ha i) hi

/-- The scalar coefficient of `P̃ₖ(ξ)` in `ρ^{−k} ψ(t, ρξ)`:
`∑_{j even} ρʲ (−1)^{j/2} φ⁽ʲ⁾(t)/Π_j`. -/
def generalizedCKSeriesEvenCoeff (n k : ℕ) (φ : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  ∑' j, ρ ^ j * (if Odd j then 0 else (-1) ^ (j / 2) *
      (iteratedDeriv j φ t / generalizedCKOrderConst n k j))

/-- The scalar coefficient of `P̃ₖ(ξ) ξ`: `∑_{j odd} ρʲ (−1)^{(j−1)/2} φ⁽ʲ⁾(t)/Π_j`. -/
def generalizedCKSeriesOddCoeff (n k : ℕ) (φ : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  ∑' j, ρ ^ j * (if Odd j then (-1) ^ (j / 2) * (iteratedDeriv j φ t /
      generalizedCKOrderConst n k j) else 0)

theorem summable_generalizedCKSeriesCoeff {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (hc : Summable fun j => ρ ^ j * |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j|) :
    (Summable fun j => ρ ^ j * (if Odd j then 0 else
      (-1) ^ (j / 2) * (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j))) ∧
    (Summable fun j => ρ ^ j * (if Odd j then
      (-1) ^ (j / 2) * (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) else 0)) := by
  constructor <;> refine Summable.of_norm_bounded hc fun j => ?_ <;>
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hρ] <;>
    refine mul_le_mul_of_nonneg_left ?_ (by positivity) <;>
    split_ifs <;> simp [abs_mul]

/-- **`ψ` on the spheres**: for `ρ ≥ 0`, `|ξ| = 1`, and both series summable,
`ψ(t, ρξ) = ρᵏ (A_ρ(t) P̃ₖ(ξ) + B_ρ(t) P̃ₖ(ξ) ξ)`. -/
theorem generalizedCKOrderSeriesRight_smul_unit (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ξ : EuclideanPoint (n + 1)) (hξ : euclideanSqNorm ξ = 1) (t : ℝ)
    (hs : Summable fun j => (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) •
      𝔈 (cliffordPolynomialRealize (n + 1) (polynomialPositionPower j P) (ρ • ξ)))
    (hc : Summable fun j => ρ ^ j * |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j|) :
    generalizedCKOrderSeriesRight (n + 1) k P φ (t, ρ • ξ) = ρ ^ k •
      (generalizedCKSeriesEvenCoeff (n + 1) k φ ρ t •
          CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P ξ) +
        generalizedCKSeriesOddCoeff (n + 1) k φ ρ t •
          (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P ξ) * ι₁ ξ)) := by
  set X := CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P ξ)
  set Y := CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P ξ) * ι₁ ξ
  obtain ⟨hA, hB⟩ := summable_generalizedCKSeriesCoeff (k := k) (φ := φ) hρ hc
  have hN : ∀ N, 𝔈 (generalizedCKOrderPolyRight (n + 1) k N P φ (t, ρ • ξ)) =
      ρ ^ k • (generalizedCKSphereEvenCoeff (n + 1) k N φ ρ t • 𝔈 X +
        generalizedCKSphereOddCoeff (n + 1) k N φ ρ t • 𝔈 Y) := fun N => by
    rw [generalizedCKOrderPolyRight_smul_unit hP ξ hξ t]
    simp only [map_smul, map_add, X, Y]
  have hpoly : ∀ N, 𝔈 (generalizedCKOrderPolyRight (n + 1) k N P φ (t, ρ • ξ)) =
      reverseCoordEquiv (n + 1) (∑ j ∈ Finset.range (N + 1),
        (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) •
          𝔈 (cliffordPolynomialRealize (n + 1) (polynomialPositionPower j P) (ρ • ξ))) :=
    fun N => by
      rw [generalizedCKOrderPolyRight, euclideanCliffordCoordinateEquiv_reverse_eq,
          generalizedCKOrderPoly, map_sum]
      simp only [map_smul]
  have hser : 𝔈 (generalizedCKOrderSeriesRight (n + 1) k P φ (t, ρ • ξ)) =
      reverseCoordEquiv (n + 1) (∑' j, (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) •
        𝔈 (cliffordPolynomialRealize (n + 1) (polynomialPositionPower j P) (ρ • ξ))) := by
    rw [generalizedCKOrderSeriesRight, euclideanCliffordCoordinateEquiv_reverse_eq,
        generalizedCKOrderSeries,
      LinearEquiv.apply_symm_apply]
  have h1 : Tendsto (fun N => 𝔈 (generalizedCKOrderPolyRight (n + 1) k N P φ (t, ρ • ξ))) atTop
      (𝓝 (𝔈 (generalizedCKOrderSeriesRight (n + 1) k P φ (t, ρ • ξ)))) := by
    simp only [hpoly, hser]
    exact ((reverseCoordEquiv (n + 1)).continuous.tendsto _).comp
      (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun N => 𝔈 (generalizedCKOrderPolyRight (n + 1) k N P φ (t, ρ • ξ))) atTop
      (𝓝 (ρ ^ k • (generalizedCKSeriesEvenCoeff (n + 1) k φ ρ t • 𝔈 X +
        generalizedCKSeriesOddCoeff (n + 1) k φ ρ t • 𝔈 Y))) := by
    simp only [hN]
    have hA' := hA.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hB' := hB.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact ((hA'.smul_const (𝔈 X)).add (hB'.smul_const (𝔈 Y))).const_smul (ρ ^ k)
  have h := tendsto_nhds_unique h1 h2
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  rw [h]
  simp only [map_smul, map_add]

end Glue

end CliffordAnalysis
