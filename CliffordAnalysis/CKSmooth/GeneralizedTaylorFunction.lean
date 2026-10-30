/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AbelLemma
public import CliffordAnalysis.Spherical.Restriction

/-!
# The generalized CK extension of `A₀(x₀) Pₖ(x)`

[DSS92, II.5.1, Theorem 5.1.1, pp. 265–267], for a one-dimensional axis, read in the `(x₀, x)`
model. For `Pₖ` homogeneous monogenic of degree `k` and a real power series `A₀(x₀) = ∑ₛ cₛ (x₀ − t₀)ˢ`,
the generalized CK extension of `A₀(x₀) Pₖ(x)` is

`f(x₀, x) = ∑ₛ cₛ (s!/Pₖ(s)) CK(xˢ Pₖ)(x₀ − t₀, x)`   (`generalizedTaylorFunctionSeries`),

`Pₖ(s) = κ(1) ⋯ κ(s)`: the CK extension of `xˢ Pₖ` from `x₀ = 0` has the term `x₀ˢ Pₖ(x)` with
coefficient `Pₖ(s)/s!` (`abelCoeff_self_ge_one`), so `(s!/Pₖ(s)) CK(xˢ Pₖ) = x₀ˢ Pₖ + x(⋯)` is the
generalized CK extension of `x₀ˢ Pₖ`. For `n ≥ 1` and `∑ₛ |cₛ| rˢ < ∞` whenever `r < R`, `f` is
monogenic on `|x₀ − t₀| + |x| < R` (`smoothCKMonogenicOnNhd_generalizedTaylorFunctionSeries`, by
Abel's lemma, the factors `s!/Pₖ(s)` being at most `1`), and `A₀` is its Taylor coefficient:
`lim_{ρ → 0+} ρ^{−k} f(x₀, ρξ) = A₀(x₀) Pₖ(ξ)` (`tendsto_generalizedTaylorFunctionSeries`), the
source's `Pₖ(ξ) A₀(y) = lim_{ρ→0} ρ^{−k} f(ρξ, y)`.

The source works in `ℝ^m = ℝ^p × ℝ^q` with the Dirac operator `∂_x + ∂_y` and Clifford-valued
coefficients, and writes the series as `∑ₗ xˡ Pₖ(x) Aₗ(y)` with `Aₗ` derived from `A₀` by `∂_y`, and
its sum through Bessel functions of `|x| Δ_y^{1/2}`
(`CKSmooth/GeneralizedTaylorFunctionBessel.lean`); here `q = 1`, the operator is `∂₀ + D`, `cₛ` are
real, and the series is summed over `s` rather than `l`. The uniqueness of `(Aₗ)` is, for
polynomials, `sum_eq_generalizedCKExtension` (`Polynomial/GeneralizedCK.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `κ(t) ≥ t`, `n ≥ 1`. -/
theorem le_positionPowerDiracConstant (hn : n ≠ 0) (k t : ℕ) :
    (t : ℝ) ≤ positionPowerDiracConstant n k t := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  unfold positionPowerDiracConstant
  split_ifs <;> linarith

/-- **The coefficient of `x₀ˢ Pₖ` in `CK(xˢ Pₖ)` is `Pₖ(s)/s! ≥ 1`**, `n ≥ 1`. -/
theorem abelCoeff_self_ge_one (hn : n ≠ 0) (k s : ℕ) : 1 ≤ abelCoeff n k s s := by
  rw [abelCoeff, le_div_iff₀ (by positivity), one_mul, ← Nat.descFactorial_self,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    fun i _ => le_positionPowerDiracConstant hn k (s - i)

/-- The coefficients `cₛ s!/Pₖ(s)` of the series. -/
def generalizedTaylorFunctionCoeff (n k : ℕ) (c : ℕ → ℝ) (s : ℕ) : ℝ := c s / abelCoeff n k s s

theorem abs_generalizedTaylorFunctionCoeff_le (hn : n ≠ 0) (k : ℕ) (c : ℕ → ℝ) (s : ℕ) :
    |generalizedTaylorFunctionCoeff n k c s| ≤ |c s| := by
  have h := abelCoeff_self_ge_one hn k s
  rw [generalizedTaylorFunctionCoeff, abs_div, abs_of_pos (show 0 < abelCoeff n k s s by linarith)]
  exact div_le_self (abs_nonneg _) h

/-- **The generalized CK extension of `A₀(x₀) M(x)`**, `A₀(x₀) = ∑ₛ cₛ (x₀ − t₀)ˢ`:
`∑ₛ cₛ (s!/Pₖ(s)) CK(xˢ M)(x₀ − t₀, x)`. -/
def generalizedTaylorFunctionSeries (k : ℕ) (M : CliffordPolynomial n) (t₀ : ℝ) (c : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  abelSeries M (generalizedTaylorFunctionCoeff n k c) (p.1 - t₀, p.2)

/-- **The generalized CK extension of `A₀(x₀) Pₖ(x)` is monogenic** [DSS92, II.5.1, Theorem 5.1.1,
p. 265], `n ≥ 1`: on `|x₀ − t₀| + |x| < R` when `∑ₛ |cₛ| rˢ < ∞` for every `r < R`. -/
theorem smoothCKMonogenicOnNhd_generalizedTaylorFunctionSeries (hn : n ≠ 0) {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s) :
    SmoothCKMonogenicOnNhd (generalizedTaylorFunctionSeries k M t₀ c)
        {p | |p.1 - t₀| + euclideanNorm p.2 < R} := by
  have hd : ∀ r, 0 ≤ r → r < R → Summable fun s => |generalizedTaylorFunctionCoeff n k c s| *
      r ^ s :=
    fun r hr hrR => Summable.of_nonneg_of_le (fun s => by positivity)
      (fun s => mul_le_mul_of_nonneg_right (abs_generalizedTaylorFunctionCoeff_le hn k c s)
          (pow_nonneg hr _))
      (hc r hr hrR)
  have hA := smoothCKMonogenicOnNhd_abelSeries hn hM hmono hd
  intro p hp
  have h := (hA (p - (t₀, 0)) (by simpa using hp)).comp_sub (a := (t₀, 0))
  convert h using 2 with q
  rw [generalizedTaylorFunctionSeries, show q - ((t₀, 0) : ℝ × EuclideanPoint n) =
      (q.1 - t₀, q.2) from
    Prod.ext rfl (sub_zero _)]

/-- `CK(xˢ M)` at `(u, ρξ)`: `ρᵏ ∑ᵢ (coefficient) uⁱ ρ^{s−i} ξ^{s−i} M(ξ)`. -/
theorem abelTerm_smul {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (s : ℕ) (u ρ : ℝ) (ξ : EuclideanPoint n) :
    abelTerm M s (u, ρ • ξ) = ρ ^ k • ∑ i ∈ Finset.range (s + 1), abelCoeff n k s i •
      (u ^ i • (ρ ^ (s - i) • (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ ^ (s - i) *
        cliffordPolynomialRealize n M ξ))) := by
  rw [abelTerm_eq hM hmono, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, smul_pow, cliffordPolynomialRealize_smul_of_mem_homogeneous hM,
    smul_mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **`A₀` is the Taylor coefficient of its generalized CK extension** [DSS92, II.5.1,
Theorem 5.1.1, p. 265], `n ≥ 1`: for `|x₀ − t₀| < R` and every `ξ`,
`ρ^{−k} f(x₀, ρξ) → A₀(x₀) M(ξ)` as `ρ → 0+`, in coordinates. -/
theorem tendsto_generalizedTaylorFunctionSeries (hn : n ≠ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s) {x₀ : ℝ}
    (hx₀ : |x₀ - t₀| < R) (ξ : EuclideanPoint n) :
    Tendsto (fun ρ : ℝ => (ρ ^ k)⁻¹ • 𝔈 (generalizedTaylorFunctionSeries k M t₀ c (x₀, ρ • ξ)))
        (𝓝[>] 0)
      (𝓝 ((∑' s, c s * (x₀ - t₀) ^ s) • 𝔈 (cliffordPolynomialRealize n M ξ))) := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set u := x₀ - t₀
  set v := cliffordPolynomialRealize n M ξ
  set d := generalizedTaylorFunctionCoeff n k c
  set cc := 2 * k + n - 1
  set w : ℕ → EuclideanCliffordCoordinates n := fun b =>
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ ^ b * v)
  -- the rescaled terms, polynomials in `ρ`
  set T : ℕ → ℝ → EuclideanCliffordCoordinates n := fun s ρ =>
    ∑ i ∈ Finset.range (s + 1), (d s * abelCoeff n k s i * u ^ i * ρ ^ (s - i)) • w (s - i)
  -- a radius `ρ₀ > 0` with `|u| + ρ₀ |ξ| < R`
  have hR : 0 < R := (abs_nonneg u).trans_lt hx₀
  set ρ₀ := (R - |u|) / (2 * (euclideanNorm ξ + 1))
  have hξ := euclideanNorm_nonneg ξ
  have hρ₀ : 0 < ρ₀ := div_pos (by linarith) (by positivity)
  have hρ₀ξ : ρ₀ * euclideanNorm ξ ≤ (R - |u|) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg u]
  have hρξ0 : 0 ≤ ρ₀ * euclideanNorm ξ := mul_nonneg hρ₀.le hξ
  set r₁ := (|u| + ρ₀ * euclideanNorm ξ + R) / 2
  have hr₁ : 0 < r₁ := by simp only [r₁]; linarith [abs_nonneg u]
  have hle : |u| + ρ₀ * euclideanNorm ξ ≤ r₁ := by simp only [r₁]; linarith
  have hr₁lt : r₁ < R := by simp only [r₁]; linarith
  have hr₁R : r₁ < (r₁ + R) / 2 := by linarith
  have hsum := summable_pow_mul_of_lt hr₁ hr₁R (hc _ (by linarith) (by linarith)) cc
  set B : ℕ → ℝ := fun s => K * ‖𝔈 v‖ * (((s + cc : ℕ) : ℝ) ^ cc * (|c s| * r₁ ^ s))
  have hB : Summable B := hsum.mul_left (K * ‖𝔈 v‖)
  have hbound : ∀ s, ∀ ρ ∈ Set.Icc (-ρ₀) ρ₀, ‖T s ρ‖ ≤ B s := by
    intro s ρ hρ
    have hρa : |ρ| ≤ ρ₀ := abs_le.2 hρ
    have hds := abs_generalizedTaylorFunctionCoeff_le hn k c s
    have hKv : 0 ≤ K * ‖𝔈 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hterm : ∀ i ∈ Finset.range (s + 1),
        ‖(d s * abelCoeff n k s i * u ^ i * ρ ^ (s - i)) • w (s - i)‖ ≤
          |c s| * (((s + cc : ℕ) : ℝ) ^ cc * K * ‖𝔈 v‖) *
            ((s.choose i : ℝ) * |u| ^ i * (ρ₀ * euclideanNorm ξ) ^ (s - i)) := by
      intro i hi
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg
        (abelCoeff_nonneg k s i), abs_pow, abs_pow]
      have h1 : ‖w (s - i)‖ ≤ K * euclideanNorm ξ ^ (s - i) * ‖𝔈 v‖ :=
        norm_ι_pow_mul_le hK hKx ξ v (s - i)
      have h2 := abelCoeff_le hn k his
      have h3 : |ρ| ^ (s - i) * euclideanNorm ξ ^ (s - i) ≤ (ρ₀ * euclideanNorm ξ) ^ (s - i) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρa _) (by positivity)
      calc |d s| * abelCoeff n k s i * |u| ^ i * |ρ| ^ (s - i) * ‖w (s - i)‖
          ≤ |c s| * (((s + cc : ℕ) : ℝ) ^ cc * s.choose i) * |u| ^ i * |ρ| ^ (s - i) *
              (K * euclideanNorm ξ ^ (s - i) * ‖𝔈 v‖) := by
            gcongr
            exact abelCoeff_nonneg k s i
        _ = |c s| * (((s + cc : ℕ) : ℝ) ^ cc * K * ‖𝔈 v‖) * ((s.choose i : ℝ) * |u| ^ i *
              (|ρ| ^ (s - i) * euclideanNorm ξ ^ (s - i))) := by ring
        _ ≤ _ := by gcongr
    calc ‖T s ρ‖ ≤ ∑ i ∈ Finset.range (s + 1), |c s| * (((s + cc : ℕ) : ℝ) ^ cc * K * ‖𝔈 v‖) *
          ((s.choose i : ℝ) * |u| ^ i * (ρ₀ * euclideanNorm ξ) ^ (s - i)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = |c s| * (((s + cc : ℕ) : ℝ) ^ cc * K * ‖𝔈 v‖) * (|u| + ρ₀ * euclideanNorm ξ) ^ s := by
          rw [← Finset.mul_sum, add_pow]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ |c s| * (((s + cc : ℕ) : ℝ) ^ cc * K * ‖𝔈 v‖) * r₁ ^ s := by
          gcongr
      _ = B s := by simp only [B]; ring
  -- the limit function is continuous at `0`
  have hcont : ContinuousOn (fun ρ => ∑' s, T s ρ) (Set.Icc (-ρ₀) ρ₀) := by
    refine continuousOn_tsum (fun s => ?_) hB hbound
    refine (Continuous.continuousOn ?_)
    simp only [T]
    fun_prop
  have hat : ContinuousAt (fun ρ => ∑' s, T s ρ) 0 :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) hρ₀)
  -- its value at `0`
  have hcs : Summable fun s => c s * u ^ s :=
    Summable.of_norm_bounded (g := fun s => |c s| * r₁ ^ s) (hc _ hr₁.le hr₁lt) fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
        (abs_nonneg _)
  have h0 : ∑' s, T s 0 = (∑' s, c s * u ^ s) • 𝔈 v := by
    rw [← hcs.tsum_smul_const]
    refine tsum_congr fun s => ?_
    simp only [T]
    rw [Finset.sum_eq_single s]
    · have h := abelCoeff_self_ge_one hn k s
      simp only [Nat.sub_self, pow_zero, mul_one, w, one_mul, d, generalizedTaylorFunctionCoeff]
      congr 1
      field_simp
    · intro i hi his
      have : 0 < s - i := by have := Finset.mem_range.mp hi; omega
      simp [zero_pow this.ne']
    · intro h; exact absurd (Finset.self_mem_range_succ s) h
  rw [← h0]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hat.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : ρ ≠ 0 := (Set.mem_Ioi.mp hρ).ne'
  simp only [generalizedTaylorFunctionSeries, abelSeries, LinearEquiv.apply_symm_apply]
  rw [← tsum_const_smul'']
  refine tsum_congr fun s => ?_
  simp only [T, w]
  rw [abelTerm_smul hM hmono, map_smul, map_sum, smul_comm, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hρ'), mul_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul]

end CliffordAnalysis
