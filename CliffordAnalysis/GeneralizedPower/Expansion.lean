/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereTrace
public import CliffordAnalysis.CKSmooth.GeneralizedPower
public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.Harmonic.WeightedAlmansi

/-!
# Homogeneous functions as series of generalized powers

[DSS92, III.2.3, Theorem 2.3.3 and its proof, p. 325]: for `α ∈ ℝ` the source's set
`V_α = {p_{α,k,m} Pₖ(ω), q_{α,k,m} Pₖ(ω) : k ∈ ℕ, Pₖ ∈ M⁺(m; k)}` of the CK extensions of
`ρ^α Pₖ(ω)` and `ρ^α ω Pₖ(ω)`, `ρ = |x|`, `ω = x/ρ`, generates the monogenic functions homogeneous
of degree `α`: the CK extension of a function `f` real analytic on `ℝ^m ∖ {0}` and homogeneous of
degree `α` is a series of elements of `V_α`. In the library's normalization `Pₖ(x) = ρᵏ Pₖ(ω)`
these are `CK(|x|^{α−k} Aₖ)` (`innerGeneralizedPower (α − k)`) and `CK(x |x|^{α−k−1} Bₖ)`
(`outerGeneralizedPower (α − k − 1)`), `Aₖ, Bₖ ∈ M_k` (`CKSmooth/GeneralizedPower.lean`).

* `abs_generalizedPowerCoeff_le_choose`, `abs_realPowerSeries_sq_le` — **the hypergeometric
  coefficients are binomially bounded**: `|Aₗ| ≤ C(2l + N, N)` once `|γ|, |ν + γ − 2| ≤ N`, so on
  the cone `|x₀| = τ|x|` their series are at most `(1 − τ)^{−(N+1)}` (`∑ⱼ C(j + N, N) τʲ`).
* `norm_smoothAxialMul_generalizedPower_le`, `norm_smoothAxialMul_generalizedPowerOuter_le`,
  `norm_generalizedPowerExpansionTerm_le` — **the generalized powers uniformly in `k`**: with
  `|Aₖ(x)|, |Bₖ(x)| ≤ C rᵏ |x|ᵏ`, the `k`-th term is `O(k |x|^α (r/(1 − τ))ᵏ)`.
* `generalizedPowerCone`, `isPreconnected_generalizedPowerCone` — the cone `{|x₀| < c|x|}`,
  connected for `n ≥ 2`.
* `smoothCKMonogenicOnNhd_generalizedPowerExpansion`, `generalizedPowerExpansionTerm_zero_fst`,
  `hasSum_generalizedPowerExpansion_zero_fst` — **the series
  `∑ₖ (CK(|x|^{α−k} Aₖ) + CK(x |x|^{α−k−1} Bₖ))` converges locally uniformly on
  `|x₀| < (1 − r)|x|` to a monogenic function** (Weierstrass' theorem), which on `x₀ = 0` is
  `∑ₖ |x|^α (Aₖ(ω) + ω Bₖ(ω))`, `n ≥ 1`.
* `exists_generalizedPowerExpansion_of_homogeneous` — **Theorem 2.3.3**, `m = n + 1 ≥ 3`: for `f`
  homogeneous of degree `α` whose trace on the unit sphere is that of a function monogenic in an
  annulus about it, there are `Aₖ, Bₖ ∈ M_k` and `c > 0` such that the series converges and is
  monogenic on `|x₀| < c|x|`, equals `f` on `x₀ = 0`, and is the only monogenic function on any
  connected open part of the cone meeting `x₀ = 0` with these values: the CK extension of `f`.

## The argument

The source's proof: `f|_S = ∑ₖ ∑ᵢ (Aₖ⁽ⁱ⁾(ρ) + ω Bₖ⁽ⁱ⁾(ρ)) Pₖ⁽ⁱ⁾(ω)`, the homogeneity forcing
`Aₖ⁽ⁱ⁾ = ρ^α aₖ⁽ⁱ⁾`, `Bₖ⁽ⁱ⁾ = ρ^α bₖ⁽ⁱ⁾`, and the CK extension applied termwise. Here the
expansion of the trace is `exists_hasSum_sphereRestrict_of_annulus` [BDS82, 28.7], with
`|Aₖ(ω)|, |ω Bₖ(ω)| ≤ C rᵏ`, `r < 1`, and `f(x) = ρ^α f(ω)` gives
`f(x) = ∑ₖ (ρ^{α−k} Aₖ(x) + ρ^{α−k−1} x Bₖ(x))`. The termwise CK extension is the series above;
its convergence, which the source does not discuss, comes from the binomial bound on the
coefficients `Aₗ₊₁/Aₗ = −(γ − 2l)(ν + γ − 2l − 2)/((2l + 1)(2l + 2))` of the generalized powers,
with `γ = α − k`, `ν = n + 2k`: the factor `(1 − τ)^{−k}` against `rᵏ` restricts the cone to
`τ < 1 − r`. Uniqueness is the identity theorem `eqOn_of_smoothCKMonogenicOnNhd`.

The source's hypothesis "real analytic on `ℝ^m ∖ {0}`" enters through [BDS82, 28.7]: the analytic
functions on the sphere are the traces of functions monogenic in an annulus about it; the library
does not have analytic functions on the sphere (`AnalyticFunctional/SphereTrace.lean`), so the
monogenic function of the annulus is the hypothesis. The source's orthonormal bases `Pₖ⁽ⁱ⁾` of `M⁺`
with scalar coefficients are replaced by `Aₖ, Bₖ ∈ M_k` with values in `Cl_{0,n}`, each a finite sum
of basis elements with coefficients on the right; `Pₖ` is real Clifford-valued and `m = n + 1`. The
series converges on the cone `|x₀| < (1 − r)|x|` fixed by the decay of the trace, not on the whole
of `{|x₀| < |x|}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

/-! ## Binomial bounds for the coefficients -/

section Coefficients

/-- `C(m + 2 + K, K) (m + 1)(m + 2) = C(m + K, K) (m + K + 1)(m + K + 2)`. -/
theorem choose_add_two_mul (m K : ℕ) :
    (m + 2 + K).choose K * ((m + 1) * (m + 2)) =
      (m + K).choose K * ((m + K + 1) * (m + K + 2)) := by
  have h1 := Nat.add_one_mul_choose_eq (m + K) m
  have h2 := Nat.add_one_mul_choose_eq (m + 1 + K) (m + 1)
  rw [show m + K + 1 = m + 1 + K by ring] at h1
  rw [show m + 1 + K + 1 = m + 2 + K by ring] at h2
  have e0 : (m + K).choose K = (m + K).choose m := (Nat.choose_symm_add).symm
  have e1 : (m + 1 + K).choose K = (m + 1 + K).choose (m + 1) := (Nat.choose_symm_add).symm
  have e2 : (m + 2 + K).choose K = (m + 2 + K).choose (m + 2) := by
    rw [show m + 2 + K = (m + 2) + K by ring]; exact (Nat.choose_symm_add).symm
  rw [e0, e2]
  rw [← e1] at h1 h2
  rw [show m + 1 + 1 = m + 2 by ring] at h2
  nlinarith [h1, h2]

/-- **The binomial bound**: if `|γ|, |ν + γ − 2| ≤ K`, then `|Aₗ| ≤ C(2l + K, K)` for the
coefficients `Aₗ` of the inner generalized powers (`generalizedPowerCoeff`). -/
theorem abs_generalizedPowerCoeff_le_choose {γ ν : ℝ} {K : ℕ} (h1 : |γ| ≤ K) (h2 : |ν + γ - 2| ≤ K)
    (l : ℕ) : |generalizedPowerCoeff γ ν l| ≤ ((2 * l + K).choose K : ℝ) := by
  induction l with
  | zero => simp [generalizedPowerCoeff_zero]
  | succ l ih =>
    have hden : (0 : ℝ) < (2 * l + 1) * (2 * l + 2) := by positivity
    have hγ : |γ - 2 * l| ≤ K + 2 * l := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l)]; linarith
    have hν : |ν + γ - 2 * l - 2| ≤ K + 2 * l := by
      rw [show ν + γ - 2 * l - 2 = (ν + γ - 2) - 2 * l by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l)]; linarith
    have hc : ((2 * (l + 1) + K).choose K : ℝ) * ((2 * l + 1) * (2 * l + 2)) =
        ((2 * l + K).choose K : ℝ) * ((2 * l + K + 1) * (2 * l + K + 2)) := by
      have := choose_add_two_mul (2 * l) K
      rw [show 2 * (l + 1) + K = 2 * l + 2 + K by ring]
      exact_mod_cast this
    rw [generalizedPowerCoeff_succ, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos hden,
        div_mul_eq_mul_div,
      div_le_iff₀ hden, hc]
    have hprod : |γ - 2 * l| * |ν + γ - 2 * l - 2| ≤ (2 * l + K + 1) * (2 * l + K + 2) := by
      have := mul_le_mul hγ hν (abs_nonneg _) (by positivity)
      nlinarith
    have h0 := abs_nonneg (generalizedPowerCoeff γ ν l)
    calc |γ - 2 * ↑l| * |ν + γ - 2 * ↑l - 2| * |generalizedPowerCoeff γ ν l|
        ≤ (2 * l + K + 1) * (2 * l + K + 2) * ((2 * l + K).choose K : ℝ) :=
          mul_le_mul hprod ih h0 (by positivity)
      _ = _ := by ring

/-- **A power series with binomially bounded coefficients**: if `|cₗ| ≤ M C(2l + K, K)`, then
`|∑ₗ cₗ τ^{2l}| ≤ M/(1 − τ)^{K+1}` for `0 ≤ τ < 1`. -/
theorem abs_realPowerSeries_sq_le {c : ℕ → ℝ} {M : ℝ} {K : ℕ}
    (hc : ∀ l, |c l| ≤ M * ((2 * l + K).choose K : ℝ)) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    |realPowerSeries c (τ ^ 2)| ≤ M / (1 - τ) ^ (K + 1) := by
  have hτ : ‖τ‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hS := hasSum_choose_mul_geometric_of_norm_lt_one K hτ
  set g : ℕ → ℝ := fun j => ((j + K).choose K : ℝ) * τ ^ j
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hinj : Function.Injective fun l : ℕ => 2 * l := fun a b h => by simpa using h
  have hgs : Summable (g ∘ fun l => 2 * l) := hS.summable.comp_injective hinj
  have hmaj : ∀ l, ‖c l * (τ ^ 2) ^ l‖ ≤ M * (g ∘ fun l => 2 * l) l := fun l => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg h0, ← pow_mul]
    simp only [Function.comp_apply, g]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc l) (by positivity)
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hc 0)
    simpa using this
  rw [realPowerSeries]
  refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (hgs.mul_left M) hmaj).norm).trans ?_
  refine (Summable.tsum_le_tsum hmaj (Summable.of_norm_bounded (hgs.mul_left M) hmaj).norm
    (hgs.mul_left M)).trans ?_
  rw [tsum_mul_left, div_eq_mul_one_div, ← hS.tsum_eq]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hS.summable hg0 hinj) hM

end Coefficients

/-! ## Bounds for the generalized powers on a cone -/

section Bounds

variable {n : ℕ}

/-- `(|x|²)^{c/2} = |x|^c`. -/
theorem euclideanSqNorm_rpow_half (x : EuclideanPoint n) (c : ℝ) :
    euclideanSqNorm x ^ (c / 2) = euclideanNorm x ^ c := by
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (euclideanSqNorm_nonneg x)]
  congr 1; ring

/-- `|(a + x b) Q|` in coordinates. -/
theorem norm_smul_add_smul_ι_mul_le {K : ℝ}
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤
        K * euclideanNorm x * ‖euclideanCliffordCoordinateEquiv n c‖)
    (a b : ℝ) (x : EuclideanPoint n) (Q : EuclideanCliffordAlgebra n) :
    ‖euclideanCliffordCoordinateEquiv n
        (a • Q + b • (CliffordAlgebra.ι (euclideanQuadraticForm n) x * Q))‖ ≤
      (|a| + |b| * (K * euclideanNorm x)) * ‖euclideanCliffordCoordinateEquiv n Q‖ := by
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_assoc]
  gcongr
  exact hKx x Q

/-- **The inner generalized powers on the cone `|x₀| = τ|x|`, `τ < 1`**: if `|γ|, |ν + γ − 2| ≤ N`,
then `|(a + x b) Q| ≤ (N + 2) K |x|^γ (1 − τ)^{−(N+1)} |Q|` for the coefficient functions
`a = |x|^γ ∑ₗ Aₗ τ^{2l}`, `b = x₀ |x|^{γ−2} ∑ₗ Bₗ τ^{2l}` of `generalizedPowerA`,
`generalizedPowerB`. -/
theorem norm_smoothAxialMul_generalizedPower_le {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤
        K * euclideanNorm x * ‖euclideanCliffordCoordinateEquiv n c‖)
    {γ ν : ℝ} {N : ℕ} (h1 : |γ| ≤ N) (h2 : |ν + γ - 2| ≤ N)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) {p : ℝ × EuclideanPoint n}
    (hx : 0 < euclideanNorm p.2) {τ : ℝ} (hτ : |p.1| = τ * euclideanNorm p.2) (hτ1 : τ < 1) :
    ‖euclideanCliffordCoordinateEquiv n (smoothAxialMul n (generalizedPowerA γ ν)
        (generalizedPowerB γ ν) Q p)‖ ≤
      (N + 2) * K * euclideanNorm p.2 ^ γ / (1 - τ) ^ (N + 1) *
        ‖euclideanCliffordCoordinateEquiv n (Q p.2)‖ := by
  set ρ := euclideanNorm p.2 with hρ
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ τ * ρ := hτ ▸ abs_nonneg _
    exact nonneg_of_mul_nonneg_left this hx
  have ht : p.1 ^ 2 / euclideanSqNorm p.2 = τ ^ 2 := by
    rw [← sq_abs, hτ, show euclideanSqNorm p.2 = ρ ^ 2 from (sq_euclideanNorm p.2).symm]
    field_simp
  have hS : 0 < (1 - τ) ^ (N + 1) := pow_pos (by linarith) _
  have hA : |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| ≤ 1 / (1 - τ) ^ (N + 1) :=
    abs_realPowerSeries_sq_le (fun l => by
      rw [one_mul]; exact abs_generalizedPowerCoeff_le_choose h1 h2 l) hτ0 hτ1
  have hB : |realPowerSeries (generalizedPowerCoeffB γ ν) (τ ^ 2)| ≤ (N + 1) / (1 - τ) ^ (N + 1) :=
    abs_realPowerSeries_sq_le (fun l => (abs_generalizedPowerCoeffB_le γ ν l).trans
      (mul_le_mul (by linarith) (abs_generalizedPowerCoeff_le_choose h1 h2 l) (abs_nonneg _)
        (by positivity))) hτ0 hτ1
  rw [smoothAxialMul_apply]
  refine (norm_smul_add_smul_ι_mul_le hKx _ _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [generalizedPowerA, generalizedPowerB, ht, euclideanSqNorm_rpow_half]
  rw [show γ / 2 - 1 = (γ - 2) / 2 by ring, euclideanSqNorm_rpow_half, ← hρ]
  have hργ : 0 < ρ ^ γ := Real.rpow_pos_of_pos hx γ
  have hρ2 : ρ ^ (γ - 2) * ρ * ρ = ρ ^ γ := by
    rw [mul_assoc, ← pow_two, ← Real.rpow_natCast ρ 2, ← Real.rpow_add hx]; norm_num
  rw [abs_mul, abs_mul, abs_mul, hτ, abs_of_pos hργ, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have e1 : ρ ^ γ * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| ≤ ρ ^ γ / (1 - τ) ^
      (N + 1) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hA hργ.le
  have e2 : τ * ρ * ρ ^ (γ - 2) * |realPowerSeries (generalizedPowerCoeffB γ ν) (τ ^ 2)| * (K * ρ) ≤
      τ * K * (N + 1) * (ρ ^ γ / (1 - τ) ^ (N + 1)) := by
    calc τ * ρ * ρ ^ (γ - 2) * |realPowerSeries (generalizedPowerCoeffB γ ν) (τ ^ 2)| * (K * ρ)
        = τ * K * (ρ ^ (γ - 2) * ρ * ρ) * |realPowerSeries (generalizedPowerCoeffB γ ν)
            (τ ^ 2)| := by ring
      _ ≤ τ * K * (ρ ^ (γ - 2) * ρ * ρ) * ((N + 1) / (1 - τ) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left hB (by rw [hρ2]; positivity)
      _ = _ := by rw [hρ2]; ring
  have hq : 0 ≤ ρ ^ γ / (1 - τ) ^ (N + 1) := by positivity
  have e3 : τ * K * (N + 1) ≤ K * (N + 1) := by
    have : 0 ≤ K * (N + 1) := by positivity
    nlinarith
  calc ρ ^ γ * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| +
        τ * ρ * ρ ^ (γ - 2) * |realPowerSeries (generalizedPowerCoeffB γ ν) (τ ^ 2)| * (K * ρ)
      ≤ (1 + τ * K * (N + 1)) * (ρ ^ γ / (1 - τ) ^ (N + 1)) := by nlinarith
    _ ≤ ((N + 2) * K) * (ρ ^ γ / (1 - τ) ^ (N + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        nlinarith
    _ = _ := by ring

/-- **The outer generalized powers on the cone `|x₀| = τ|x|`, `τ < 1`**: if `|γ|, |ν + γ − 2| ≤ N`,
then `|(a + x b) Q| ≤ (N + 2) K |x|^{γ+1} (1 − τ)^{−(N+1)} |Q|` for the outer coefficient functions
`a = x₀ |x|^γ ∑ₗ Cₗ τ^{2l}`, `b = |x|^γ ∑ₗ Aₗ τ^{2l}` of `generalizedPowerOuterA`,
`generalizedPowerA`. -/
theorem norm_smoothAxialMul_generalizedPowerOuter_le {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤
        K * euclideanNorm x * ‖euclideanCliffordCoordinateEquiv n c‖)
    {γ ν : ℝ} {N : ℕ} (h1 : |γ| ≤ N) (h2 : |ν + γ - 2| ≤ N)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) {p : ℝ × EuclideanPoint n}
    (hx : 0 < euclideanNorm p.2) {τ : ℝ} (hτ : |p.1| = τ * euclideanNorm p.2) (hτ1 : τ < 1) :
    ‖euclideanCliffordCoordinateEquiv n
        (smoothAxialMul n (generalizedPowerOuterA γ ν) (generalizedPowerA γ ν) Q p)‖ ≤
      (N + 2) * K * euclideanNorm p.2 ^ (γ + 1) / (1 - τ) ^ (N + 1) *
        ‖euclideanCliffordCoordinateEquiv n (Q p.2)‖ := by
  set ρ := euclideanNorm p.2 with hρ
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ τ * ρ := hτ ▸ abs_nonneg _
    exact nonneg_of_mul_nonneg_left this hx
  have ht : p.1 ^ 2 / euclideanSqNorm p.2 = τ ^ 2 := by
    rw [← sq_abs, hτ, show euclideanSqNorm p.2 = ρ ^ 2 from (sq_euclideanNorm p.2).symm]
    field_simp
  have hA : |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| ≤ 1 / (1 - τ) ^ (N + 1) :=
    abs_realPowerSeries_sq_le (fun l => by
      rw [one_mul]; exact abs_generalizedPowerCoeff_le_choose h1 h2 l) hτ0 hτ1
  have hC : |realPowerSeries (generalizedPowerCoeffC γ ν) (τ ^ 2)| ≤ (N + 1) / (1 - τ) ^ (N + 1) :=
    abs_realPowerSeries_sq_le (fun l => (abs_generalizedPowerCoeffC_le γ ν l).trans
      (mul_le_mul (by linarith) (abs_generalizedPowerCoeff_le_choose h1 h2 l) (abs_nonneg _)
        (by positivity))) hτ0 hτ1
  rw [smoothAxialMul_apply]
  refine (norm_smul_add_smul_ι_mul_le hKx _ _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [generalizedPowerOuterA, generalizedPowerA, ht, euclideanSqNorm_rpow_half]
  rw [← hρ]
  have hργ : 0 < ρ ^ γ := Real.rpow_pos_of_pos hx γ
  have hρ1 : ρ ^ (γ + 1) = ρ ^ γ * ρ := Real.rpow_add_one hx.ne' γ
  rw [abs_mul, abs_mul, abs_mul, hτ, abs_of_pos hργ, hρ1]
  have hq : 0 ≤ ρ ^ γ * ρ / (1 - τ) ^ (N + 1) := by positivity
  have e1 : τ * ρ * ρ ^ γ * |realPowerSeries (generalizedPowerCoeffC γ ν) (τ ^ 2)| ≤
      τ * (N + 1) * (ρ ^ γ * ρ / (1 - τ) ^ (N + 1)) := by
    calc τ * ρ * ρ ^ γ * |realPowerSeries (generalizedPowerCoeffC γ ν) (τ ^ 2)|
        ≤ τ * ρ * ρ ^ γ * ((N + 1) / (1 - τ) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring
  have e2 : ρ ^ γ * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| * (K * ρ) ≤
      K * (ρ ^ γ * ρ / (1 - τ) ^ (N + 1)) := by
    calc ρ ^ γ * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| * (K * ρ)
        = K * (ρ ^ γ * ρ) * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| := by ring
      _ ≤ K * (ρ ^ γ * ρ) * (1 / (1 - τ) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  have e3 : τ * (N + 1) ≤ (N + 1 : ℝ) := by nlinarith
  calc τ * ρ * ρ ^ γ * |realPowerSeries (generalizedPowerCoeffC γ ν) (τ ^ 2)| +
        ρ ^ γ * |realPowerSeries (generalizedPowerCoeff γ ν) (τ ^ 2)| * (K * ρ)
      ≤ (τ * (N + 1) + K) * (ρ ^ γ * ρ / (1 - τ) ^ (N + 1)) := by nlinarith
    _ ≤ ((N + 2) * K) * (ρ ^ γ * ρ / (1 - τ) ^ (N + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        nlinarith
    _ = _ := by ring

end Bounds

/-! ## The series on a cone -/

section Series

variable {n : ℕ}

/-- The cone `{(x₀, x) : x ≠ 0, |x₀| < c |x|}`. -/
def generalizedPowerCone (n : ℕ) (c : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | 0 < euclideanNorm p.2 ∧ |p.1| < c * euclideanNorm p.2}

/-- The cone is open. -/
theorem isOpen_generalizedPowerCone (c : ℝ) : IsOpen (generalizedPowerCone n c) :=
  (isOpen_lt continuous_const (continuous_euclideanNorm.comp continuous_snd)).inter
    (isOpen_lt (continuous_abs.comp continuous_fst)
      (continuous_const.mul (continuous_euclideanNorm.comp continuous_snd)))

/-- For `c ≤ 1` the cone lies in `{|x₀| < |x|}`, where the generalized powers are defined. -/
theorem generalizedPowerCone_subset {c : ℝ} (hc : c ≤ 1) : generalizedPowerCone n c ⊆
    axialDomain n generalizedPowerDomain := by
  rintro p ⟨h0, h1⟩
  rw [mem_axialDomain_generalizedPowerDomain, show euclideanSqNorm p.2 = euclideanNorm p.2 ^ 2 from
    (sq_euclideanNorm p.2).symm]
  refine ⟨by positivity, ?_⟩
  have : |p.1| < euclideanNorm p.2 := h1.trans_le (by nlinarith)
  rw [← sq_abs]
  exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero

/-- **The cone `|x₀| < c|x|` is connected** for `n ≥ 2`: it is the image of
`(−c, c) × (ℝⁿ ∖ {0})` under `(s, x) ↦ (s |x|, x)`. -/
theorem isPreconnected_generalizedPowerCone (hn : 2 ≤ n) (c : ℝ) :
    IsPreconnected (generalizedPowerCone n c) := by
  have hrank : 1 < Module.rank ℝ (EuclideanPoint n) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have hS : IsPreconnected (Ioo (-c) c ×ˢ {x : EuclideanPoint n | x ≠ 0}) :=
    isPreconnected_Ioo.prod (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
  have hpos : ∀ x : EuclideanPoint n, x ≠ 0 → 0 < euclideanNorm x := fun x hx => by
    rcases (euclideanNorm_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso; apply hx
      have : euclideanNormSq x = 0 := by rw [← sq_euclideanNorm, ← h]; ring
      exact euclideanSqNorm_eq_zero_iff.1 this
  have himg : generalizedPowerCone n c = (fun q : ℝ × EuclideanPoint n =>
      (q.1 * euclideanNorm q.2, q.2)) ''
      (Ioo (-c) c ×ˢ {x : EuclideanPoint n | x ≠ 0}) := by
    ext ⟨t, x⟩
    simp only [generalizedPowerCone, mem_image, mem_prod, mem_Ioo, Set.mem_ofPred_eq, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨hx, ht⟩
      refine ⟨t / euclideanNorm x, x, ⟨?_, fun h => ?_⟩, by field_simp, rfl⟩
      · rw [lt_div_iff₀ hx, div_lt_iff₀ hx]
        constructor <;> linarith [abs_lt.1 ht, neg_abs_le t, le_abs_self t]
      · subst h; simp [euclideanNorm, euclideanNormSq] at hx
    · rintro ⟨s, y, ⟨⟨hs1, hs2⟩, hy⟩, rfl, rfl⟩
      have hy' := hpos y hy
      refine ⟨hy', ?_⟩
      rw [abs_mul, abs_of_pos hy']
      exact mul_lt_mul_of_pos_right (abs_lt.2 ⟨hs1, hs2⟩) hy'
  rw [himg]
  exact hS.image _ ((continuous_fst.mul (continuous_euclideanNorm.comp continuous_snd)).prodMk
    continuous_snd).continuousOn

/-- The `k`-th term `CK(|x|^{α−k} Aₖ) + CK(x |x|^{α−k−1} Bₖ)`, the CK extension of
`|x|^α (Aₖ(ω) + ω Bₖ(ω))`, `ω = x/|x|`: an element of the source's `V_α` [DSS92, III.2.3, p. 325]
for each summand. -/
def generalizedPowerExpansionTerm (α : ℝ) (A B : ℕ → CliffordPolynomial n) (k : ℕ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  innerGeneralizedPower (α - k) k (A k) p + outerGeneralizedPower (α - k - 1) k (B k) p

/-- **The series of generalized powers** `∑ₖ (CK(|x|^{α−k} Aₖ) + CK(x |x|^{α−k−1} Bₖ))`, summed in
coordinates [DSS92, III.2.3, Theorem 2.3.3, p. 325]. -/
def generalizedPowerExpansion (α : ℝ) (A B : ℕ → CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∑' k, euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p))

/-- **The terms on the cone `|x₀| = τ|x|`**: if `|Aₖ(x)|, |Bₖ(x)| ≤ C rᵏ |x|ᵏ`, then the `k`-th term
is at most `2 C K |x|^α (N₀ + k + 2) rᵏ/(1 − τ)^{N₀+k+1}`,
`N₀ ≥ |α| + 1 + |n + α − 2| + |n + α − 1|`, `K` the constant of `|x c| ≤ K |x| |c|`. -/
theorem norm_generalizedPowerExpansionTerm_le {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤
        K * euclideanNorm x * ‖euclideanCliffordCoordinateEquiv n c‖)
    {α : ℝ} {A B : ℕ → CliffordPolynomial n} {C r : ℝ}
    (hAb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    (hBb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    {N₀ : ℕ} (hN₀ : |α| + 1 + |n + α - 2| + |n + α - 1| ≤ N₀) (k : ℕ) {p : ℝ × EuclideanPoint n}
    (hx : 0 < euclideanNorm p.2) {τ : ℝ} (hτ : |p.1| = τ * euclideanNorm p.2) (hτ1 : τ < 1) :
    ‖euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p)‖ ≤
      2 * C * K * euclideanNorm p.2 ^ α * ((N₀ + k + 2) * (r ^ k / (1 - τ) ^ (N₀ + k + 1))) := by
  set ρ := euclideanNorm p.2 with hρ
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have a1 := abs_nonneg (n + α - 2)
  have a2 := abs_nonneg (n + α - 1)
  have a3 := abs_nonneg α
  have hi1 : |α - k| ≤ ((N₀ + k : ℕ) : ℝ) := by
    push_cast; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg hk0]; linarith
  have hi2 : |((n : ℝ) + 2 * (k : ℝ)) + (α - k) - 2| ≤ ((N₀ + k : ℕ) : ℝ) := by
    push_cast
    rw [show (n : ℝ) + 2 * k + (α - k) - 2 = (n + α - 2) + k by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hk0]; linarith
  have ho1 : |α - k - 1| ≤ ((N₀ + k : ℕ) : ℝ) := by
    push_cast
    rw [show α - k - 1 = α - (k + 1) by ring]
    refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]; linarith
  have ho2 : |((n : ℝ) + 2 * (k : ℝ) + 2) + (α - k - 1) - 2| ≤ ((N₀ + k : ℕ) : ℝ) := by
    push_cast
    rw [show (n : ℝ) + 2 * k + 2 + (α - k - 1) - 2 = (n + α - 1) + k by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hk0]; linarith
  have hi := norm_smoothAxialMul_generalizedPower_le hK hKx hi1 hi2
    (cliffordPolynomialRealize n (A k)) hx hτ hτ1
  have ho := norm_smoothAxialMul_generalizedPowerOuter_le hK hKx ho1 ho2
    (cliffordPolynomialRealize n (B k)) hx hτ hτ1
  rw [show α - k - 1 + 1 = α - k by ring] at ho
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ τ * ρ := hτ ▸ abs_nonneg _
    exact nonneg_of_mul_nonneg_left this hx
  have hD : 0 ≤ ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) := by
    have : 0 < (1 - τ) ^ (N₀ + k + 1) := pow_pos (by linarith) _
    positivity
  have hpow : ρ ^ (α - k) * ρ ^ k = ρ ^ α := by
    rw [Real.rpow_sub hx, Real.rpow_natCast, div_mul_cancel₀ _ (pow_pos hx k).ne']
  have hργ : 0 ≤ ρ ^ (α - k) := (Real.rpow_pos_of_pos hx _).le
  have hAk : ρ ^ (α - k) *
      ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) p.2)‖ ≤
        C * r ^ k * ρ ^ α := by
    calc _ ≤ ρ ^ (α - k) * (C * r ^ k * ρ ^ k) := mul_le_mul_of_nonneg_left (hAb k p.2) hργ
      _ = C * r ^ k * (ρ ^ (α - k) * ρ ^ k) := by ring
      _ = _ := by rw [hpow]
  have hBk : ρ ^ (α - k) *
      ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) p.2)‖ ≤
        C * r ^ k * ρ ^ α := by
    calc _ ≤ ρ ^ (α - k) * (C * r ^ k * ρ ^ k) := mul_le_mul_of_nonneg_left (hBb k p.2) hργ
      _ = C * r ^ k * (ρ ^ (α - k) * ρ ^ k) := by ring
      _ = _ := by rw [hpow]
  rw [generalizedPowerExpansionTerm, map_add]
  refine (norm_add_le _ _).trans ?_
  have e : ∀ X : ℝ, ((N₀ + k : ℕ) + 2 : ℝ) * K * ρ ^ (α - k) / (1 - τ) ^ (N₀ + k + 1) * X =
      ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) * (ρ ^ (α - k) * X) := fun X => by ring
  rw [innerGeneralizedPower, outerGeneralizedPower]
  refine (add_le_add hi ho).trans ?_
  rw [e, e]
  calc ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) *
        (ρ ^ (α - k) *
          ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) p.2)‖) +
      ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) *
        (ρ ^ (α - k) * ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) p.2)‖)
      ≤ ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) * (C * r ^ k * ρ ^ α) +
        ((N₀ + k : ℕ) + 2 : ℝ) * K / (1 - τ) ^ (N₀ + k + 1) * (C * r ^ k * ρ ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_left hAk hD) (mul_le_mul_of_nonneg_left hBk hD)
    _ = _ := by push_cast; ring

/-- **Local uniform bounds on the cone `|x₀| < (1 − r)|x|`**: near each of its points the terms are
bounded by a summable sequence. -/
theorem exists_summable_norm_generalizedPowerExpansionTerm_le {α : ℝ}
    {A B : ℕ → CliffordPolynomial n}
    {C r : ℝ} (hr0 : 0 ≤ r)
    (hAb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    (hBb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ generalizedPowerCone n (1 - r)) :
    ∃ U ∈ 𝓝 p₀, ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, ∀ p ∈ U,
      ‖euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p)‖ ≤ u k := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, |α| + 1 + |n + α - 2| + |n + α - 1| ≤ N₀ :=
    ⟨_, Nat.le_ceil _⟩
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hAb 0 0)
    simpa using this
  obtain ⟨hρ₀, hτ₀⟩ := hp₀
  set ρ₀ := euclideanNorm p₀.2
  -- the cone `|x₀| < c₁ |x|`, `c₁` between `|x₀|/|x|` at `p₀` and `1 − r`
  set c₁ := (|p₀.1| / ρ₀ + (1 - r)) / 2 with hc₁
  have hτ₀' : |p₀.1| / ρ₀ < 1 - r := by rwa [div_lt_iff₀ hρ₀]
  have hc₁r : c₁ < 1 - r := by rw [hc₁]; linarith
  have hc₁0 : |p₀.1| / ρ₀ < c₁ := by rw [hc₁]; linarith
  have h1c : 0 < 1 - c₁ := by linarith
  set q := r / (1 - c₁) with hq
  have hq0 : 0 ≤ q := div_nonneg hr0 h1c.le
  have hq1 : q < 1 := by rw [hq, div_lt_one h1c]; linarith
  set M := 2 * C * K * ((ρ₀ / 2) ^ α + (2 * ρ₀) ^ α) * (1 / (1 - c₁) ^ (N₀ + 1)) with hM
  refine ⟨{p | ρ₀ / 2 < euclideanNorm p.2 ∧ euclideanNorm p.2 < 2 * ρ₀ ∧
      |p.1| < c₁ * euclideanNorm p.2}, IsOpen.mem_nhds ?_ ?_,
    fun k => M * ((N₀ + k + 2) * q ^ k), ?_, fun k p hp => ?_⟩
  · have hc := continuous_euclideanNorm.comp (continuous_snd (X := ℝ) (Y := EuclideanPoint n))
    exact (isOpen_lt continuous_const hc).inter ((isOpen_lt hc continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_fst) (continuous_const.mul hc)))
  · refine ⟨by linarith, by linarith, ?_⟩
    rwa [div_lt_iff₀ hρ₀] at hc₁0
  · have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hq0] : ‖q‖ < 1)
    have h2 := (summable_geometric_of_lt_one hq0 hq1).mul_left ((N₀ : ℝ) + 2)
    refine ((h1.add h2).mul_left M).congr fun k => ?_
    simp only [pow_one]; ring
  · obtain ⟨hp1, hp2, hp3⟩ := hp
    set ρ := euclideanNorm p.2
    have hρ : 0 < ρ := by linarith
    set τ := |p.1| / ρ
    have hτ : |p.1| = τ * ρ := by simp only [τ]; field_simp
    have hτc : τ ≤ c₁ := by simp only [τ]; rw [div_le_iff₀ hρ]; exact hp3.le
    have hτ0 : 0 ≤ τ := by positivity
    refine (norm_generalizedPowerExpansionTerm_le hK hKx hAb hBb hN₀ k hρ hτ (by linarith)).trans ?_
    have hρα : ρ ^ α ≤ (ρ₀ / 2) ^ α + (2 * ρ₀) ^ α := by
      rcases le_or_gt 0 α with hα | hα
      · have := Real.rpow_le_rpow hρ.le hp2.le hα
        have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ρ₀ / 2) α
        linarith
      · have := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < ρ₀ / 2) hp1.le hα.le
        have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ₀) α
        linarith
    have h1τ : 1 - c₁ ≤ 1 - τ := by linarith
    have hgeom : r ^ k / (1 - τ) ^ (N₀ + k + 1) ≤ q ^ k * (1 / (1 - c₁) ^ (N₀ + 1)) := by
      calc r ^ k / (1 - τ) ^ (N₀ + k + 1) ≤ r ^ k / (1 - c₁) ^ (N₀ + k + 1) :=
            div_le_div_of_nonneg_left (pow_nonneg hr0 k) (pow_pos h1c _)
              (pow_le_pow_left₀ h1c.le h1τ _)
        _ = q ^ k * (1 / (1 - c₁) ^ (N₀ + 1)) := by
            rw [hq, div_pow, show N₀ + k + 1 = k + (N₀ + 1) by ring, pow_add]
            field_simp
    have hK0 : 0 ≤ 2 * C * K := by positivity
    have hNk : (0 : ℝ) ≤ N₀ + k + 2 := by positivity
    calc 2 * C * K * ρ ^ α * ((N₀ + k + 2) * (r ^ k / (1 - τ) ^ (N₀ + k + 1)))
        ≤ 2 * C * K * ((ρ₀ / 2) ^ α + (2 * ρ₀) ^ α) *
            ((N₀ + k + 2) * (q ^ k * (1 / (1 - c₁) ^ (N₀ + 1)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hρα hK0)
            (mul_le_mul_of_nonneg_left hgeom hNk)
            (mul_nonneg hNk (div_nonneg (pow_nonneg hr0 k) (pow_pos (by linarith) _).le)) ?_
          have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ρ₀ / 2) α
          have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ₀) α
          positivity
      _ = M * ((N₀ + k + 2) * q ^ k) := by rw [hM]; ring

/-- **The series of generalized powers converges and is monogenic on the cone
`|x₀| < (1 − r)|x|`** [DSS92, III.2.3, Theorem 2.3.3, p. 325], `n ≥ 1`: if `Aₖ, Bₖ ∈ M_k` with
`|Aₖ(x)|, |Bₖ(x)| ≤ C rᵏ |x|ᵏ`, `0 ≤ r` (the cone is empty unless `r < 1`), then
`∑ₖ (CK(|x|^{α−k} Aₖ) + CK(x |x|^{α−k−1} Bₖ))` converges locally uniformly there, in coordinates,
to a solution of `(∂₀ + D) F = 0` (Weierstrass' theorem). -/
theorem smoothCKMonogenicOnNhd_generalizedPowerExpansion (hn : 1 ≤ n) (α : ℝ)
    {A B : ℕ → CliffordPolynomial n} (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule n k)
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule n k) {C r : ℝ} (hr0 : 0 ≤ r)
    (hAb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    (hBb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k) :
    SmoothCKMonogenicOnNhd (generalizedPowerExpansion α A B) (generalizedPowerCone n (1 - r)) ∧
      ∀ p ∈ generalizedPowerCone n (1 - r), HasSum
        (fun k => euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p))
        (euclideanCliffordCoordinateEquiv n (generalizedPowerExpansion α A B p)) := by
  have hΩ := isOpen_generalizedPowerCone (n := n) (1 - r)
  have hsub := generalizedPowerCone_subset (n := n) (by linarith : 1 - r ≤ 1)
  have hF : ∀ k, SmoothCKMonogenicOnNhd (generalizedPowerExpansionTerm α A B k)
      (generalizedPowerCone n (1 - r)) :=
    fun k => ((smoothCKMonogenicOnNhd_innerGeneralizedPower (α - k) (hA k)).mono hsub).add hΩ
      ((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - k - 1) (hB k)).mono hsub)
  have hval : ∀ p, euclideanCliffordCoordinateEquiv n (generalizedPowerExpansion α A B p) =
      ∑' k, euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p) :=
          fun p => by
    rw [generalizedPowerExpansion, LinearEquiv.apply_symm_apply]
  have hlim : TendstoLocallyUniformlyOn
      (fun N => ckCoordinates (fun p => ∑ k ∈ Finset.range N,
          generalizedPowerExpansionTerm α A B k p))
      (ckCoordinates (generalizedPowerExpansion α A B)) atTop (generalizedPowerCone n (1 - r)) := by
    have e1 : ∀ N, ckCoordinates (fun p => ∑ k ∈ Finset.range N,
        generalizedPowerExpansionTerm α A B k p) =
        fun p => ∑ k ∈ Finset.range N,
          euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p) :=
              fun N => by
      funext p; simp [ckCoordinates, map_sum]
    have e2 : ckCoordinates (generalizedPowerExpansion α A B) = fun p =>
        ∑' k, euclideanCliffordCoordinateEquiv n (generalizedPowerExpansionTerm α A B k p) := by
      funext p; exact hval p
    simp_rw [e1]
    rw [e2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun p₀ hp₀ => ?_
    obtain ⟨U, hU, u, hu, hb⟩ := exists_summable_norm_generalizedPowerExpansionTerm_le (α := α) hr0
      hAb hBb hp₀
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, tendstoUniformlyOn_tsum_nat hu hb⟩
  refine ⟨smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum hn hΩ hF hlim |>.1,
    fun p hp => ?_⟩
  obtain ⟨U, hU, u, hu, hb⟩ := exists_summable_norm_generalizedPowerExpansionTerm_le (α := α) hr0
    hAb hBb hp
  rw [hval]
  exact (Summable.of_norm_bounded hu fun k => hb k p (mem_of_mem_nhds hU)).hasSum

/-- **The terms on `x₀ = 0`**: `|x|^{α−k} Aₖ(x) + |x|^{α−k−1} x Bₖ(x) = |x|^α (Aₖ(ω) + ω Bₖ(ω))`,
`ω = x/|x|`, the source's `ρ^α (aₖ Pₖ(ω) + bₖ ω Pₖ(ω))` [DSS92, III.2.3, proof of Theorem 2.3.3,
p. 325]. -/
theorem generalizedPowerExpansionTerm_zero_fst (α : ℝ) {A B : ℕ → CliffordPolynomial n} {k : ℕ}
    (hA : A k ∈ homogeneousCliffordSubmodule n k) (hB : B k ∈ homogeneousCliffordSubmodule n k)
    {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    generalizedPowerExpansionTerm α A B k (0, x) = euclideanNorm x ^ α •
      (cliffordPolynomialRealize n (A k) ((euclideanNorm x)⁻¹ • x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((euclideanNorm x)⁻¹ • x) *
          cliffordPolynomialRealize n (B k) ((euclideanNorm x)⁻¹ • x)) := by
  set ρ := euclideanNorm x
  rw [generalizedPowerExpansionTerm, innerGeneralizedPower_zero_fst, outerGeneralizedPower_zero_fst,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hA,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hB, map_smul,
    euclideanSqNorm_rpow_half, euclideanSqNorm_rpow_half]
  have h1 : ρ ^ (α - k) = ρ ^ α * ρ⁻¹ ^ k := by
    rw [Real.rpow_sub hx, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have h2 : ρ ^ (α - k - 1) = ρ ^ α * (ρ⁻¹ * ρ⁻¹ ^ k) := by
    rw [Real.rpow_sub hx, Real.rpow_one, h1]; field_simp
  rw [h1, h2, smul_add, smul_mul_smul_comm, mul_smul, mul_smul, mul_smul]

/-- **On `x₀ = 0`, `x ≠ 0`, the series is `∑ₖ |x|^α (Aₖ(ω) + ω Bₖ(ω))`**, under the hypotheses of
`smoothCKMonogenicOnNhd_generalizedPowerExpansion`. -/
theorem hasSum_generalizedPowerExpansion_zero_fst (hn : 1 ≤ n) (α : ℝ)
    {A B : ℕ → CliffordPolynomial n} (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule n k)
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule n k) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hAb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (A k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    (hBb : ∀ k x, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) x)‖ ≤
      C * r ^ k * euclideanNorm x ^ k)
    {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n (euclideanNorm x ^ α •
      (cliffordPolynomialRealize n (A k) ((euclideanNorm x)⁻¹ • x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((euclideanNorm x)⁻¹ • x) *
          cliffordPolynomialRealize n (B k) ((euclideanNorm x)⁻¹ • x))))
      (euclideanCliffordCoordinateEquiv n (generalizedPowerExpansion α A B (0, x))) := by
  have hmem : ((0 : ℝ), x) ∈ generalizedPowerCone n (1 - r) :=
    ⟨hx, by simpa using mul_pos (by linarith : (0 : ℝ) < 1 - r) hx⟩
  have h := (smoothCKMonogenicOnNhd_generalizedPowerExpansion hn α hA hB hr0 hAb hBb).2 _ hmem
  convert h using 2 with k
  rw [generalizedPowerExpansionTerm_zero_fst α ((mem_homogeneousMonogenicSubmodule _).1 (hA k)).1
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 hx]

end Series

/-! ## Homogeneous functions with an analytic trace on the sphere -/

section Homogeneous

variable {n : ℕ}

/-- Every `x ∈ ℝⁿ` is `|x| ω` with `ω` on the unit sphere, `1 ≤ n`. -/
theorem exists_eq_euclideanNorm_smul_unitSphere (hn : 1 ≤ n) (x : EuclideanPoint n) :
    ∃ ω : unitSphere n, x = euclideanNorm x • euclideanSpaceEquiv n ω := by
  obtain ⟨ω, hω⟩ := exists_eq_norm_smul_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  refine ⟨ω, ?_⟩
  have h := congrArg (euclideanSpaceEquiv n) hω
  rwa [ContinuousLinearEquiv.apply_symm_apply, map_smul, norm_euclideanSpaceEquiv_symm] at h

/-- A point of the unit sphere has norm `1`. -/
theorem euclideanNorm_unitSphere (ω : unitSphere n) :
    euclideanNorm (euclideanSpaceEquiv n ω) = 1 := by
  rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]

/-- **DSS92, Theorem 2.3.3: a homogeneous function is a series of generalized powers**
[DSS92, III.2.3, Theorem 2.3.3 and its proof, p. 325], `n + 1 ≥ 3`. Let `f` be homogeneous of
degree `α` on `ℝ^{n+1} ∖ {0}`, `f(t x) = t^α f(x)` for `t > 0`, with trace on the unit sphere that
of a function monogenic in an annulus about it (the analytic functions on the sphere, [BDS82, 28.7,
p. 218]). Then there are `Aₖ, Bₖ ∈ M_k` and a cone `|x₀| < c|x|`, `c > 0`, on which

`F = ∑ₖ (CK(|x|^{α−k} Aₖ) + CK(x |x|^{α−k−1} Bₖ))`

converges (locally uniformly, in coordinates) and is monogenic, `F(0, x) = f(x)` for `x ≠ 0`, and
every monogenic `G` on a connected open part `Ω` of the cone meeting `x₀ = 0` with `G(0, x) = f(x)`
there is `F` on `Ω`: the CK extension of `f` is the series. The terms are the source's
`ρ^α (aₖ p_{α,k,m} + bₖ q_{α,k,m}) Pₖ(ω)`, the CK extensions of `ρ^α Aₖ(ω)`, `ρ^α ω Bₖ(ω)`
(`generalizedPowerExpansionTerm_zero_fst`). -/
theorem exists_generalizedPowerExpansion_of_homogeneous (hn : 2 ≤ n) (α : ℝ)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ∀ t : ℝ, 0 < t → ∀ x, x ≠ 0 → f (t • x) = t ^ α • f x) {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h1' : R₁ < 1) (h2 : 1 < R₂) (hg : CliffordContDiffOn 1 g (euclideanAnnulus 0 R₁ R₂))
    (hgD : EqOn (smoothDirac g) 0 (euclideanAnnulus 0 R₁ R₂))
    (hfg : ∀ ω : unitSphere (n + 1), f (euclideanSpaceEquiv (n + 1) ω) =
      g (euclideanSpaceEquiv (n + 1) ω)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧ ∃ c : ℝ, 0 < c ∧
      SmoothCKMonogenicOnNhd (generalizedPowerExpansion α A B) (generalizedPowerCone (n + 1) c) ∧
      (∀ p ∈ generalizedPowerCone (n + 1) c, HasSum
        (fun k => euclideanCliffordCoordinateEquiv (n + 1)
            (generalizedPowerExpansionTerm α A B k p))
        (euclideanCliffordCoordinateEquiv (n + 1) (generalizedPowerExpansion α A B p))) ∧
      (∀ x, x ≠ 0 → generalizedPowerExpansion α A B (0, x) = f x) ∧
      ∀ (Ω : Set (ℝ × EuclideanPoint (n + 1))) (G : ℝ × EuclideanPoint (n + 1) →
        EuclideanCliffordAlgebra (n + 1)), IsOpen Ω → IsPreconnected Ω →
        Ω ⊆ generalizedPowerCone (n + 1) c → SmoothCKMonogenicOnNhd G Ω → (∃ p₀ ∈ Ω, p₀.1 = 0) →
        (∀ p ∈ Ω, p.1 = 0 → G p = f p.2) → EqOn G (generalizedPowerExpansion α A B) Ω := by
  obtain ⟨A, B, hAB, ⟨C, r, hr0, hr1, hb⟩, hsum⟩ :=
    exists_hasSum_sphereRestrict_of_annulus hn h1 h1' h2 hg hgD
  have hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k => (hAB k).1
  have hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k => (hAB k).2
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hA k)).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n + 1)
  have hn1 : 1 ≤ n + 1 := by omega
  obtain ⟨ω₀, -⟩ := exists_eq_euclideanNorm_smul_unitSphere hn1 0
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hb 0 ω₀).1.trans (by simp))
  -- on the sphere, `|Bₖ(ω)| = |ω (ω Bₖ(ω))| ≤ K |ω Bₖ(ω)|`
  have hBs : ∀ k (ω : unitSphere (n + 1)), ‖euclideanCliffordCoordinateEquiv (n + 1)
      (sphereRestrict (n + 1) (B k) ω)‖ ≤ K * C * r ^ k := fun k ω => by
    set y := euclideanSpaceEquiv (n + 1) ω
    have hy : euclideanNorm y = 1 := euclideanNorm_unitSphere ω
    have hy2 : euclideanNormSq y = 1 := by rw [← sq_euclideanNorm, hy, one_pow]
    have e : sphereRestrict (n + 1) (B k) ω =
        -(CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y *
          sphereRestrict (n + 1) (polynomialPosition (B k)) ω) := by
      rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition]
      simp only [smoothPosition]
      rw [← mul_assoc, ι_mul_ι_eq_neg_euclideanNormSq, hy2]
      simp
    rw [e, map_neg, norm_neg]
    refine (hKx _ _).trans ?_
    rw [hy, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb k ω).2 (by linarith)
  have hbound : ∀ (P : ℕ → CliffordPolynomial (n + 1)),
      (∀ k, P k ∈ homogeneousCliffordSubmodule (n + 1) k) →
      (∀ k (ω : unitSphere (n + 1)), ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (P k) ω)‖ ≤ K * C * r ^ k) →
      ∀ k x, ‖euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) (P k) x)‖ ≤
        K * C * r ^ k * euclideanNorm x ^ k := fun P hP hPb k x => by
    obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul_unitSphere hn1 x
    rw [hω, realize_smul_eq_smul_sphereRestrict (hP k), map_smul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (euclideanNorm_nonneg x) k), ← hω, mul_comm]
    exact mul_le_mul_of_nonneg_right (hPb k ω) (pow_nonneg (euclideanNorm_nonneg x) k)
  have hAb := hbound A hAh fun k ω => (hb k ω).1.trans (by
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg hC (pow_nonneg hr0 k))
    linarith)
  have hBb := hbound B hBh hBs
  obtain ⟨hmono, hhas⟩ := smoothCKMonogenicOnNhd_generalizedPowerExpansion hn1 α hA hB hr0 hAb hBb
  have hval : ∀ x, x ≠ 0 → generalizedPowerExpansion α A B (0, x) = f x := fun x hx => by
    have hρ : 0 < euclideanNorm x := by
      rcases (euclideanNorm_nonneg x).lt_or_eq with h | h
      · exact h
      · exfalso; apply hx
        have : euclideanNormSq x = 0 := by rw [← sq_euclideanNorm, ← h]; ring
        exact euclideanSqNorm_eq_zero_iff.1 this
    obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul_unitSphere hn1 x
    have hy : (euclideanNorm x)⁻¹ • x = euclideanSpaceEquiv (n + 1) ω := by
      nth_rewrite 2 [hω]
      rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have h₁ := hasSum_generalizedPowerExpansion_zero_fst hn1 α hA hB hr0 hr1 hAb hBb hρ
    rw [hy] at h₁
    have h₂ := (hsum ω).const_smul (euclideanNorm x ^ α)
    have hω0 : euclideanSpaceEquiv (n + 1) ω ≠ 0 := fun h => by
      have := euclideanNorm_unitSphere ω
      rw [h] at this
      simp [euclideanNorm, euclideanNormSq] at this
    rw [cliffordCoordinates_apply, ← map_smul, ← hfg ω, ← hf _ hρ _ hω0, ← hω] at h₂
    refine (euclideanCliffordCoordinateEquiv (n + 1)).injective (h₁.unique ?_)
    convert h₂ using 2 with k
    rw [map_smul, map_add, sphereRestrict_apply, sphereRestrict_apply,
      cliffordPolynomialRealize_polynomialPosition]
    rfl
  refine ⟨A, B, hAB, 1 - r, by linarith, hmono, hhas, hval, fun Ω G hΩ hΩc hΩs hG hp₀ hG0 => ?_⟩
  obtain ⟨p₀, hp₀Ω, hp₀0⟩ := hp₀
  refine eqOn_of_smoothCKMonogenicOnNhd hn1 hΩ hΩc hG (hmono.mono hΩs) hΩ subset_rfl hp₀Ω hp₀0
    fun p hp hp0 => ?_
  have hx : p.2 ≠ 0 := fun h => by
    have := (hΩs hp).1
    rw [h] at this
    simp [euclideanNorm, euclideanNormSq] at this
  rw [hG0 p hp hp0, ← hval p.2 hx]
  congr 1
  exact Prod.ext hp0.symm rfl

end Homogeneous

end CliffordAnalysis
