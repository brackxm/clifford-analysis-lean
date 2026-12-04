/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.GeneralizedCKPowerSeries
public import CliffordAnalysis.Spherical.GeneralizedTaylor
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Taylor coefficient of the generalized CK extension of a power series

[DSS92, II.5.1, Theorem 5.1.1, p. 265]: the generalized CK extension `f` of `P_k(x) A₀(y)` determines
`A₀` through `P_k(ξ) A₀(y) = lim_{ρ → 0} ρ^{−k} f(ρξ, y)`. For the series `generalizedCKPowerSeries`
of `Harmonic/GeneralizedCKPowerSeries.lean`, with `A₀(y) = ∑_α y^α a_α` (`generalizedCKAxisSeries`):

* `tendsto_generalizedCKPowerSeries_blockScale` — **`ρ^{−k} f(ρ x_S, y) → P(x) A₀(y)` as `ρ → 0+`**, at every point of the
  convergence region `C ‖z‖ < R`.

## The argument

The term `c_l x_S^l ∂_T^l (y^α P a_α)` is homogeneous of degree `k + l` in the variables of `S`
(`blockEuler_left_generalizedCKTerm`, `cliffordPolynomialRealize_blockScale_of_blockEuler`), so
`ρ^{−k} GCK(P y^α a_α)(ρ x_S, y) = ∑_l ρ^l c_l (x_S^l ∂_T^l (y^α P a_α))(x, y)`, a polynomial in `ρ` with value
`y^α P(x) a_α` at `ρ = 0`. For `0 < ρ ≤ 1` its norm is bounded by the sum of the norms of the terms, which
`sum_norm_realize_generalizedCKExtension_term_le` bounds by a summable sequence; Tannery's theorem
(`tendsto_tsum_of_dominated_convergence`) passes to the limit under the sum over `α`.

## Deviations from the source

The source writes `ρ^{−k} f(ρξ, y)` with `ξ` on the unit sphere of `ℝ^p`; here any point `z`, scaled
in the variables of `S` (`blockScale`). `A₀` is one power series around `0`
(`Harmonic/GeneralizedCKPowerSeries.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Set
open scoped ENNReal NNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **`A₀(y) = ∑_α y^α a_α`**, summed in coordinates. -/
def generalizedCKAxisSeries (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (z : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' α, MvPolynomial.eval z (MvPolynomial.monomial α 1) • 𝔈 (a α))

theorem blockEuler_generalizedCKPowerInput {S : Finset (Fin n)} {k : ℕ} {P : CliffordPolynomial n}
    (hPE : blockEuler S P = (k : ℝ) • P) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ α, a α ≠ 0 → ∀ s ∈ S, α s = 0) (α : Fin n →₀ ℕ) :
    blockEuler S (polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P)) =
      (k : ℝ) • polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P) := by
  by_cases h0 : a α = 0
  · have : polynomialRightMul (a α) P = 0 := by rw [h0]; exact polynomialRightMul_zero_left P
    rw [this, map_zero, map_zero, smul_zero]
  · have hq : ∀ s ∈ S, MvPolynomial.pderiv s (MvPolynomial.monomial α (1 : ℝ)) = 0 :=
      fun s hs => pderiv_monomial_eq_zero (ha α h0 s hs) 1
    rw [blockEuler_polyScalarMul_of_pderiv_eq_zero hq, ← polynomialRightMul_blockEuler, hPE, map_smul,
      LinearMap.map_smul_of_tower]

/-- `ρ^{−k} GCK(P y^α a_α)(ρ x_S, y) = ∑_l ρ^l c_l (x_S^l ∂_T^l (y^α P a_α))(x, y)`. -/
theorem generalizedCKPowerTerm_blockScale {S T : Finset (Fin n)} (hST : Disjoint S T) {k : ℕ}
    {P : CliffordPolynomial n} (hPE : blockEuler S P = (k : ℝ) • P)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n} (ha : ∀ α, a α ≠ 0 → ∀ s ∈ S, α s = 0)
    (α : Fin n →₀ ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (z : EuclideanPoint n) :
    (ρ ^ k)⁻¹ • 𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P a α)
        (blockScale S ρ z)) =
      ∑ l ∈ range (α.degree + 1), ρ ^ l • 𝔈 (cliffordPolynomialRealize n
          (generalizedCKCoeff S.card k l •
        (blockPosition S)^[l] ((blockDirac T)^[l]
          (polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P)))) z) := by
  have hES := blockEuler_generalizedCKPowerInput hPE ha α
  rw [generalizedCKPowerTerm, generalizedCKExtension, map_sum, Finset.sum_apply, map_sum,
      Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hE := blockEuler_left_generalizedCKTerm hST hES l
  have hE' : blockEuler S (generalizedCKCoeff S.card k l • (blockPosition S)^[l] ((blockDirac T)^[l]
      (polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P)))) =
      ((k + l : ℕ) : ℝ) • (generalizedCKCoeff S.card k l • (blockPosition S)^[l] ((blockDirac T)^[l]
        (polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P)))) := by
    rw [map_smul, hE, smul_comm]
  rw [cliffordPolynomialRealize_blockScale_of_blockEuler S hE', map_smul, smul_smul, pow_add,
    inv_mul_cancel_left₀ (pow_ne_zero _ hρ)]

/-- **The Taylor coefficient** [DSS92, II.5.1, Theorem 5.1.1, p. 265]: at a point `z` of the
convergence region, `ρ^{−k} f(ρ x_S, y) → P(x) A₀(y)` as `ρ → 0+` for the generalized CK extension
`f = ∑_α GCK(P y^α a_α)` of `P(x) A₀(y)`, `A₀(y) = ∑_α y^α a_α`. -/
theorem tendsto_generalizedCKPowerSeries_blockScale {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hS : S.Nonempty) {k : ℕ} {P : CliffordPolynomial n} (hPE : blockEuler S P = (k : ℝ) • P)
    (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n} (ha : ∀ α, a α ≠ 0 → ∀ s ∈ S, α s = 0)
    {R : ℝ≥0∞} (hsum : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun α => ‖𝔈 (a α)‖ * (r : ℝ) ^ α.degree)
    {z : EuclideanPoint n} (hz : ENNReal.ofReal (generalizedCKRadiusConst n T * ‖z‖) < R) :
    Tendsto (fun ρ : ℝ => 𝔈 ((ρ ^ k)⁻¹ • generalizedCKPowerSeries S T k P a (blockScale S ρ z)))
        (𝓝[>] 0)
      (𝓝 (𝔈 (cliffordPolynomialRealize n P z * generalizedCKAxisSeries a z))) := by
  have hS1 : 1 ≤ S.card := Finset.card_pos.2 hS
  set C := generalizedCKRadiusConst n T
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst T
  have hz0 : 0 ≤ C * ‖z‖ := by positivity
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hz
  have hCr : C * ‖z‖ < r := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hz0] at hr1
    exact hr1
  have hzr : ‖z‖ ≤ r := le_trans (le_mul_of_one_le_left (norm_nonneg _) hC) hCr.le
  have hzi : ∀ i, |z i| ≤ ‖z‖ := fun i => (Real.norm_eq_abs (z i)).symm.le.trans (norm_le_pi_norm z i)
  set K := ‖cliffordMulCoord n‖
  set M := ‖𝔈 (cliffordPolynomialRealize n P z)‖
  -- the terms
  set v : (Fin n →₀ ℕ) → ℕ → EuclideanCliffordCoordinates n := fun α l =>
    𝔈 (cliffordPolynomialRealize n (generalizedCKCoeff S.card k l •
        (blockPosition S)^[l] ((blockDirac T)^[l]
      (polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (a α) P)))) z) with hv
  set F : ℝ → (Fin n →₀ ℕ) → EuclideanCliffordCoordinates n := fun ρ α =>
    ∑ l ∈ range (α.degree + 1), ρ ^ l • v α l with hF
  have hPaT : ∀ α, ∀ t ∈ T, polynomialPartialDerivative t (polynomialRightMul (a α) P) = 0 := fun α t ht => by
    rw [← polynomialRightMul_polynomialPartialDerivative, hPT t ht, map_zero]
  -- the left-hand side is `∑' α, F ρ α` for `ρ > 0`
  have hlhs : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∑' α, F ρ α = 𝔈 ((ρ ^ k)⁻¹ • generalizedCKPowerSeries S T k P a (blockScale S ρ z)) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [map_smul, generalizedCKPowerSeries, LinearEquiv.apply_symm_apply, ← tsum_const_smul'']
    exact tsum_congr fun α => (generalizedCKPowerTerm_blockScale hST hPE ha α (ne_of_gt hρ) z).symm
  -- the limit of each term
  have hab : ∀ α, Tendsto (fun ρ => F ρ α) (𝓝[>] 0) (𝓝 (v α 0)) := fun α => by
    have hc : Continuous fun ρ : ℝ => F ρ α :=
      continuous_finsetSum _ fun l _ => (continuous_pow l).smul continuous_const
    have h0 : F 0 α = v α 0 := by
      simp only [hF]
      rw [Finset.sum_range_succ']
      simp
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- the bound
  set u : (Fin n →₀ ℕ) → ℝ := fun α => (r : ℝ) ^ α.degree * (K * M * ‖𝔈 (a α)‖)
  have hu : Summable u := by
    refine ((hsum r hr2).mul_left (K * M)).congr fun α => ?_
    simp only [u]; ring
  have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ α, ‖F ρ α‖ ≤ u α := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ρ hρ α
    have hs := sum_norm_realize_generalizedCKExtension_term_le hS1 k (norm_nonneg z) hzi α (hPaT α)
    rw [cliffordPolynomialRealize_polynomialRightMul] at hs
    calc ‖F ρ α‖ ≤ ∑ l ∈ range (α.degree + 1), ‖ρ ^ l • v α l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ range (α.degree + 1), ‖v α l‖ := Finset.sum_le_sum fun l _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hρ.1]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.1.le hρ.2)
      _ ≤ (C * ‖z‖) ^ α.degree * ‖𝔈 (cliffordPolynomialRealize n P z * a α)‖ := hs
      _ ≤ (r : ℝ) ^ α.degree * (K * M * ‖𝔈 (a α)‖) := by
          gcongr
          exact norm_euclideanCliffordCoordinateEquiv_mul_le _ _
  have ht := tendsto_tsum_of_dominated_convergence hu hab hbound
  -- the limit
  set w : (Fin n →₀ ℕ) → EuclideanCliffordCoordinates n := fun α =>
    MvPolynomial.eval z (MvPolynomial.monomial α 1) • 𝔈 (a α) with hw
  have hws : Summable w := Summable.of_norm_bounded (hsum r hr2) fun α => by
    have he := abs_eval_monomial_le hzi α 1
    rw [abs_one, one_mul] at he
    rw [hw, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (he.trans (pow_le_pow_left₀ (norm_nonneg _) hzr _)) (norm_nonneg _)
  set Φ := cliffordMulCoord n (𝔈 (cliffordPolynomialRealize n P z)) with hΦ
  have hv0 : ∀ α, v α 0 = Φ (w α) := fun α => by
    simp only [hv, hw, Function.iterate_zero, id, generalizedCKCoeff, one_smul]
    rw [cliffordPolynomialRealize_polyScalarMul, cliffordPolynomialRealize_polynomialRightMul, map_smul,
      map_smul, hΦ, cliffordMulCoord_apply]
  have hlim : ∑' α, v α 0 = 𝔈 (cliffordPolynomialRealize n P z * generalizedCKAxisSeries a z) := by
    rw [tsum_congr hv0, ← Φ.map_tsum hws, hΦ, ← cliffordMulCoord_apply, generalizedCKAxisSeries,
      LinearEquiv.apply_symm_apply]
  rw [hlim] at ht
  exact ht.congr' hlhs

end CliffordAnalysis
