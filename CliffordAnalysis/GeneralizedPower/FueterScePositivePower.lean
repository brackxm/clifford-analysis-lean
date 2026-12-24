/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKKelvin

/-!
# The Fueter–Sce map on nonnegative powers

[DDG23, Theorem 4.4, p. 11, `ℓ ≥ 0`, and p. 14, after (4.8)], for odd `n = 2m + 1`, near the
axis.
The slice function of `z^ℓ` is the paravector power `(x₀ + x)^ℓ`
(`smoothAxial_holA_holB_pow`), the generalized CK extension of `x₀ᵏ` is the CK–Appell polynomial
`Q_k` (`generalizedCKAnalytic_pow_smul_one`, the source's `Q_k^m = GCK[x₀ᵏ]`), and so Fueter–Sce as
a generalized CK extension (`GeneralizedPower/FueterSceGeneralizedCK.lean`) gives

`Δᵐ [(x₀ + x)^ℓ] = γ_m ∏_{i<2m} (ℓ − i) Q_{ℓ−2m}(x₀, x)`
(`eqOn_smoothCKLaplacian_iterate_pow`)

near every axis point: `0` for `ℓ ≤ n − 2` (`eqOn_smoothCKLaplacian_iterate_pow_zero`), and for
`ℓ ≥ n − 1` a multiple of the monogenic monomial of positive order `GCK[x₀^{ℓ−n+1}]`, the source's
`τ_m[xˡ] ∝ P^{(ℓ+1−m)}`. With `GeneralizedPower/FueterSceNegativePower.lean` this is the source's
Theorem 4.4 for odd `n`, every `ℓ ∈ ℤ`. For `ℓ ≥ n − 1` the polynomial model has it already, with
the constant computed differently (`ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial`,
[DDG23, Corollary 4.9]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set ComplexConjugate
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The slice function of `zˡ` is `(x₀ + x)ˡ`**. Off the axis both are read through the algebra
map `ℂ → Cl_{0,n}`, `i ↦ x/|x|`. -/
theorem smoothAxial_holA_holB_pow (ℓ : ℕ) (p : ℝ × EuclideanPoint n) :
    smoothAxial n (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ) p = ckParavector p ^ ℓ := by
  by_cases h2 : p.2 = 0
  · rw [smoothAxial_holA_holB_of_eq_zero _ h2, ckParavector, h2, map_zero, add_zero,
      ← Complex.ofReal_pow, Complex.ofReal_re, ← Algebra.algebraMap_eq_smul_one, map_pow]
  · set s := euclideanNormSq p.2
    have hs : 0 < s :=
      (euclideanNormSq_nonneg _).lt_of_ne' fun h => h2 (euclideanNormSq_eq_zero_iff.1 h)
    set r := Real.sqrt s
    have hr : 0 < r := Real.sqrt_pos.2 hs
    have hrr : r * r = s := Real.mul_self_sqrt hs.le
    set J := r⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2
    have hJ : J * J = -1 := by
      rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul]
      have hk : r⁻¹ * r⁻¹ * -euclideanNormSq p.2 = -1 := by
        change r⁻¹ * r⁻¹ * -s = -1
        rw [← hrr]
        field_simp
      rw [hk, neg_smul, one_smul]
    set L := Complex.liftAux J hJ
    set z₀ : ℂ := p.1 + r * I
    have hc : (fun z : ℂ => z ^ ℓ) (conj z₀) = conj ((fun z : ℂ => z ^ ℓ) z₀) :=
      (map_pow (starRingEnd ℂ) z₀ ℓ).symm
    rw [smoothAxial_holA_holB_of_ne (f := fun z : ℂ => z ^ ℓ) h2 hc]
    have hL₀ : ∀ z : ℂ, L z = z.re • (1 : EuclideanCliffordAlgebra n) +
        (z.im / r) • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
      intro z
      rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one, smul_smul, div_eq_mul_inv]
    have hx : ckParavector p = L z₀ := by
      rw [hL₀, ckParavector]
      simp [z₀, hr.ne', Algebra.algebraMap_eq_smul_one]
    rw [hx, ← hL₀, ← map_pow]

/-- `xᵏ` is the slice function of `zᵏ`. -/
theorem ckParavector_pow_eq_smoothAxial (k : ℕ) :
    (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) =
      smoothAxial n (holA fun z => z ^ k) (holB fun z => z ^ k) :=
  funext fun p => (smoothAxial_holA_holB_pow k p).symm

/-- **The generalized CK extension of `x₀ᵏ` is the CK–Appell polynomial** `Q_k`
[DDG23, p. 14, after (4.8)], `n ≥ 1`. -/
theorem generalizedCKAnalytic_pow_smul_one (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (fun t => t ^ k • 𝔈 1) p = ckRealize n (ckAppellPolynomial n k) p := by
  classical
  set c : ℕ → EuclideanCliffordAlgebra n := fun i => if i = k then 1 else 0
  set R : ℝ := |p.1 - 0| + euclideanNorm p.2 + 1
  have hc : ∀ r, 0 ≤ r → r < R → Summable fun i => ‖𝔈 (c i)‖ * r ^ i := fun r _ _ =>
    summable_of_ne_finset_zero (s := {k}) fun i hi => by
      simp [c, Finset.mem_singleton.not.1 hi]
  have hfc : ∀ s, |s - 0| < R → s ^ k • 𝔈 1 = ∑' i, (s - 0) ^ i • 𝔈 (c i) := fun s _ => by
    rw [tsum_eq_single k fun i hi => by simp [c, hi]]
    simp [c]
  rw [← generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc (by simp [R]), generalizedCKSeries,
    tsum_eq_single k fun i hi => by simp [generalizedCKTerm, c, hi]]
  simp [generalizedCKTerm, c]

/-- The `2m`-th derivative of `zˡ` on the real axis. -/
theorem iteratedDeriv_pow_ofReal (ℓ r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun z : ℂ => z ^ ℓ) (t : ℂ) =
      (((∏ i ∈ Finset.range r, ((ℓ : ℝ) - i)) * t ^ (ℓ - r) : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_pow]
  push_cast
  rfl

/-- **The Fueter–Sce map on nonnegative powers** [DDG23, Theorem 4.4, p. 11, `ℓ ≥ 0`],
`n = 2m + 1`: near every axis point, `Δᵐ [(x₀ + x)ˡ] = γ_m ∏_{i<2m} (ℓ − i) Q_{ℓ−2m}`, where
`(x₀ + x)ˡ` is the slice function of `zˡ`. -/
theorem eqOn_smoothCKLaplacian_iterate_pow (m ℓ : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)))
      (fun p => (fueterSceConst m * ∏ i ∈ Finset.range (2 * m), ((ℓ : ℝ) - i)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (ℓ - 2 * m)) p)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ ℓ) univ := (differentiable_pow ℓ).differentiableOn
  have hint : ∀ z ∈ (univ : Set ℂ), (fun z : ℂ => z ^ ℓ) (conj z) = conj ((fun z : ℂ => z ^ ℓ) z) :=
    fun z _ => (map_pow (starRingEnd ℂ) z ℓ).symm
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m
      isOpen_univ hf hint
    (mem_univ (t₀ : ℂ))
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp]
  have hg : (fun t : ℝ => (fueterSceConst m *
      (iteratedDeriv (2 * m) (fun z : ℂ => z ^ ℓ) (t : ℂ)).re) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1) =
      fun t => (fueterSceConst m * ∏ i ∈ Finset.range (2 * m), ((ℓ : ℝ) - i)) •
        (t ^ (ℓ - 2 * m) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) := by
    funext t
    rw [iteratedDeriv_pow_ofReal, Complex.ofReal_re, smul_smul, mul_assoc]
  rw [hg, generalizedCKAnalytic_const_smul, generalizedCKAnalytic_pow_smul_one (by omega)]

/-- **`Δᵐ (x₀ + x)ˡ = 0` for `ℓ ≤ n − 2`** [DDG23, Theorem 4.4, p. 11, `0 ≤ ℓ ≤ m − 2`],
`n = 2m + 1`, near every axis point. -/
theorem eqOn_smoothCKLaplacian_iterate_pow_zero {m ℓ : ℕ} (hℓ : ℓ < 2 * m) (t₀ : ℝ) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)))
      0 (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_pow m ℓ t₀
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp]
  show (_ : ℝ) • _ = (0 : EuclideanCliffordAlgebra (2 * m + 1))
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hℓ) (sub_self _), mul_zero, zero_smul]

end CliffordAnalysis
