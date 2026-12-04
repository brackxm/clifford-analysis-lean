/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.FueterSeriesCoefficients
public import ClassicalAnalysis.PDE.MultiPowerSeriesAnalytic

/-!
# Analytic functions are given by multiple power series

[BDS82, 14.4, p. 110] takes its real-analytic data as multiple power series `∑_α (x − y)^α a_α`,
the library's `HasMultiPowerSeriesAt` (`CKSmooth/AnalyticCKExtension.lean`). This file shows that
mathlib's analyticity gives such series, so that the Cauchy–Kowalewski extensions of the library
apply to functions analytic in mathlib's sense.

* `multilinearSeries_apply_eq_sum` — `p_k(h, …, h) = ∑_{l ∈ {1,…,n}^k} h_{l₁} ⋯ h_{l_k}
  p_k(e_{l₁}, …, e_{l_k})`, by multilinearity.
* `summable_norm_mul_pow_sigma` — the `nᵏ` sequences of length `k` cost a factor `nᵏ`: if
  `∑ₖ ‖p_k‖ rᵏ` converges and `n ρ ≤ r`, then `∑_{k, l} ‖p_k‖ ρᵏ` does.
* `exists_hasSum_multiPowerSeries_of_hasFPowerSeriesOnBall` — **a convergent power series on
  `ℝⁿ` is a multiple power series**: if `g` has the power series `p` on a ball about `y`, then
  with `A_α = ∑_{α(l) = α} p_{|α|}(e_{l₁}, …)` and some `R > 0`, `∑_α ‖A_α‖ ρ^{|α|}` converges for
  `ρ < R` and `g(x) = ∑_α (x − y)^α A_α` for `‖x − y‖_∞ < R`. The double series over `(k, l)`
  converges absolutely for `‖x − y‖_∞ < r'/(n + 1)`, `r'` below the radius, and is regrouped by
  degree into `∑ₖ p_k(x − y, …)` and by exponent into `∑_α`. The proofs are the case `σ = Fin n`
  of the Clifford-free `ClassicalAnalysis.exists_hasSum_coordSeries_of_hasFPowerSeriesOnBall`
  and its lemmas (`ClassicalAnalysis/PDE/MultiPowerSeriesAnalytic.lean`).
* `hasMultiPowerSeriesAt_of_analyticAt` — **analytic in mathlib's sense implies
  `HasMultiPowerSeriesAt`**, for Clifford-valued functions read in coordinates.

## Deviations from the source

The source does not distinguish the two notions of real analyticity. The radius obtained,
`r'/(n + 1)` in the sup norm, is not optimal; `HasMultiPowerSeriesAt` asks only for some radius.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient `p_k(e_{l₁}, …, e_{l_k})` of a formal multilinear series on `ℝⁿ` at a
sequence `l` of coordinate directions. -/
def multilinearSeriesCoeff (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E) :
    (Σ k, Fin k → Fin n) → E :=
  fun q => p q.1 fun j => Pi.single (q.2 j) 1

/-- **A multilinear term in coordinates**: `p_k(h, …, h) = ∑_l h_{l₁} ⋯ h_{l_k} p_k(e_{l₁}, …)`. -/
theorem multilinearSeries_apply_eq_sum (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E)
    (k : ℕ) (h : EuclideanPoint n) :
    (p k fun _ => h) = ∑ l : Fin k → Fin n, (∏ j, h (l j)) • multilinearSeriesCoeff p ⟨k, l⟩ :=
  ClassicalAnalysis.coordSeries_apply_eq_sum p k h

/-- `‖p_k(e_{l₁}, …, e_{l_k})‖ ≤ ‖p_k‖` in the sup norm. -/
theorem norm_multilinearSeriesCoeff_le (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E)
    (q : Σ k, Fin k → Fin n) : ‖multilinearSeriesCoeff p q‖ ≤ ‖p q.1‖ :=
  ClassicalAnalysis.norm_coordSeriesCoeff_le p q

/-- The exponent `α(l)` of a sequence `l` of coordinate directions, on the sigma type. -/
def seqExponent (q : Σ k, Fin k → Fin n) : Fin n →₀ ℕ := ckWordExponent (List.ofFn q.2)

theorem degree_seqExponent (q : Σ k, Fin k → Fin n) : (seqExponent q).degree = q.1 := by
  rw [seqExponent, degree_ckWordExponent, List.length_ofFn]

/-- `∏ₖ ρ^{αₖ} = ρ^{|α|}`. -/
theorem finsupp_prod_const_pow (α : Fin n →₀ ℕ) (ρ : ℝ) :
    (α.prod fun _ e => ρ ^ e) = ρ ^ α.degree := by
  rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

/-- `|h_{l₁} ⋯ h_{l_k}| ≤ ‖h‖^k`. -/
theorem norm_prod_apply_le (h : EuclideanPoint n) {k : ℕ} (l : Fin k → Fin n) :
    ‖∏ j, h (l j)‖ ≤ ‖h‖ ^ k :=
  ClassicalAnalysis.norm_prod_coord_le h l

/-- The sum over all sequences of `‖p_k‖ ρ^k` converges when `n ρ ≤ r` and `∑ₖ ‖p_k‖ rᵏ` does. -/
theorem summable_norm_mul_pow_sigma (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E)
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hnρ : n * ρ ≤ r) (hs : Summable fun k => ‖p k‖ * r ^ k) :
    Summable fun q : (Σ k, Fin k → Fin n) => ‖p q.1‖ * ρ ^ q.1 :=
  ClassicalAnalysis.summable_norm_mul_pow_words p hρ (by rwa [Fintype.card_fin]) hs

/-- **A convergent power series on `ℝⁿ` is a multiple power series**: if `g` has the power series
`p` on the ball of radius `r` about `y`, then for some `R > 0` and coefficients
`A_α = ∑_{α(l) = α} p_{|α|}(e_{l₁}, …)`, `∑_α ‖A_α‖ ρ^{|α|}` converges for `ρ < R` and
`g(x) = ∑_α (x − y)^α A_α` for `‖x − y‖_∞ < R`. -/
theorem exists_hasSum_multiPowerSeries_of_hasFPowerSeriesOnBall [CompleteSpace E]
    {g : EuclideanPoint n → E} {p : FormalMultilinearSeries ℝ (EuclideanPoint n) E}
    {y : EuclideanPoint n} {r : ENNReal} (hp : HasFPowerSeriesOnBall g p y r) :
    ∃ R > 0, ∃ A : (Fin n →₀ ℕ) → E,
      (∀ ρ, 0 ≤ ρ → ρ < R → Summable fun α => ‖A α‖ * ρ ^ α.degree) ∧
        ∀ x, ‖x - y‖ < R → HasSum (fun α => (α.prod fun i e => (x - y) i ^ e) • A α) (g x) := by
  obtain ⟨R, hR, A, hA, hsum⟩ :=
    ClassicalAnalysis.exists_hasSum_coordSeries_of_hasFPowerSeriesOnBall hp
  refine ⟨R, hR, A, hA, fun x hx => ?_⟩
  convert hsum x hx using 3 with α
  exact Finsupp.prod_fintype _ _ fun _ => pow_zero _

/-- **A function analytic at a point in mathlib's sense has a multiple power series there**:
the Clifford-valued `f` on `ℝⁿ` with coordinates analytic at `y` satisfies
`HasMultiPowerSeriesAt f y`. -/
theorem hasMultiPowerSeriesAt_of_analyticAt
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y : EuclideanPoint n}
    (hf : AnalyticAt ℝ (fun x => euclideanCliffordCoordinateEquiv n (f x)) y) :
    HasMultiPowerSeriesAt f y := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨R, hR, A, hA, hsum⟩ := exists_hasSum_multiPowerSeries_of_hasFPowerSeriesOnBall hp
  refine ⟨R, hR, fun α => (euclideanCliffordCoordinateEquiv n).symm (A α), fun ρ h0 h1 => ?_,
    fun x hx => ?_⟩
  · simpa using hA ρ h0 h1
  · rw [← (euclideanCliffordCoordinateEquiv n).symm_apply_apply (f x), (hsum x hx).tsum_eq.symm]
    simp

end CliffordAnalysis
