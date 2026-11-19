/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.FueterSeriesCoefficients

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
  degree into `∑ₖ p_k(x − y, …)` and by exponent into `∑_α`
  (`hasSum_smul_tsum_fiber`, `prod_eq_prod_ckWordExponent`).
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
    (p k fun _ => h) = ∑ l : Fin k → Fin n, (∏ j, h (l j)) • multilinearSeriesCoeff p ⟨k, l⟩ := by
  classical
  conv_lhs => rw [show (fun _ : Fin k => h) = fun _ => ∑ i, h i • Pi.single (M := fun _ => ℝ) i 1
    from funext fun _ => pi_eq_sum_univ' h]
  rw [(p k).map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(p k).map_smul_univ]
  rfl

/-- `‖p_k(e_{l₁}, …, e_{l_k})‖ ≤ ‖p_k‖` in the sup norm. -/
theorem norm_multilinearSeriesCoeff_le (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E)
    (q : Σ k, Fin k → Fin n) : ‖multilinearSeriesCoeff p q‖ ≤ ‖p q.1‖ := by
  refine ((p q.1).le_opNorm _).trans (le_of_eq ?_)
  rw [Finset.prod_eq_one fun j _ => ?_, mul_one]
  classical
  rw [Pi.norm_single, norm_one]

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
    ‖∏ j, h (l j)‖ ≤ ‖h‖ ^ k := by
  rw [norm_prod]
  calc ∏ j, ‖h (l j)‖ ≤ ∏ _j : Fin k, ‖h‖ := by
        gcongr with j
        exact norm_le_pi_norm h (l j)
    _ = ‖h‖ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum over all sequences of `‖p_k‖ ρ^k` converges when `n ρ ≤ r` and `∑ₖ ‖p_k‖ rᵏ` does. -/
theorem summable_norm_mul_pow_sigma (p : FormalMultilinearSeries ℝ (EuclideanPoint n) E)
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hnρ : n * ρ ≤ r) (hs : Summable fun k => ‖p k‖ * r ^ k) :
    Summable fun q : (Σ k, Fin k → Fin n) => ‖p q.1‖ * ρ ^ q.1 := by
  refine (summable_sigma_of_nonneg fun q => by positivity).2 ⟨fun k => Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => by positivity) (fun k => ?_) hs
  have key : ∀ c : ℝ, ∑' _b : Fin k → Fin n, c = (n ^ k : ℕ) * c := fun c => by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  have h1 : (0 : ℝ) ≤ n * ρ := by positivity
  calc ∑' _b : Fin k → Fin n, ‖p k‖ * ρ ^ k = (n ^ k : ℕ) * (‖p k‖ * ρ ^ k) := key _
    _ = ‖p k‖ * (n * ρ) ^ k := by push_cast; ring
    _ ≤ ‖p k‖ * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hnρ k) (norm_nonneg _)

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
  obtain ⟨r', hr'0, hr'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr'0' : (0 : ℝ) < r' := by exact_mod_cast ENNReal.coe_pos.1 hr'0
  have hs := p.summable_norm_mul_pow (hr'r.trans_le hp.r_le)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (r' : ℝ) / (n + 1) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hnR : ∀ ρ, 0 ≤ ρ → ρ < R → n * ρ ≤ r' := fun ρ hρ hρR => by
    have : ρ * (n + 1) < r' := by rw [hRdef, lt_div_iff₀ (by positivity)] at hρR; exact hρR
    nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A : (Fin n →₀ ℕ) → E,
      A = fun α => ∑' q : {q // seqExponent q = α}, multilinearSeriesCoeff p q := ⟨_, rfl⟩
  -- the fibres converge absolutely
  have hfib : ∀ α, Summable fun q : {q // seqExponent (n := n) q = α} =>
      ‖multilinearSeriesCoeff p q‖ := fun α => by
    have hu := (summable_norm_mul_pow_sigma p (half_pos hR).le (hnR _ (half_pos hR).le
      (half_lt_self hR)) hs).subtype (fun q => seqExponent q = α)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hu.mul_right ((R / 2) ^ α.degree)⁻¹)
    have hq : q.1.1 = α.degree := (q.2 ▸ degree_seqExponent q.1).symm
    have hle := norm_multilinearSeriesCoeff_le p q
    simp only [Function.comp_apply]
    rw [hq] at hle ⊢
    rwa [mul_assoc, mul_inv_cancel₀ (pow_pos (half_pos hR) _).ne', mul_one]
  -- the main estimate, for `‖h‖ ≤ ρ < R`
  have hmain : ∀ h : EuclideanPoint n, ‖h‖ < R →
      HasSum (fun α => (α.prod fun i e => h i ^ e) • A α)
        (∑' q, (seqExponent q).prod (fun i e => h i ^ e) • multilinearSeriesCoeff p q) ∧
      Summable fun α => ‖(α.prod fun i e => h i ^ e) • A α‖ := fun h hh => by
    have hT : Summable fun q : (Σ k, Fin k → Fin n) =>
        ‖(seqExponent q).prod (fun i e => h i ^ e) • multilinearSeriesCoeff p q‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
        (summable_norm_mul_pow_sigma p (norm_nonneg h) (hnR _ (norm_nonneg h) hh) hs)
      rw [seqExponent, ← prod_eq_prod_ckWordExponent, norm_smul, mul_comm]
      exact mul_le_mul (norm_multilinearSeriesCoeff_le p q) (norm_prod_apply_le h q.2)
        (norm_nonneg _) (norm_nonneg _)
    exact hAdef ▸ hasSum_smul_tsum_fiber seqExponent (multilinearSeriesCoeff p)
      (fun α => α.prod fun i e => h i ^ e) hfib hT
  refine ⟨R, hR, A, fun ρ hρ hρR => ?_, fun x hx => ?_⟩
  · have hc : ‖(fun _ => ρ : EuclideanPoint n)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ).2 fun _ => by
      rw [Real.norm_of_nonneg hρ]
    refine ((hmain _ (hc.trans_lt hρR)).2).congr fun α => ?_
    rw [finsupp_prod_const_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg hρ _), mul_comm]
  · obtain ⟨h1, -⟩ := hmain (x - y) hx
    convert h1 using 1
    -- the value
    have hT : Summable fun q : (Σ k, Fin k → Fin n) =>
        (∏ j, (x - y) (q.2 j)) • multilinearSeriesCoeff p q := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
        (summable_norm_mul_pow_sigma p (norm_nonneg _) (hnR _ (norm_nonneg _) hx) hs))
      rw [norm_smul, mul_comm]
      exact mul_le_mul (norm_multilinearSeriesCoeff_le p q) (norm_prod_apply_le _ q.2)
        (norm_nonneg _) (norm_nonneg _)
    have hk := hT.hasSum.sigma fun k => hasSum_fintype (fun l : Fin k → Fin n =>
      (∏ j, (x - y) (l j)) • multilinearSeriesCoeff p ⟨k, l⟩)
    simp only [← multilinearSeries_apply_eq_sum] at hk
    have hball : x - y ∈ Metric.eball (0 : EuclideanPoint n) r := by
      have h2 : ‖x - y‖ < r' := lt_of_lt_of_le hx (by
        rw [hRdef]; exact div_le_self hr'0'.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
      refine mem_eball_zero_iff.2 (lt_of_le_of_lt ?_ hr'r)
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact h2.le)
    have hv := hp.hasSum hball
    rw [add_sub_cancel] at hv
    rw [hv.unique hk]
    congr 1
    funext q
    rw [seqExponent, ← prod_eq_prod_ckWordExponent]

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
