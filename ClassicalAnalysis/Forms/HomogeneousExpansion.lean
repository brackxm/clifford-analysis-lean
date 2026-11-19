/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.PolynomialEuler
public import ClassicalAnalysis.Forms.CoordinateSmooth
public import Mathlib.Analysis.Analytic.Uniqueness
public import ClassicalAnalysis.Calculus.CoordinatePolynomial

/-!
# The homogeneous expansion of a real-analytic form

[BDS05, §6, pp. 28–29].  A power series `∑ₖ pₖ(x, …, x)` at `0` (`FormalMultilinearSeries`) is a
series of homogeneous polynomials: `multilinearPoly` (`ClassicalAnalysis/Calculus/CoordinatePolynomial.lean`) turns
the `k`-linear map `pₖ` into the polynomial
`∑_{g : Fin k → Fin n} pₖ(e_{g 1}, …, e_{g k}) x_{g 1} ⋯ x_{g k}`, homogeneous of degree
`k` (`isHomogeneous_multilinearPoly`) with value `pₖ(x, …, x)` (`eval_multilinearPoly`).  For an
`r`-form whose coefficients have power series at `0` on the ball `B(0, R)`, the forms
`taylorForm r p k ∈ Φ_k^r` sum locally uniformly on `B(0, R)` to the form
(`tendstoLocallyUniformlyOn_taylorForm`).

The ball of convergence of the expansion is not the ball of analyticity: `(1 + t²)^{−1}` is
real-analytic on `ℝ` but no series `∑ₖ aₖtᵏ` converges to it on `(−2, 2)`
(`not_forall_tendsto_sum_pow_inv_one_add_sq`); the form `(1 + x₀²)^{−1} dx⁰ ∧ dx¹` on the ball
`B(0, 2) ⊆ ℝ²` is closed and real-analytic and no homogeneous expansion converges to it on the
ball (`not_forall_homogeneous_expansion_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Set MvPolynomial
open scoped NNReal ENNReal

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ### The homogeneous expansion of a form -/

/-- **The `k`-th homogeneous component of the power series of an `r`-form**: the coefficient of
`dx^A` (`#A = r`) is `x ↦ (p_A)ₖ(x, …, x)`. -/
def taylorForm (r : ℕ) (p : Finset (Fin n) → FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (k : ℕ) :
    Finset (Fin n) → MvPolynomial (Fin n) ℝ :=
  fun A => if A.card = r then multilinearPoly (p A k) else 0

theorem isPolyFormComponent_taylorForm (r : ℕ)
    (p : Finset (Fin n) → FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (k : ℕ) :
    IsPolyFormComponent k r (taylorForm r p k) := by
  refine ⟨fun A hA => by simp [taylorForm, hA], fun A => ?_⟩
  unfold taylorForm
  split_ifs
  · exact isHomogeneous_multilinearPoly _
  · exact isHomogeneous_zero _ _ _

/-- **The homogeneous expansion converges on the ball of the power series**: if the coefficients
of an `r`-form `ω` on `B(0, R)` have power series `p_A` at `0` on `B(0, R)`, then
`∑ₖ taylorForm r p k` converges to `ω` locally uniformly on `B(0, R)`. -/
theorem tendstoLocallyUniformlyOn_taylorForm {R : ℝ} {r : ℕ}
    {w : Finset (Fin n) → smoothOnZero (Metric.ball (0 : Fin n → ℝ) R)} (hw : IsFormDegree r w)
    {p : Finset (Fin n) → FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ}
    (hp : ∀ A, HasFPowerSeriesOnBall ((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) (p A) 0
      (ENNReal.ofReal R)) (A : Finset (Fin n)) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N, eval x (taylorForm r p k A))
      ((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) atTop (Metric.ball 0 R) := by
  by_cases hA : A.card = r
  · have h := (hp A).tendstoLocallyUniformlyOn
    rw [Metric.eball_ofReal] at h
    simp only [zero_add] at h
    simpa [taylorForm, hA, eval_multilinearPoly, FormalMultilinearSeries.partialSum] using h
  · have h0 : ((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) = fun _ => 0 := by
      rw [hw A hA]
      rfl
    rw [h0]
    simp only [taylorForm, hA, ↓reduceIte, map_zero, Finset.sum_const_zero]
    exact (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn

/-! ### `(1 + t²)^{−1}` -/

/-- The power series coefficients of `(1 + t²)^{−1}` at `0`: `(−1)^j` at `2j`, `0` at odd orders. -/
def invOneAddSqCoeff (k : ℕ) : ℝ := if Even k then (-1) ^ (k / 2) else 0

/-- **`(1 + t²)^{−1} = ∑ⱼ (−1)ʲ t^{2j}` on `(−1, 1)`**. -/
theorem hasFPowerSeriesOnBall_inv_one_add_sq :
    HasFPowerSeriesOnBall (fun t : ℝ => (1 + t ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ invOneAddSqCoeff) 0 (ENNReal.ofReal 1) where
  r_le := by
    rw [ENNReal.ofReal_one, ← ENNReal.coe_one]
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
      invOneAddSqCoeff]
    split_ifs <;> simp
  r_pos := by simp
  hasSum := fun {y} hy => by
    rw [Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs] at hy
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    have hg : HasSum (fun j : ℕ => (-y ^ 2) ^ j) (1 + y ^ 2)⁻¹ := by
      have h := hasSum_geometric_of_abs_lt_one (r := -y ^ 2) (by
        rw [abs_neg, abs_pow, sq_abs]
        exact (sq_lt_one_iff_abs_lt_one y).2 hy)
      rwa [sub_neg_eq_add] at h
    have hinj : Function.Injective fun j : ℕ => 2 * j := fun a b h => by simpa using h
    refine (hinj.hasSum_iff fun k hk => ?_).1 ?_
    · have he : ¬ Even k := fun he => hk ⟨k / 2, Nat.two_mul_div_two_of_even he⟩
      simp [invOneAddSqCoeff, he]
    · convert hg using 1
      funext j
      simp only [Function.comp_apply, invOneAddSqCoeff, even_two_mul, ↓reduceIte]
      rw [Nat.mul_div_cancel_left _ two_pos, pow_mul, ← mul_pow, neg_one_mul]

/-- **No power series converges to `(1 + t²)^{−1}` on `(−2, 2)`**, although `(1 + t²)^{−1}` is
real-analytic on `ℝ`: the coefficients are those of `∑ⱼ (−1)ʲ t^{2j}`, which diverges at
`t = 3/2`. -/
theorem not_forall_tendsto_sum_pow_inv_one_add_sq (a : ℕ → ℝ) :
    ¬ ∀ t : ℝ, |t| < 2 →
      Tendsto (fun N => ∑ k ∈ Finset.range N, a k * t ^ k) atTop (𝓝 (1 + t ^ 2)⁻¹) := by
  intro h
  -- the terms at `t = 3/2` tend to `0`
  have h32 := h (3 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hterm : Tendsto (fun k => a k * (3 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (h32.comp (tendsto_add_atTop_nat 1)).sub h32
    rw [sub_self] at this
    refine this.congr fun k => ?_
    simp [Finset.sum_range_succ]
  obtain ⟨C, hC⟩ := hterm.norm.bddAbove_range
  -- so the series `∑ aₖ tᵏ` has radius `≥ 3/2`
  set q := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : ENNReal.ofReal (3 / 2) ≤ q.radius := by
    refine q.le_radius_of_bound C fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ (by norm_num)]
    have := hC ⟨k, rfl⟩
    simpa [norm_mul, norm_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
  have hq : HasFPowerSeriesOnBall (fun t : ℝ => (1 + t ^ 2)⁻¹) q 0 (ENNReal.ofReal (3 / 2)) :=
    { r_le := hrad
      r_pos := by simp
      hasSum := fun {y} hy => by
        have hy' := hy
        rw [Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs] at hy'
        have hs : Summable fun k => q k fun _ => y :=
          (q.summable_norm_apply (Metric.eball_subset_eball hrad hy)).of_norm
        simp only [zero_add]
        convert hs.hasSum using 1
        refine tendsto_nhds_unique (h y (by linarith)) ?_
        convert hs.hasSum.tendsto_sum_nat using 2 with N
        simp [q, mul_comm] }
  -- the coefficients are those of `(1 + t²)^{−1}`
  have heq := hq.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hasFPowerSeriesOnBall_inv_one_add_sq.hasFPowerSeriesAt
  have hab : ∀ k, a k = invOneAddSqCoeff k := fun k => by
    have := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p k fun _ => (1 : ℝ)) heq
    simpa [q, FormalMultilinearSeries.ofScalars_apply_eq] using this
  -- and `|a_{2j} (3/2)^{2j}| = (9/4)ʲ ≥ 1`
  have hsub : Tendsto (fun j : ℕ => a (2 * j) * (3 / 2 : ℝ) ^ (2 * j)) atTop (𝓝 0) :=
    hterm.comp (tendsto_atTop_mono (fun j => by dsimp only [id]; omega) tendsto_id)
  obtain ⟨j, hj⟩ := (hsub.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))).exists
  simp only [hab, invOneAddSqCoeff, even_two_mul, ↓reduceIte] at hj
  rw [Nat.mul_div_cancel_left _ two_pos, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, pow_mul] at hj
  have : (1 : ℝ) ≤ (‖(3 / 2 : ℝ)‖ ^ 2) ^ j := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact one_le_pow₀ (by norm_num)
  linarith

/-! ### The printed claim -/

/-- The witness: `(1 + x₀²)^{−1} dx⁰ ∧ dx¹` on `B(0, 2) ⊆ ℝ²`. -/
def invOneAddSqForm : Finset (Fin 2) → smoothOnZero (Metric.ball (0 : Fin 2 → ℝ) 2) :=
  fun A => if A = Finset.univ then
    ⟨(Metric.ball (0 : Fin 2 → ℝ) 2).indicator fun x => (1 + x 0 ^ 2)⁻¹,
      indicator_mem_smoothOnZero (ContDiff.contDiffOn (by
        refine ContDiff.inv (by fun_prop) fun x => by positivity))⟩
  else 0

theorem invOneAddSqForm_univ_apply {x : Fin 2 → ℝ} (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 2) :
    ((invOneAddSqForm Finset.univ : smoothOnZero _) : (Fin 2 → ℝ) → ℝ) x = (1 + x 0 ^ 2)⁻¹ := by
  simp [invOneAddSqForm, Set.indicator_of_mem hx]

theorem isFormDegree_invOneAddSqForm : IsFormDegree 2 invOneAddSqForm := fun A hA => by
  have h : A ≠ Finset.univ := by
    rintro rfl
    exact hA (by simp)
  simp [invOneAddSqForm, h]

theorem analyticOnNhd_invOneAddSqForm (A : Finset (Fin 2)) :
    AnalyticOnNhd ℝ ((invOneAddSqForm A : smoothOnZero _) : (Fin 2 → ℝ) → ℝ)
      (Metric.ball 0 2) := by
  intro x hx
  by_cases hA : A = Finset.univ
  · subst hA
    have h : AnalyticAt ℝ (fun y : Fin 2 → ℝ => (1 + y 0 ^ 2)⁻¹) x := by
      refine AnalyticAt.inv ?_ (by positivity)
      exact analyticAt_const.add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
        0).analyticAt x |>.pow 2)
    refine h.congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => ?_)
    exact (invOneAddSqForm_univ_apply hy).symm
  · simp only [invOneAddSqForm, hA, ↓reduceIte, ZeroMemClass.coe_zero]
    exact analyticAt_const

/-- **[BDS05, §6, p. 28], as printed**: "let `ω^r` be a closed real-analytic `r`-form in a ball
`B(0, R)`; then `ω^r = ∑ₖ ω_k^r`, `ω_k^r ∈ Φ_k^r`, converges [on] `B(0, R)`".  False: the closed
real-analytic `2`-form `(1 + x₀²)^{−1} dx⁰ ∧ dx¹` on `B(0, 2) ⊆ ℝ²` is the sum of no series of
homogeneous polynomial forms on the ball; on the line `x = (t, 0)` the series would be a power
series converging to `(1 + t²)^{−1}` on `(−2, 2)`.  The expansion converges on the ball of
convergence of the power series (`tendstoLocallyUniformlyOn_taylorForm`). -/
theorem not_forall_homogeneous_expansion_printed :
    ¬ ∀ (n r : ℕ) (R : ℝ) (w : Finset (Fin n) → smoothOnZero (Metric.ball (0 : Fin n → ℝ) R)),
      IsFormDegree r w → (smoothFormCalculus Metric.isOpen_ball).d w = 0 →
      (∀ A, AnalyticOnNhd ℝ ((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) (Metric.ball 0 R)) →
      ∃ wk : ℕ → Finset (Fin n) → MvPolynomial (Fin n) ℝ, (∀ k, IsPolyFormComponent k r (wk k)) ∧
        ∀ A, ∀ x ∈ Metric.ball (0 : Fin n → ℝ) R, Tendsto
          (fun N => ∑ k ∈ Finset.range N, eval x (wk k A)) atTop
          (𝓝 (((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) x)) := by
  intro h
  have hd : (smoothFormCalculus Metric.isOpen_ball).d invOneAddSqForm = 0 :=
    ((smoothWeyl Metric.isOpen_ball).isFormDegree_d isFormDegree_invOneAddSqForm).eq_zero
      (by norm_num)
  obtain ⟨wk, hwk, hconv⟩ := h 2 2 2 invOneAddSqForm isFormDegree_invOneAddSqForm hd
    analyticOnNhd_invOneAddSqForm
  refine not_forall_tendsto_sum_pow_inv_one_add_sq
    (fun k => eval (Pi.single 0 1) (wk k Finset.univ)) fun t ht => ?_
  have hx : (t • Pi.single 0 1 : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) 2 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have : ‖(Pi.single 0 1 : Fin 2 → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    rw [this, mul_one]
    exact ht
  have h := hconv Finset.univ _ hx
  rw [invOneAddSqForm_univ_apply hx] at h
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
  refine h.congr fun N => Finset.sum_congr rfl fun k _ => ?_
  rw [eval_smul_of_isHomogeneous ((hwk k).2 Finset.univ), mul_comm]

end ClassicalAnalysis
