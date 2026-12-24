/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfile
public import ClassicalAnalysis.Gegenbauer.UniformBound
public import ClassicalAnalysis.Gegenbauer.WeightedIntegral
public import ClassicalAnalysis.Sphere.Polar

/-!
# Gegenbauer–Bessel series with polynomially bounded coefficients

Clifford-free.  [DBDS11, §3, pp. 7–8].  For `μ > 0` and coefficients `a_k ∈ ℂ` with
`|a_k| ≤ C (k + 1)^N` (`CoeffPolyBounded`, the paper's "`α_k` a fixed rational function of `k`"),
the series

`S(w, z) = ∑_k a_k z^{−μ} J_{k+μ}(z) C_k^μ(w)`   (`besselGegenbauerSeries`)

converges absolutely and uniformly in `w ∈ [−1, 1]` for each `z > 0`: by `|z^{−μ} J_{k+μ}(z)| ≤
2^{−μ}(z/2)^k/Γ(k + μ + 1)` (the paper's estimate from the integral representation, here from
`|Λ_ν| ≤ 1/Γ(ν + 1)`), `|C_k^μ(w)| ≤ C_k^μ(1) ≤ (1 + 2μ)^k` and `k! Γ(μ + 1) ≤ Γ(k + μ + 1)`
(`norm_mul_besselGegenbauerTerm_le`, `summable_besselGegenbauerMajorant`).  Its Gegenbauer moments
are taken term by term (`integral_besselGegenbauerSeries_mul_gegenbauer`):

`∫_{−1}^{1} S(t, z) (1 − t²)^{μ−1/2} C_k^μ(t) dt = a_k z^{−μ} J_{k+μ}(z) h_k^μ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- **Polynomially bounded coefficients**: `|a_k| ≤ C (k + 1)^N`. -/
def CoeffPolyBounded (a : ℕ → ℂ) : Prop := ∃ C N, ∀ k, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N

/-- **The Gegenbauer–Bessel series** `∑_k a_k z^{−μ} J_{k+μ}(z) C_k^μ(w)`. -/
def besselGegenbauerSeries (μ : ℝ) (a : ℕ → ℂ) (w z : ℝ) : ℂ :=
  ∑' k, a k * (besselGegenbauerTerm μ k w z : ℂ)

/-- `C_k^μ(1) ≤ (1 + 2μ)^k` for `μ ≥ 0`. -/
theorem gegenbauerPolynomial_eval_one_le_pow {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    (gegenbauerPolynomial μ k).eval 1 ≤ (1 + 2 * μ) ^ k := by
  rw [gegenbauerPolynomial_eval_one, div_le_iff₀ (by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    push_cast
    have h0 : 0 ≤ (ascPochhammer ℝ k).eval (2 * μ) := (ascPochhammer_nonneg (by positivity))
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : 2 * μ + k ≤ (1 + 2 * μ) * (k + 1) := by nlinarith
    calc (ascPochhammer ℝ k).eval (2 * μ) * (2 * μ + k)
        ≤ (1 + 2 * μ) ^ k * (k ! : ℝ) * ((1 + 2 * μ) * (k + 1)) :=
          mul_le_mul ih h1 (by linarith) (by positivity)
      _ = _ := by ring
where
  ascPochhammer_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ {n : ℕ}, 0 ≤ (ascPochhammer ℝ n).eval x
    | 0 => by simp
    | n + 1 => by
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg (ascPochhammer_nonneg hx) (by positivity)

/-- `k! Γ(μ + 1) ≤ Γ(k + μ + 1)` for `μ ≥ 0`. -/
theorem factorial_mul_gamma_le_gamma {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    (k ! : ℝ) * Gamma (μ + 1) ≤ Gamma (k + μ + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [Nat.factorial_succ,
      show ((k + 1 : ℕ) : ℝ) + μ + 1 = ((k : ℝ) + μ + 1) + 1 by push_cast; ring,
      Gamma_add_one (s := (k : ℝ) + μ + 1) (by positivity : (0 : ℝ) < (k : ℝ) + μ + 1).ne']
    push_cast
    have hG := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)).le
    have : ((k : ℝ) + 1) * (k ! : ℝ) * Gamma (μ + 1) ≤ ((k : ℝ) + μ + 1) * Gamma (k + μ + 1) :=
      by rw [mul_assoc]; exact mul_le_mul (by linarith) ih (by positivity) (by positivity)
    linarith

/-- `|z^{−μ} J_{k+μ}(z)| ≤ 2^{−μ} (z/2)^k / Γ(k + μ + 1)` for `μ ≥ 0`, `z > 0`. -/
theorem abs_rpow_neg_mul_besselJ_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    |z ^ (-μ) * besselJ ((k : ℝ) + μ) z| ≤ 2 ^ (-μ) * (z / 2) ^ k / Gamma (k + μ + 1) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, rpow_add (by positivity), rpow_natCast]
  have hΛ := abs_normalizedBessel_le_inv_gamma (ν := (k : ℝ) + μ) (by linarith) (sq_nonneg z)
  have e : z ^ (-μ) * ((z / 2) ^ k * (z / 2) ^ μ * normalizedBessel ((k : ℝ) + μ) (z ^ 2)) =
      2 ^ (-μ) * (z / 2) ^ k * normalizedBessel ((k : ℝ) + μ) (z ^ 2) := by
    rw [div_rpow hz.le (by norm_num), rpow_neg hz.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : z ^ μ ≠ 0 := (rpow_pos_of_pos hz μ).ne'
    field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-μ) * (z / 2) ^ k), div_eq_mul_inv,
    show (k : ℝ) + μ + 1 = ((k : ℝ) + μ) + 1 by ring]
  exact mul_le_mul_of_nonneg_left hΛ (by positivity)

/-- **The term bound** `|z^{−μ} J_{k+μ}(z) C_k^μ(w)| ≤ 2^{−μ} (1 + 2μ)^k (z/2)^k/(k! Γ(μ + 1))`,
`μ > 0`, `|w| ≤ 1`, `z > 0`. -/
theorem abs_besselGegenbauerTerm_le {μ : ℝ} (hμ : 0 < μ) (k : ℕ) {w z : ℝ}
    (hw : w ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    |besselGegenbauerTerm μ k w z| ≤
      2 ^ (-μ) * (1 + 2 * μ) ^ k * (z / 2) ^ k / ((k ! : ℝ) * Gamma (μ + 1)) := by
  rw [besselGegenbauerTerm, abs_mul]
  have h1 := abs_rpow_neg_mul_besselJ_le hμ.le k hz
  have h2 := (abs_gegenbauerPolynomial_eval_le_eval_one hμ k hw).trans
    (gegenbauerPolynomial_eval_one_le_pow hμ.le k)
  have h3 := factorial_mul_gamma_le_gamma hμ.le k
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)
  calc |z ^ (-μ) * besselJ ((k : ℝ) + μ) z| * |(gegenbauerPolynomial μ k).eval w|
      ≤ 2 ^ (-μ) * (z / 2) ^ k / Gamma (k + μ + 1) * (1 + 2 * μ) ^ k :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ (-μ) * (z / 2) ^ k / ((k ! : ℝ) * Gamma (μ + 1)) * (1 + 2 * μ) ^ k := by
        gcongr
    _ = _ := by ring

/-- **The majorant** `C N! e 2^{−μ}/Γ(μ + 1) (e(1 + 2μ)z/2)^k/k!`. -/
def besselGegenbauerMajorant (μ C : ℝ) (N : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  C * N ! * exp 1 * 2 ^ (-μ) / Gamma (μ + 1) * ((exp 1 * (1 + 2 * μ) * z / 2) ^ k / k !)

theorem summable_besselGegenbauerMajorant (μ C : ℝ) (N : ℕ) (z : ℝ) :
    Summable (besselGegenbauerMajorant μ C N z) :=
  (Real.summable_pow_div_factorial _).mul_left _

/-- `(k + 1)^N ≤ N! e^{k+1}`. -/
theorem add_one_pow_le (N k : ℕ) : ((k : ℝ) + 1) ^ N ≤ N ! * (exp 1 * exp 1 ^ k) := by
  have h := Real.pow_div_factorial_le_exp _ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) N
  rw [div_le_iff₀ (by positivity)] at h
  rw [← exp_nat_mul, ← exp_add, show 1 + (k : ℝ) * 1 = k + 1 by ring]
  linarith

/-- **The bound by the majorant**, `|a_k| ≤ C (k + 1)^N`. -/
theorem norm_mul_besselGegenbauerTerm_le {μ : ℝ} (hμ : 0 < μ) {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ k, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N) (k : ℕ) {w z : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1)
    (hz : 0 < z) :
    ‖a k * (besselGegenbauerTerm μ k w z : ℂ)‖ ≤ besselGegenbauerMajorant μ C N z k := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (ha 0)
    simpa using this
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)
  calc ‖a k‖ * |besselGegenbauerTerm μ k w z|
      ≤ (C * (N ! * (exp 1 * exp 1 ^ k))) *
          (2 ^ (-μ) * (1 + 2 * μ) ^ k * (z / 2) ^ k / ((k ! : ℝ) * Gamma (μ + 1))) :=
        mul_le_mul ((ha k).trans (mul_le_mul_of_nonneg_left (add_one_pow_le N k) hC))
          (abs_besselGegenbauerTerm_le hμ k hw hz) (abs_nonneg _) (by positivity)
    _ = _ := by
        rw [besselGegenbauerMajorant,
          show exp 1 * (1 + 2 * μ) * z / 2 = exp 1 * (1 + 2 * μ) * (z / 2) by ring, mul_pow,
          mul_pow]
        field_simp

/-- The coefficients `k ↦ β_{k+1}` are polynomially bounded with `β`. -/
theorem CoeffPolyBounded.shift {β : ℕ → ℂ} (hβ : CoeffPolyBounded β) :
    CoeffPolyBounded fun j => β (j + 1) := by
  obtain ⟨C, N, hC⟩ := hβ
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * 2 ^ N, N, fun j => (hC (j + 1)).trans ?_⟩
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  push_cast
  rw [mul_assoc, ← mul_pow]
  gcongr
  linarith

variable {μ : ℝ} {a : ℕ → ℂ}

/-- The series converges absolutely, `|w| ≤ 1`, `z > 0`. -/
theorem summable_besselGegenbauerSeriesC (hμ : 0 < μ) (ha : CoeffPolyBounded a) {w z : ℝ}
    (hw : w ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    Summable fun k => a k * (besselGegenbauerTerm μ k w z : ℂ) := by
  obtain ⟨C, N, hC⟩ := ha
  exact Summable.of_norm_bounded (summable_besselGegenbauerMajorant μ C N z)
    fun k => norm_mul_besselGegenbauerTerm_le hμ hC k hw hz

theorem hasSum_besselGegenbauerSeries (hμ : 0 < μ) (ha : CoeffPolyBounded a) {w z : ℝ}
    (hw : w ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    HasSum (fun k => a k * (besselGegenbauerTerm μ k w z : ℂ)) (besselGegenbauerSeries μ a w z) :=
  (summable_besselGegenbauerSeriesC hμ ha hw hz).hasSum

/-- The series is continuous in `w ∈ [−1, 1]`, `z > 0`. -/
theorem continuousOn_besselGegenbauerSeriesC (hμ : 0 < μ) (ha : CoeffPolyBounded a) {z : ℝ}
    (hz : 0 < z) : ContinuousOn (fun w => besselGegenbauerSeries μ a w z) (Icc (-1) 1) := by
  obtain ⟨C, N, hC⟩ := ha
  refine continuousOn_tsum (u := besselGegenbauerMajorant μ C N z) (fun k => ?_)
    (summable_besselGegenbauerMajorant μ C N z)
    fun k w hw => norm_mul_besselGegenbauerTerm_le hμ hC k hw hz
  refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).continuousOn
  simp only [besselGegenbauerTerm]
  exact continuous_const.mul (Polynomial.continuous _)

/-- **The Gegenbauer moments of the series, term by term**: for `μ > 0`, `z > 0`,
`∫_{−1}^{1} S(t, z) (1 − t²)^{μ−1/2} C_k^μ(t) dt = a_k z^{−μ} J_{k+μ}(z) h_k^μ`,
`h_k^μ = ∫_{−1}^{1} (1 − t²)^{μ−1/2} (C_k^μ)²`. -/
theorem integral_besselGegenbauerSeries_mul_gegenbauer (hμ : 0 < μ) (ha : CoeffPolyBounded a)
    {z : ℝ} (hz : 0 < z) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries μ a t z *
        (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) =
      a k * ((z ^ (-μ) * besselJ ((k : ℝ) + μ) z *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t ^ 2 : ℝ)
          : ℂ) := by
  obtain ⟨C, N, hC⟩ := id ha
  set W : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t
  have hW : IntervalIntegrable W volume (-1) 1 :=
    intervalIntegrable_gegenbauerIntegrand (by linarith) _
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -1)
      (b := 1)
    (F := fun n t => a n * (besselGegenbauerTerm μ n t z : ℂ) * (W t : ℂ))
    (f := fun t => besselGegenbauerSeries μ a t z * (W t : ℂ))
    (fun n t => besselGegenbauerMajorant μ C N z n * |W t|) (fun n => ?_) (fun n => ?_)
    (Filter.Eventually.of_forall fun t _ => (summable_besselGegenbauerMajorant μ C N z).mul_right _)
    ?_ (Filter.Eventually.of_forall fun t ht => ?_)
  · rw [hs.tsum_eq.symm, tsum_eq_single k]
    · simp only [W, besselGegenbauerTerm]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast
      ring
    · intro n hn
      have h0 := integral_gegenbauerPolynomial_mul_gegenbauerPolynomial (by linarith : -1 / 2 < μ)
          hn
      have e : ∀ t, a n * (besselGegenbauerTerm μ n t z : ℂ) * (W t : ℂ) =
          (a n * (z ^ (-μ) * besselJ ((n : ℝ) + μ) z : ℝ)) * (((1 - t ^ 2) ^ (μ - 1 / 2) *
            ((gegenbauerPolynomial μ n).eval t * (gegenbauerPolynomial μ k).eval t) : ℝ) : ℂ) :=
        fun t => by simp only [W, besselGegenbauerTerm]; push_cast; ring
      simp only [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, h0,
        Complex.ofReal_zero, mul_zero]
  · refine (Continuous.aestronglyMeasurable ?_).restrict.mul
      (Complex.measurable_ofReal.comp_aemeasurable ?_).aestronglyMeasurable
    · exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (Polynomial.continuous _)))
    · exact (((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).mul
        (Polynomial.continuous _).measurable).aemeasurable
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)] at ht; exact ⟨ht.1.le, ht.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_mul_besselGegenbauerTerm_le hμ hC n ht' hz)
      (abs_nonneg _)
  · simp_rw [tsum_mul_right]
    exact hW.abs.const_mul _
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)] at ht; exact ⟨ht.1.le, ht.2⟩
    exact (hasSum_besselGegenbauerSeries hμ ha ht' hz).mul_right _

/-- `∑_k (e(1 + 2μ)z/2)^k/k! = exp(e(1 + 2μ)z/2)`: the sum of the majorant. -/
theorem hasSum_besselGegenbauerMajorant (μ C : ℝ) (N : ℕ) (z : ℝ) :
    HasSum (besselGegenbauerMajorant μ C N z)
      (C * N ! * exp 1 * 2 ^ (-μ) / Gamma (μ + 1) * exp (exp 1 * (1 + 2 * μ) * z / 2)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (exp 1 * (1 + 2 * μ) * z / 2)
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.mul_left _

/-- **The exponential bound** `|S(w, z)| ≤ C N! e 2^{−μ}/Γ(μ + 1) exp(e(1 + 2μ)z/2)`. -/
theorem norm_besselGegenbauerSeries_le (hμ : 0 < μ) {C : ℝ} {N : ℕ}
    (ha : ∀ k, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N) {w z : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    ‖besselGegenbauerSeries μ a w z‖ ≤
      C * N ! * exp 1 * 2 ^ (-μ) / Gamma (μ + 1) * exp (exp 1 * (1 + 2 * μ) * z / 2) :=
  tsum_of_norm_bounded (hasSum_besselGegenbauerMajorant μ C N z)
    fun k => norm_mul_besselGegenbauerTerm_le hμ ha k hw hz

/-- The majorant grows with `z ≥ 0`. -/
theorem besselGegenbauerMajorant_mono (hμ : 0 ≤ μ) {C : ℝ} (hC : 0 ≤ C) (N : ℕ) {z z' : ℝ}
    (hz : 0 ≤ z) (hzz : z ≤ z') (k : ℕ) :
    besselGegenbauerMajorant μ C N z k ≤ besselGegenbauerMajorant μ C N z' k := by
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)
  unfold besselGegenbauerMajorant
  gcongr

/-- `(w, z) ↦ z^{−μ} J_{k+μ}(z) C_k^μ(w)` is continuous on `ℝ × (0, ∞)`. -/
theorem continuousOn_besselGegenbauerTerm (hμ : 0 ≤ μ) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => besselGegenbauerTerm μ k p.1 p.2) (univ ×ˢ Ioi 0) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hJ : ContinuousOn (fun z : ℝ => besselJ ((k : ℝ) + μ) z) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun z => (z / 2) ^ ((k : ℝ) + μ) *
      normalizedBessel ((k : ℝ) + μ) (z ^ 2)) ?_ fun z hz =>
        besselJ_eq_rpow_mul_normalizedBessel _ hz
    exact ((continuousOn_id.div_const 2).rpow_const fun _ _ => Or.inr (by linarith)).mul
      ((contDiff_normalizedBessel (by linarith)).continuous.comp (continuous_pow 2)).continuousOn
  unfold besselGegenbauerTerm
  refine ((ContinuousOn.rpow_const continuousOn_snd fun p hp => Or.inl
    (ne_of_gt (mem_prod.1 hp).2)).mul (hJ.comp continuousOn_snd fun p hp => (mem_prod.1 hp).2)).mul
    ((Polynomial.continuous _).comp continuous_fst).continuousOn

/-- **Joint continuity**: `(w, z) ↦ S(w, z)` is continuous on `[−1, 1] × (0, ∞)`. -/
theorem continuousOn_besselGegenbauerSeries_prod (hμ : 0 < μ) (ha : CoeffPolyBounded a) :
    ContinuousOn (fun p : ℝ × ℝ => besselGegenbauerSeries μ a p.1 p.2) (Icc (-1) 1 ×ˢ Ioi 0) := by
  obtain ⟨C, N, hC⟩ := ha
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  intro p hp
  have hR : ContinuousOn (fun p : ℝ × ℝ => besselGegenbauerSeries μ a p.1 p.2)
      (Icc (-1) 1 ×ˢ Ioo 0 (p.2 + 1)) := by
    refine continuousOn_tsum (u := besselGegenbauerMajorant μ C N (p.2 + 1)) (fun k => ?_)
      (summable_besselGegenbauerMajorant μ C N _) fun k q hq => ?_
    · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_besselGegenbauerTerm hμ.le k).mono
          fun q hq => mem_prod.2 ⟨mem_univ _, (mem_prod.1 hq).2.1⟩))
    · obtain ⟨hq1, hq2⟩ := mem_prod.1 hq
      exact (norm_mul_besselGegenbauerTerm_le hμ hC k hq1 hq2.1).trans
        (besselGegenbauerMajorant_mono hμ.le hC0 N hq2.1.le hq2.2.le k)
  have hp' : p ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo 0 (p.2 + 1) :=
    mem_prod.2 ⟨(mem_prod.1 hp).1, (mem_prod.1 hp).2, by linarith⟩
  refine (hR p hp').mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨univ ×ˢ Iio (p.2 + 1), isOpen_univ.prod isOpen_Iio,
    mem_prod.2 ⟨mem_univ _, by simp⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
  exact mem_prod.2 ⟨(mem_prod.1 hq2).1, (mem_prod.1 hq2).2, (mem_prod.1 hq1).2⟩

/-! ## Gegenbauer identities and constants for the Funk–Hecke step -/

/-- `(k + 1) C_{k+1}^λ(1) = (k + 2λ) C_k^λ(1)`. -/
theorem succ_mul_gegenbauerPolynomial_eval_one (lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * (gegenbauerPolynomial lam (k + 1)).eval 1 =
      ((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval 1 := by
  rw [gegenbauerPolynomial_eval_one, gegenbauerPolynomial_eval_one, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `(k + 2λ) C_k^λ(t) − (k + 1) t C_{k+1}^λ(t) = 2λ (1 − t²) C_k^{λ+1}(t)`. -/
theorem gegenbauerPolynomial_eval_sub_mul_succ (lam : ℝ) (k : ℕ) (t : ℝ) :
    ((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval t -
        ((k : ℝ) + 1) * t * (gegenbauerPolynomial lam (k + 1)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t := by
  have h1 := gegenbauerPolynomial_eval_recurrence_one_sub_sq lam k t
  have h2 := congrArg (eval t) (gegenbauerPolynomial_recurrence lam k)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at h2
  push_cast at h1
  linear_combination h1 + h2

/-- **`P_{k+1} − t P_k = −2λ (1 − t²) C_{k−1}^{λ+1}/((k + 2λ) C_k^λ(1))`**, `P_j = C_j^λ/C_j^λ(1)`,
`k ≥ 1`, `λ > 0`. -/
theorem gegenbauer_div_succ_sub_mul_div {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (gegenbauerPolynomial lam (k + 1)).eval t / (gegenbauerPolynomial lam (k + 1)).eval 1 -
        t * ((gegenbauerPolynomial lam k).eval t / (gegenbauerPolynomial lam k).eval 1) =
      -(2 * lam / (((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval 1)) *
        ((1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) (k - 1)).eval t) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := succ_mul_gegenbauerPolynomial_eval_one lam (j + 1)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have c1 : 0 < (gegenbauerPolynomial lam (j + 1)).eval 1 := by
    rw [gegenbauerPolynomial_eval_one]
    exact div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)
  have hg : (((j + 1 : ℕ) : ℝ) + 2 * lam) * t * (gegenbauerPolynomial lam (j + 1)).eval t -
      (((j + 1 : ℕ) : ℝ) + 1) * (gegenbauerPolynomial lam (j + 1 + 1)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) j).eval t :=
    gegenbauerPolynomial_eval_recurrence_one_sub_sq lam j t
  push_cast at h1 hg ⊢
  have hne : (j : ℝ) + 1 + 2 * lam ≠ 0 := by linarith
  have e : (gegenbauerPolynomial lam (j + 1 + 1)).eval 1 =
      ((j : ℝ) + 1 + 2 * lam) * (gegenbauerPolynomial lam (j + 1)).eval 1 / ((j : ℝ) + 1 + 1) := by
    rw [eq_div_iff (by positivity)]; linarith
  set c := (gegenbauerPolynomial lam (j + 1)).eval 1
  calc (gegenbauerPolynomial lam (j + 1 + 1)).eval t /
          (gegenbauerPolynomial lam (j + 1 + 1)).eval 1 -
        t * ((gegenbauerPolynomial lam (j + 1)).eval t / c)
      = (((j : ℝ) + 1 + 1) * (gegenbauerPolynomial lam (j + 1 + 1)).eval t -
          ((j : ℝ) + 1 + 2 * lam) * t * (gegenbauerPolynomial lam (j + 1)).eval t) /
          (((j : ℝ) + 1 + 2 * lam) * c) := by
        rw [e]; field_simp
    _ = -(2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) j).eval t) /
          (((j : ℝ) + 1 + 2 * lam) * c) := by rw [← hg]; ring
    _ = _ := by ring

/-- `C_k^λ(1) > 0` for `λ > 0`. -/
theorem gegenbauerPolynomial_eval_one_pos' {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < (gegenbauerPolynomial lam k).eval 1 := by
  rw [gegenbauerPolynomial_eval_one]
  exact div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)

/-- **`P_k − t P_{k+1} = 2λ (1 − t²) C_k^{λ+1}/((k + 2λ) C_k^λ(1))`**, `P_j = C_j^λ/C_j^λ(1)`,
`λ > 0`. -/
theorem gegenbauer_div_sub_mul_div_succ {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial lam k).eval t / (gegenbauerPolynomial lam k).eval 1 -
        t * ((gegenbauerPolynomial lam (k + 1)).eval t /
          (gegenbauerPolynomial lam (k + 1)).eval 1) =
      2 * lam / (((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval 1) *
        ((1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t) := by
  have h1 := succ_mul_gegenbauerPolynomial_eval_one lam k
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have c1 := gegenbauerPolynomial_eval_one_pos' hlam k
  have hg := gegenbauerPolynomial_eval_sub_mul_succ lam k t
  have hne : (k : ℝ) + 2 * lam ≠ 0 := by linarith
  have e : (gegenbauerPolynomial lam (k + 1)).eval 1 =
      ((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval 1 / ((k : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]; linarith
  set c := (gegenbauerPolynomial lam k).eval 1
  calc (gegenbauerPolynomial lam k).eval t / c -
        t * ((gegenbauerPolynomial lam (k + 1)).eval t / (gegenbauerPolynomial lam (k + 1)).eval 1)
      = (((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval t -
          ((k : ℝ) + 1) * t * (gegenbauerPolynomial lam (k + 1)).eval t) /
          (((k : ℝ) + 2 * lam) * c) := by
        rw [e]; field_simp
    _ = _ := by rw [hg]; ring

/-- **The first constant of Proposition 3.1**: for `m ≥ 3`, `λ = (m − 2)/2`,
`σ(S^{m−2}) h_k^λ / C_k^λ(1) = σ(S^{m−1}) λ/(λ + k)`. -/
theorem sphereMeasure_mul_gegenbauer_sq_div_eval_one {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (sphereMeasure (m - 1)).real univ *
        (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t ^ 2) /
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1 =
      (sphereMeasure m).real univ * ((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set lam := ((m : ℝ) - 2) / 2 with hlam
  have hl : 0 < lam := by rw [hlam]; linarith
  induction k with
  | zero =>
    simp only [gegenbauerPolynomial_zero, eval_one, one_pow, mul_one, div_one, CharP.cast_eq_zero,
      add_zero, div_self hl.ne']
    rw [integral_gegenbauerWeight (by linarith), sphereMeasure_real_univ_eq_two_mul,
      sphereMeasure_real_univ_eq_two_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      show lam + 1 / 2 = ((m : ℝ) - 1) / 2 by rw [hlam]; ring,
      show lam + 1 = (m : ℝ) / 2 by rw [hlam]; ring]
    have hG := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) - 1) / 2)).ne'
    have hG' := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < (m : ℝ) / 2)).ne'
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one,
      show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub (by omega)]; ring]
    field_simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hs := integral_gegenbauerPolynomial_sq_succ (μ := lam) (by linarith) k
    have h1 := succ_mul_gegenbauerPolynomial_eval_one lam k
    have c1 := gegenbauerPolynomial_eval_one_pos' hl k
    have c2 := gegenbauerPolynomial_eval_one_pos' hl (k + 1)
    set hk0 := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t ^ 2
    set hk1 := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam (k + 1)).eval t ^ 2
    have e1 : hk1 = ((k : ℝ) + lam) * ((k : ℝ) + 2 * lam) * hk0 /
        (((k : ℝ) + 1) * ((k : ℝ) + 1 + lam)) := by
      rw [eq_div_iff (by positivity)]; linarith
    have e2 : (gegenbauerPolynomial lam (k + 1)).eval 1 =
        ((k : ℝ) + 2 * lam) * (gegenbauerPolynomial lam k).eval 1 / ((k : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; linarith
    calc (sphereMeasure (m - 1)).real univ * hk1 / (gegenbauerPolynomial lam (k + 1)).eval 1
        = (sphereMeasure (m - 1)).real univ * hk0 / (gegenbauerPolynomial lam k).eval 1 *
            (((k : ℝ) + lam) / ((k : ℝ) + 1 + lam)) := by
          rw [e1, e2]; field_simp
      _ = _ := by rw [ih]; push_cast; field_simp; ring

/-- **The norm ratio** `4λ² h_k^{λ+1} = (k + 1 + 2λ)(k + 1) h_{k+1}^λ`, `λ > 0`. -/
theorem four_mul_sq_mul_gegenbauer_sq_succ {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    4 * lam ^ 2 * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam + 1 - 1 / 2) *
        (gegenbauerPolynomial (lam + 1) k).eval t ^ 2 =
      ((k : ℝ) + 1 + 2 * lam) * ((k : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
        (gegenbauerPolynomial lam (k + 1)).eval t ^ 2 := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl : 0 < lam := hlam
  rw [integral_gegenbauerPolynomial_sq (by linarith) (by linarith),
    integral_gegenbauerPolynomial_sq (by linarith) hl.ne']
  have e1 : (2 : ℝ) ^ (1 - 2 * (lam + 1)) = 2 ^ (1 - 2 * lam) / 4 := by
    rw [show 1 - 2 * (lam + 1) = (1 - 2 * lam) + (-2 : ℤ) by push_cast; ring,
      rpow_add (by norm_num), rpow_intCast]
    norm_num
    ring
  have e2 : Gamma ((k : ℝ) + 2 * (lam + 1)) =
      ((k : ℝ) + 1 + 2 * lam) * Gamma (((k + 1 : ℕ) : ℝ) + 2 * lam) := by
    rw [show (k : ℝ) + 2 * (lam + 1) = ((k : ℝ) + 1 + 2 * lam) + 1 by ring,
      Gamma_add_one (by positivity)]
    push_cast; ring_nf
  have e3 : Gamma (lam + 1) = lam * Gamma lam := Gamma_add_one hl.ne'
  have hG := (Gamma_pos_of_pos hl).ne'
  rw [e1, e2, e3, Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end ClassicalAnalysis
