/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GeneralizedJacobiWeight
public import ClassicalAnalysis.SpecialFunctions.BinomialHypergeometric
public import Mathlib.Analysis.Complex.AbelLimit

/-!
# The moments of `(1 + r)^α (1 − r)^β` on `[0, 1]` as hypergeometric series at `−1`

Clifford-free.

* `tendsto_integral_one_add_rpow_mul_one_sub_rpow` — **Euler's integral at `z = −1`**: for
  `α, β > −1`, `∫₀¹ rⁿ (1 + r)^α (1 − r)^β dr = Γ(n + 1) Γ(β + 1)/Γ(β + n + 2) F(−α, n + 1;
  β + n + 2; −1)`, the series `F(a, b; c; z) = ∑ (a)_k (b)_k/(c)_k z^k/k!` summed as the limit of its
  partial sums (at `z = −1` it converges, absolutely only for `α + β > −1`). The proof: expanding
  `(1 + tr)^α` gives the power series `∑ C(α, k) B_k t^k` of the integral for `0 ≤ t < 1`,
  `B_k = ∫₀¹ r^{n+k}(1 − r)^β dr`; its coefficients alternate in sign from `k > α` on with
  decreasing moduli tending to `0`, so the series converges at `t = 1` (the alternating series
  test), and Abel's theorem and dominated convergence identify the sum with the integral.
* `tendsto_gjMoment` — the moments `N(n) = ∫_{−1}^{1} rⁿ (1 + r)^α (1 − r)^β |r|^{m−1} dr` as
  `(−1)ⁿ B(n + m, α + 1) F(−β, n + m; α + n + m + 1; −1) + B(n + m, β + 1) F(−α, n + m;
  β + n + m + 1; −1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-- `B_k = ∫₀¹ r^{n+k} (1 − r)^β dr`. -/
private def betaMoment (n : ℕ) (β : ℝ) (k : ℕ) : ℝ := ∫ r in (0 : ℝ)..1, r ^ (n + k) * (1 - r) ^ β

private theorem betaMoment_eq {β : ℝ} (hβ : -1 < β) (n k : ℕ) :
    betaMoment n β k = Real.Gamma (n + k + 1) * Real.Gamma (β + 1) / Real.Gamma (n + k + β + 2) := by
  have h := integral_rpow_mul_one_sub_rpow (a := ((n + k : ℕ) : ℝ)) (b := β)
    (by have : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hβ
  push_cast at h
  rw [betaMoment, ← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← Real.rpow_natCast]
  push_cast
  rfl

/-- The term identity `Γ(n+1)Γ(β+1)/Γ(β+n+2) (−α)_k (n+1)_k/((β+n+2)_k k!) (−1)^k = C(α, k) B_k`. -/
private theorem term_eq {β : ℝ} (hβ : -1 < β) (α : ℝ) (n k : ℕ) :
    Real.Gamma (n + 1) * Real.Gamma (β + 1) / Real.Gamma (β + n + 2) *
        (ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + 1) (β + n + 2) k * (-1) ^ k) =
      Ring.choose α k * betaMoment n β k := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := Gamma_add_nat_eq_mul_ascPochhammer (y := (n : ℝ) + 1) (n := k)
    (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have e2 := Gamma_add_nat_eq_mul_ascPochhammer (y := β + n + 2) (n := k)
    (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hc := ringChoose_neg_eq (-α) k
  rw [neg_neg] at hc
  rw [betaMoment_eq hβ, hc, show (n : ℝ) + k + 1 = n + 1 + k by ring, e1,
    show (n : ℝ) + k + β + 2 = β + n + 2 + k by ring, e2]
  have hG1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (β + n + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hP : (ascPochhammer ℝ k).eval (β + n + 2) ≠ 0 :=
    (ascPochhammer_pos k _ (by linarith)).ne'
  have hP1 : (ascPochhammer ℝ k).eval (1 : ℝ) ≠ 0 := (ascPochhammer_pos k _ one_pos).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient]
  field_simp


private theorem intervalIntegrable_pow_mul_one_sub_rpow {β : ℝ} (hβ : -1 < β) (j : ℕ) :
    IntervalIntegrable (fun r : ℝ => r ^ j * (1 - r) ^ β) volume 0 1 := by
  have := (intervalIntegrable_one_sub_rpow hβ).continuousOn_mul (g := fun r : ℝ => r ^ j)
    (by fun_prop)
  simpa using this

private theorem betaMoment_nonneg (n : ℕ) (β : ℝ) (k : ℕ) : 0 ≤ betaMoment n β k := by
  refine intervalIntegral.integral_nonneg zero_le_one fun r hr => ?_
  have : 0 ≤ 1 - r := by linarith [hr.2]
  have := hr.1
  positivity

private theorem betaMoment_succ_le {β : ℝ} (hβ : -1 < β) (n k : ℕ) :
    betaMoment n β (k + 1) ≤ betaMoment n β k := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_pow_mul_one_sub_rpow hβ _) (intervalIntegrable_pow_mul_one_sub_rpow hβ _)
    fun r hr => ?_
  have h1 : 0 ≤ 1 - r := by linarith [hr.2]
  have h2 : r ^ (n + (k + 1)) ≤ r ^ (n + k) := pow_le_pow_of_le_one hr.1 hr.2 (by omega)
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1 _)

private theorem tendsto_betaMoment {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    Tendsto (betaMoment n β) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop) (F := fun k r => r ^ (n + k) * (1 - r) ^ β)
    (f := fun _ => 0) (fun r => (1 - r) ^ β)
    (Eventually.of_forall fun k => by
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_pow_mul_one_sub_rpow hβ (n + k)).1.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      have h1 : 0 ≤ 1 - r := by linarith [hr.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
        (Real.rpow_nonneg h1 _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg h1 _) (pow_le_one₀ hr.1.le hr.2))
    (intervalIntegrable_one_sub_rpow hβ)
    (by
      have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 1 := (volume : Measure ℝ).ae_ne 1
      refine hne.mono fun r hr1 hr => ?_
      rw [uIoc_of_le zero_le_one] at hr
      have hlt : r < 1 := lt_of_le_of_ne hr.2 hr1
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hlt).comp
        (tendsto_add_atTop_iff_nat n |>.2 tendsto_id)
      simpa [add_comm] using this.mul_const ((1 - r) ^ β))
  have e : betaMoment n β = fun k => ∫ r in (0 : ℝ)..1, r ^ (n + k) * (1 - r) ^ β := rfl
  rw [e]
  simpa using h

/-- **The alternating series converges**: `∑_{k<N} C(α, k) B_k` has a limit, `α > −1`. -/
private theorem exists_tendsto_sum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃ l, Tendsto (fun N => ∑ k ∈ Finset.range N, Ring.choose α k * betaMoment n β k) atTop
      (𝓝 l) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, α < K := exists_nat_gt α
  set ε : ℝ := if 0 ≤ Ring.choose α K then 1 else -1
  have hε : ε * ε = 1 := by simp only [ε]; split_ifs <;> norm_num
  set g : ℕ → ℝ := fun k => ε * (-1) ^ k * Ring.choose α (K + k)
  have hg_succ : ∀ k, g (k + 1) = g k * ((K + k - α) / (K + k + 1)) := by
    intro k
    simp only [g]
    rw [show K + (k + 1) = (K + k) + 1 by ring, ringChoose_succ_real]
    push_cast
    field_simp
    ring
  have hfac : ∀ k : ℕ, 0 ≤ ((K : ℝ) + k - α) / (K + k + 1) ∧ ((K : ℝ) + k - α) / (K + k + 1) ≤ 1 :=
    fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_one (by positivity)]; linarith
  have hg_nonneg : ∀ k, 0 ≤ g k := by
    intro k
    induction k with
    | zero =>
      simp only [g, ε, pow_zero, mul_one, add_zero]
      split_ifs with h <;> linarith
    | succ k ih => rw [hg_succ]; exact mul_nonneg ih (hfac k).1
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun k => by
    rw [hg_succ]; exact mul_le_of_le_one_right (hg_nonneg k) (hfac k).2
  set b : ℕ → ℝ := fun k => g k * betaMoment n β (K + k)
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k => by
    have hB : betaMoment n β (K + (k + 1)) ≤ betaMoment n β (K + k) := by
      rw [show K + (k + 1) = K + k + 1 by ring]
      exact betaMoment_succ_le hβ n _
    exact mul_le_mul (hg_anti (Nat.le_succ k)) hB (betaMoment_nonneg _ _ _) (hg_nonneg k)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => g 0 * betaMoment n β (K + k)) atTop (𝓝 0) := by
      simpa [add_comm] using ((tendsto_betaMoment hβ n).comp (tendsto_add_atTop_iff_nat K |>.2 tendsto_id) |>.const_mul (g 0))
    refine squeeze_zero (fun k => mul_nonneg (hg_nonneg k) (betaMoment_nonneg _ _ _))
      (fun k => mul_le_mul_of_nonneg_right (hg_anti (Nat.zero_le k)) (betaMoment_nonneg _ _ _)) ?_
    simpa [Function.comp_def, add_comm] using h1
  obtain ⟨l, hl⟩ := hb_anti.tendsto_alternating_series_of_tendsto_zero hb0
  refine ⟨∑ k ∈ Finset.range K, Ring.choose α k * betaMoment n β k + ε * l, ?_⟩
  have hshift : ∀ N, ∑ k ∈ Finset.range (K + N), Ring.choose α k * betaMoment n β k =
      ∑ k ∈ Finset.range K, Ring.choose α k * betaMoment n β k +
        ε * ∑ i ∈ Finset.range N, (-1) ^ i * b i := by
    intro N
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, g]
    have : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(Ring.choose α (K + i) * betaMoment n β (K + i))) *
      (congrArg (· * ((-1 : ℝ) ^ i * (-1) ^ i)) hε |>.trans (by rw [this]))
  rw [← tendsto_add_atTop_iff_nat K]
  simp only [add_comm _ K, hshift]
  exact tendsto_const_nhds.add (hl.const_mul ε)


private theorem one_add_mul_rpow_le (α : ℝ) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 + t * r) ^ α ≤ max 1 (2 ^ α) := by
  have h0 : 0 ≤ t * r := mul_nonneg ht.1 hr.1
  have h1 : t * r ≤ 1 := (mul_le_mul ht.2 hr.2 hr.1 zero_le_one).trans (by norm_num)
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow (by linarith) (by linarith : 1 + t * r ≤ 2) hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα.le).trans (le_max_left _ _)

private theorem continuousOn_integrand (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun r : ℝ => r ^ n * (1 + t * r) ^ α) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun r hr => ?_)
  left
  have := mul_nonneg ht hr.1
  linarith

private theorem intervalIntegrable_integrand (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ => r ^ n * (1 + t * r) ^ α * (1 - r) ^ β) volume 0 1 :=
  (intervalIntegrable_one_sub_rpow hβ).continuousOn_mul (continuousOn_integrand α n ht)

/-- For `0 ≤ t < 1`: `∫₀¹ rⁿ (1 + tr)^α (1 − r)^β dr = ∑ C(α, k) B_k tᵏ`. -/
private theorem hasSum_integral (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    HasSum (fun k => Ring.choose α k * betaMoment n β k * t ^ k)
      (∫ r in (0 : ℝ)..1, r ^ n * (1 + t * r) ^ α * (1 - r) ^ β) := by
  have hs := summable_abs_ringChoose_mul_pow (-α) ht0 ht1
  rw [neg_neg] at hs
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) (F := fun k r => Ring.choose α k * t ^ k * (r ^ (n + k) * (1 - r) ^ β))
    (f := fun r => r ^ n * (1 + t * r) ^ α * (1 - r) ^ β)
    (fun k r => |Ring.choose α k| * t ^ k * (r ^ n * (1 - r) ^ β))
    (fun k => by
      rw [uIoc_of_le zero_le_one]
      exact ((intervalIntegrable_pow_mul_one_sub_rpow hβ (n + k)).1.const_mul _).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      have h1 : 0 ≤ 1 - r := by linarith [hr.2]
      have hb := Real.rpow_nonneg h1 β
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg ht0,
        abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) hb)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hb) (by positivity)
      exact pow_le_pow_of_le_one hr.1.le hr.2 (by omega))
    (Eventually.of_forall fun r _ => hs.mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact (intervalIntegrable_pow_mul_one_sub_rpow hβ n).const_mul _)
    (Eventually.of_forall fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      have hz : |t * r| < 1 := by
        rw [abs_of_nonneg (mul_nonneg ht0 hr.1.le)]
        calc t * r ≤ t * 1 := mul_le_mul_of_nonneg_left hr.2 ht0
          _ < 1 := by linarith
      have h := hasSum_ringChoose_mul_pow (-α) hz
      rw [neg_neg] at h
      have h2 := (h.mul_left (r ^ n)).mul_right ((1 - r) ^ β)
      refine h2.congr_fun fun k => ?_
      rw [mul_pow, pow_add]
      ring)
  convert key using 1
  funext k
  rw [intervalIntegral.integral_const_mul, betaMoment]
  ring

/-- **Euler's integral at `z = −1`** [BDeSS04d, (hyp1)]: for `α, β > −1`,
`∫₀¹ rⁿ (1 + r)^α (1 − r)^β dr = Γ(n + 1) Γ(β + 1)/Γ(β + n + 2) F(−α, n + 1; β + n + 2; −1)`, the
hypergeometric series summed as the limit of its partial sums. -/
theorem tendsto_integral_one_add_rpow_mul_one_sub_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    Tendsto (fun N => Real.Gamma (n + 1) * Real.Gamma (β + 1) / Real.Gamma (β + n + 2) *
      ∑ k ∈ Finset.range N, ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + 1) (β + n + 2) k *
        (-1) ^ k) atTop (𝓝 (∫ r in (0 : ℝ)..1, r ^ n * (1 + r) ^ α * (1 - r) ^ β)) := by
  obtain ⟨l, hl⟩ := exists_tendsto_sum hα hβ n
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hF : Tendsto (fun t => ∫ r in (0 : ℝ)..1, r ^ n * (1 + t * r) ^ α * (1 - r) ^ β)
      (𝓝[<] 1) (𝓝 (∫ r in (0 : ℝ)..1, r ^ n * (1 + r) ^ α * (1 - r) ^ β)) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := 1) (l := 𝓝[<] (1 : ℝ))
      (F := fun t r => r ^ n * (1 + t * r) ^ α * (1 - r) ^ β)
      (f := fun r => r ^ n * (1 + 1 * r) ^ α * (1 - r) ^ β)
      (fun r => max 1 (2 ^ α) * (r ^ n * (1 - r) ^ β))
      (Filter.mem_of_superset hmem fun t ht => by
        rw [uIoc_of_le zero_le_one]
        exact (intervalIntegrable_integrand α hβ n ht.1.le).1.aestronglyMeasurable)
      (Filter.eventually_of_mem hmem fun t ht => Eventually.of_forall fun r hr => by
        rw [uIoc_of_le zero_le_one] at hr
        have h1 : 0 ≤ 1 - r := by linarith [hr.2]
        have hb := Real.rpow_nonneg h1 β
        have hp := pow_nonneg hr.1.le n
        have hq : 0 ≤ (1 + t * r) ^ α :=
          Real.rpow_nonneg (by have := mul_nonneg ht.1.le hr.1.le; linarith) _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := one_add_mul_rpow_le α ⟨ht.1.le, ht.2.le⟩ ⟨hr.1.le, hr.2⟩
        nlinarith [mul_nonneg hp hb])
      ((intervalIntegrable_pow_mul_one_sub_rpow hβ n).const_mul _)
      (Eventually.of_forall fun r hr => by
        rw [uIoc_of_le zero_le_one] at hr
        have hc : ContinuousAt (fun t : ℝ => r ^ n * (1 + t * r) ^ α * (1 - r) ^ β) 1 := by
          refine ((continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) ?_)).mul
            continuousAt_const)
          left; have := hr.1; nlinarith
        exact hc.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h
  have heq : (fun t => ∑' k, Ring.choose α k * betaMoment n β k * t ^ k) =ᶠ[𝓝[<] 1]
      fun t => ∫ r in (0 : ℝ)..1, r ^ n * (1 + t * r) ^ α * (1 - r) ^ β :=
    Filter.mem_of_superset hmem fun t ht => (hasSum_integral α hβ n ht.1.le ht.2).tsum_eq
  have hlI := tendsto_nhds_unique (habel.congr' heq) hF
  rw [← hlI]
  have e : ∀ N, Real.Gamma (n + 1) * Real.Gamma (β + 1) / Real.Gamma (β + n + 2) *
      ∑ k ∈ Finset.range N, ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + 1) (β + n + 2) k *
        (-1) ^ k = ∑ k ∈ Finset.range N, Ring.choose α k * betaMoment n β k := fun N => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => term_eq hβ α n k
  simpa only [e] using hl

/-- [BDeSS04d, (hyp2)]: for `α, β > −1`, `∫₀¹ rⁿ (1 − r)^α (1 + r)^β dr =
Γ(n + 1) Γ(α + 1)/Γ(α + n + 2) F(−β, n + 1; α + n + 2; −1)`. -/
theorem tendsto_integral_one_sub_rpow_mul_one_add_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    Tendsto (fun N => Real.Gamma (n + 1) * Real.Gamma (α + 1) / Real.Gamma (α + n + 2) *
      ∑ k ∈ Finset.range N, ordinaryHypergeometricCoefficient (-β) ((n : ℝ) + 1) (α + n + 2) k *
        (-1) ^ k) atTop (𝓝 (∫ r in (0 : ℝ)..1, r ^ n * (1 - r) ^ α * (1 + r) ^ β)) := by
  have h := tendsto_integral_one_add_rpow_mul_one_sub_rpow hβ hα n
  convert h using 2
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring


/-- **The moments of the generalized Jacobi weight** [BDeSS04d, §4]: for `α, β > −1`, `m ≥ 1`,
`N(n) = ∫_{−1}^{1} rⁿ (1 + r)^α (1 − r)^β |r|^{m−1} dr = (−1)ⁿ Γ(n + m) Γ(α + 1)/Γ(α + n + m + 1)
F(−β, n + m; α + n + m + 1; −1) + Γ(n + m) Γ(β + 1)/Γ(β + n + m + 1) F(−α, n + m; β + n + m + 1; −1)`,
i.e. `(−1)ⁿ B(n + m, α + 1) F(…) + B(n + m, β + 1) F(…)`, the series summed as limits of partial sums. -/
theorem tendsto_gjMoment {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Tendsto (fun N => (-1) ^ n * (Real.Gamma (n + m) * Real.Gamma (α + 1) /
        Real.Gamma (α + n + m + 1) * ∑ k ∈ Finset.range N,
          ordinaryHypergeometricCoefficient (-β) ((n : ℝ) + m) (α + n + m + 1) k * (-1) ^ k) +
      Real.Gamma (n + m) * Real.Gamma (β + 1) / Real.Gamma (β + n + m + 1) *
        ∑ k ∈ Finset.range N,
          ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + m) (β + n + m + 1) k * (-1) ^ k)
      atTop (𝓝 (gjMoment α β m n)) := by
  set j := n + m - 1 with hj
  have hjc : (j : ℝ) = n + m - 1 := by rw [hj]; push_cast [Nat.cast_sub (by omega : 1 ≤ n + m)]; ring
  have h1 := tendsto_integral_one_sub_rpow_mul_one_add_rpow hα hβ j
  have h2 := tendsto_integral_one_add_rpow_mul_one_sub_rpow hα hβ j
  rw [hjc, show (n : ℝ) + m - 1 + 1 = n + m by ring, show α + (n + m - 1) + 2 = α + n + m + 1 by ring]
    at h1
  rw [hjc, show (n : ℝ) + m - 1 + 1 = n + m by ring, show β + (n + m - 1) + 2 = β + n + m + 1 by ring]
    at h2
  have hint : IntervalIntegrable (fun r => r ^ n * gjWeight α β m r) volume (-1) 1 :=
    (intervalIntegrable_gjWeight hα hβ m).continuousOn_mul (by fun_prop)
  have hsplit : gjMoment α β m n =
      (-1) ^ n * (∫ r in (0 : ℝ)..1, r ^ j * (1 - r) ^ α * (1 + r) ^ β) +
        ∫ r in (0 : ℝ)..1, r ^ j * (1 + r) ^ α * (1 - r) ^ β := by
    have hi1 : IntervalIntegrable (fun r => r ^ n * gjWeight α β m r) volume (-1) 0 := by
      refine hint.mono_set ?_
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc le_rfl (by norm_num)
    have hi2 : IntervalIntegrable (fun r => r ^ n * gjWeight α β m r) volume 0 1 := by
      refine hint.mono_set ?_
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl
    rw [gjMoment, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    · have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun r => r ^ n * gjWeight α β m r)
      rw [neg_zero] at this
      rw [← this, ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n)]
      refine intervalIntegral.integral_congr (fun (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [gjWeight, abs_neg, abs_of_nonneg hu.1, neg_pow u n, sub_neg_eq_add]
      rw [hj, show n + m - 1 = n + (m - 1) by omega, pow_add]
      ring_nf
    · refine intervalIntegral.integral_congr (fun (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [gjWeight, abs_of_nonneg hu.1]
      rw [hj, show n + m - 1 = n + (m - 1) by omega, pow_add]
      ring
  rw [hsplit]
  exact (h1.const_mul ((-1 : ℝ) ^ n)).add h2

end ClassicalAnalysis
