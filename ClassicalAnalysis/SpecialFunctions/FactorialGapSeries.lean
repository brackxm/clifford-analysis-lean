/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The gap series `∑ w^{k!}`

The lacunary power series `φ(w) = ∑_{k ≥ 0} w^{k!}` of [DBP, Examples (ii), p. 59] (there in the
hypercomplex variable `p(x) = ξ₁ + ⋯ + ξ_m`):

* `factorialGapSeries`; on `|w| ≤ r < 1` its terms are bounded by `rᵏ`
  (`norm_pow_factorial_le`), so it converges normally on the compact subsets of the unit disc
  and is holomorphic there (`differentiableOn_factorialGapSeries`);
* **it is unbounded near every point of the unit circle**
  (`exists_norm_factorialGapSeries_gt`): near `ζ`, `|ζ| = 1`, lies a root of unity
  `ζ' = e^{2πi p/q}`, and `ζ'^{k!} = 1` for `k ≥ q`, so that `φ(ρζ') ≥ ∑_{q ≤ k < q + N} ρ^{k!} − q`
  tends to `N − q` as `ρ → 1⁻`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex

namespace ClassicalAnalysis

local notation "π" => Real.pi

/-- **The gap series** `φ(w) = ∑_{k ≥ 0} w^{k!}`. -/
def factorialGapSeries (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k.factorial

theorem norm_pow_factorial_le {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) : ‖w ^ k.factorial‖ ≤ r ^ k := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (pow_le_pow_of_le_one hr0 hr1 (Nat.self_le_factorial k))

theorem summable_pow_factorial {w : ℂ} (hw : ‖w‖ < 1) : Summable fun k : ℕ => w ^ k.factorial :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw)
    (norm_pow_factorial_le le_rfl (norm_nonneg _) hw.le)

/-- **`φ` is holomorphic in the unit disc.** -/
theorem differentiableOn_factorialGapSeries :
    DifferentiableOn ℂ factorialGapSeries (ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  obtain ⟨r, hwr, hr1⟩ := exists_between hw'
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hwr.le
  have hd : DifferentiableOn ℂ (fun v : ℂ => ∑' k : ℕ, v ^ k.factorial) (ball 0 r) :=
    differentiableOn_tsum_of_summable_norm (summable_geometric_of_lt_one hr0 hr1)
      (fun k => (differentiable_pow _).differentiableOn) isOpen_ball
      fun k v hv => norm_pow_factorial_le (by simpa using (mem_ball_zero_iff.1 hv).le) hr0 hr1.le k
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hwr))).differentiableWithinAt

/-- `e^{2πi r}` raised to `k!` is `1` once `k` reaches the denominator of `r`. -/
theorem exp_rat_pow_factorial {r : ℚ} {k : ℕ} (hk : r.den ≤ k) :
    exp ((r : ℂ) * (2 * π * I)) ^ k.factorial = 1 := by
  have hd : r.den ∣ k.factorial := Nat.dvd_factorial r.pos hk
  obtain ⟨m, hm⟩ := hd
  have hq : (r * k.factorial : ℚ) = ((r.num * m : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hrk : (r : ℂ) * k.factorial = ((r.num * m : ℤ) : ℂ) := by
    have := congrArg (fun t : ℚ => (t : ℂ)) hq
    push_cast at this ⊢
    exact this
  rw [← exp_nat_mul, ← mul_assoc, mul_comm (k.factorial : ℂ), hrk, exp_int_mul_two_pi_mul_I]

/-- **`φ` is unbounded near every point `ζ` of the unit circle**: for `ε > 0` and `M`, some `w`
with `|w| < 1`, `|w − ζ| < ε` has `|φ(w)| > M`. -/
theorem exists_norm_factorialGapSeries_gt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ ‖w - ζ‖ < ε ∧ M < ‖factorialGapSeries w‖ := by
  -- a root of unity near `ζ`
  set θ := arg ζ
  obtain ⟨r, hr⟩ : ∃ r : ℚ, |(r : ℝ) - θ / (2 * π)| < ε / (4 * π) := by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show θ / (2 * π) - ε / (4 * π) <
      θ / (2 * π) + ε / (4 * π) by linarith [div_pos hε (by positivity : (0 : ℝ) < 4 * π)])
    exact ⟨r, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ', ζ' = exp ((r : ℂ) * (2 * π * I)) := ⟨_, rfl⟩
  have hζ'n : ‖ζ'‖ = 1 := by
    rw [hζ', show (r : ℂ) * (2 * π * I) = ((2 * π * r : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hζeq : ζ = exp ((θ : ℂ) * I) := by
    have := norm_mul_exp_arg_mul_I ζ
    rw [hζ] at this; simpa using this.symm
  have hclose : ‖ζ' - ζ‖ < ε / 2 := by
    have he : ζ' - ζ = exp ((θ : ℂ) * I) * (exp (I * ((2 * π * r - θ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add, hζeq, hζ']
      congr 1
      congr 1
      push_cast; ring
    rw [he, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_lt ?_
    rw [Real.norm_eq_abs]
    have h2π : 0 < 2 * π := by positivity
    have : |2 * π * (r : ℝ) - θ| = 2 * π * |(r : ℝ) - θ / (2 * π)| := by
      rw [← abs_of_pos h2π, ← abs_mul, abs_of_pos h2π]
      congr 1; field_simp
    rw [this]
    calc 2 * π * |(r : ℝ) - θ / (2 * π)| < 2 * π * (ε / (4 * π)) :=
          mul_lt_mul_of_pos_left hr h2π
      _ = ε / 2 := by field_simp; ring
  -- the partial sums of the real tail
  set q := r.den
  set N := ⌈M⌉₊ + q + 1
  set g : ℝ → ℝ := fun ρ => ∑ k ∈ Finset.range N, ρ ^ (k + q).factorial
  have hg1 : Tendsto g (𝓝[<] 1) (𝓝 N) := by
    have hc : Continuous g := by fun_prop
    have := hc.tendsto 1
    simp only [g, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), (M + q < g ρ ∧ 1 - ρ < ε / 2) ∧ (0 < ρ ∧ ρ < 1) := by
    refine ((hg1.eventually (lt_mem_nhds ?_)).and ?_).and ?_
    · have h1 : M ≤ ⌈M⌉₊ := Nat.le_ceil M
      simp only [N]; push_cast; linarith
    · have : Tendsto (fun ρ : ℝ => 1 - ρ) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous fun ρ : ℝ => 1 - ρ := by fun_prop
        have h := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        simpa using h
      exact this.eventually (gt_mem_nhds (by linarith))
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ using hρ
  obtain ⟨ρ, ⟨hρg, hρε⟩, hρ0, hρ1⟩ := hev.exists
  refine ⟨ρ * ζ', ?_, ?_, ?_⟩
  · rw [norm_mul, hζ'n, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1
  · calc ‖(ρ : ℂ) * ζ' - ζ‖ ≤ ‖(ρ : ℂ) * ζ' - ζ'‖ + ‖ζ' - ζ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (1 - ρ) + ‖ζ' - ζ‖ := by
          rw [show (ρ : ℂ) * ζ' - ζ' = ((ρ - 1 : ℝ) : ℂ) * ζ' by push_cast; ring, norm_mul,
            hζ'n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          ring
      _ < ε := by linarith
  · -- split the series at `q`
    have hw : ‖(ρ : ℂ) * ζ'‖ < 1 := by
      rw [norm_mul, hζ'n, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1
    have hsum := summable_pow_factorial hw
    have hsplit := (hsum.sum_add_tsum_nat_add q).symm
    have htail : ∀ k, ((ρ : ℂ) * ζ') ^ (k + q).factorial = ((ρ ^ (k + q).factorial : ℝ) : ℂ) := by
      intro k
      rw [mul_pow, hζ', exp_rat_pow_factorial (by omega), mul_one]; push_cast; rfl
    have hρs : Summable fun k : ℕ => ρ ^ (k + q).factorial := by
      have := (summable_nat_add_iff q).2 (summable_pow_factorial hw)
      refine (Complex.summable_ofReal).1 ?_
      simpa only [htail] using this
    have hT : (∑' k : ℕ, ((ρ : ℂ) * ζ') ^ (k + q).factorial) =
        ((∑' k : ℕ, ρ ^ (k + q).factorial : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr htail
    have hTge : g ρ ≤ ∑' k : ℕ, ρ ^ (k + q).factorial :=
      hρs.sum_le_tsum _ fun k _ => pow_nonneg hρ0.le _
    have hhead : ‖∑ k ∈ Finset.range q, ((ρ : ℂ) * ζ') ^ k.factorial‖ ≤ q := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range q, ‖((ρ : ℂ) * ζ') ^ k.factorial‖ ≤ ∑ _k ∈ Finset.range q, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw.le
        _ = q := by simp
    have hφ : factorialGapSeries ((ρ : ℂ) * ζ') =
        (∑ k ∈ Finset.range q, ((ρ : ℂ) * ζ') ^ k.factorial) +
          ((∑' k : ℕ, ρ ^ (k + q).factorial : ℝ) : ℂ) := by
      rw [factorialGapSeries, hsplit, hT]
    rw [hφ]
    have h1 := norm_sub_norm_le (((∑' k : ℕ, ρ ^ (k + q).factorial : ℝ) : ℂ))
      (-(∑ k ∈ Finset.range q, ((ρ : ℂ) * ζ') ^ k.factorial))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (tsum_nonneg fun k => pow_nonneg hρ0.le _)] at h1
    rw [add_comm]
    linarith

end ClassicalAnalysis
