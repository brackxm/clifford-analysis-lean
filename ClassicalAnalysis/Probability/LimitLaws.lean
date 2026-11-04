/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Probability.DiscreteLaws
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Limit laws

The classical limit theorems for the discrete laws of `ClassicalAnalysis/Probability/DiscreteLaws.lean`: the exponential
limit of geometric laws, the Poisson limit of binomial laws, and the Gaussian limits of the Poisson,
binomial and gamma laws, the last three through characteristic functions and mathlib's Lévy continuity
theorem; the further asymptotics, from Student's `t` law to the local limits, are in
`ClassicalAnalysis/Probability/AsymptoticLaws.lean`:

* `tendsto_one_sub_pow_ceil`, `tendsto_measureReal_geometricMeasure_Ici` — **the exponential law as
  a limit of geometric laws**: `P(Nₙ ≥ nt) = (1 − pₙ)^{⌈nt⌉} → e^{−ct}`, `t ≥ 0`, for `Nₙ ~ Geom(pₙ)`
  with `n pₙ → c > 0`.
* `tendsto_binomial_real_singleton` — **the law of rare events**: `Bin(n, pₙ){k} → Po(c){k}` for
  `n pₙ → c`, so the number of fixed points of a random map of `n` points tends to `Po(1)`
  (`tendsto_card_card_fixedPoints_eq_div`); and in law, `Bin(n, pₙ) → Po(c)` weakly (`tendsto_map_cast_binomial`), the
  characteristic function `(1 + pₙ(e^{it} − 1))ⁿ` tending to `exp(c(e^{it} − 1))`; and the Poisson
  limit of negative binomial laws (`tendsto_map_sum_pi_geometricMeasure`): the sum of `r`
  independent `Geom(pᵣ)` variables tends in law to `Po(λ)` for `r(1 − pᵣ) → λ`.
* `tendsto_mul_cexp_sub_one_sub`, `charFun_map_poissonMeasure_standardize`,
  `tendsto_map_poissonMeasure_standardize` — **the Gaussian limit of the Poisson law**: `(N − r)/√r`
  has the characteristic function `exp(r(e^{iu} − 1 − iu))`, `u = t/√r`, which tends to `e^{−t²/2}` as
  `r → ∞`, so `(N − rₙ)/√rₙ` tends in law to `N(0, 1)` for `N ~ Po(rₙ)`, `rₙ → ∞`, by Lévy's
  continuity theorem.
* `norm_cexp_mul_I_sub_le`, `tendsto_nat_mul_binomial_charFun_sub_one`,
  `tendsto_map_binomial_standardize` — **the de Moivre–Laplace theorem**: `(N − np)/(σ√n)`,
  `σ² = p(1 − p)`, tends in law to `N(0, 1)` for `N ~ Bin(n, p)`, `0 < p < 1`, its characteristic
  function `((1 − p) e^{−ipu} + p e^{i(1−p)u})ⁿ`, `u = t/(σ√n)`, tending to `e^{−t²/2}` by
  `|e^{ia} − 1 − ia + a²/2| ≤ (2/9)|a|³`.
* `tendsto_nat_mul_gamma_charFun_sub_one`, `tendsto_map_gammaMeasure_standardize` — **the Gaussian
  limit of the gamma laws**: `(X − m)/√m` tends in law to `N(0, 1)` for `X ~ Γ(m, 1)`, `m → ∞`
  through the integers, the characteristic function being `(e^{−iu}/(1 − iu))^m`, `u = t/√m`.
* `tendsto_nat_mul_cexp_div_sub_one`, `tendsto_map_geometricMeasure_div` — **the exponential law as
  the limit in law of rescaled geometric laws**: `Nₙ/n` tends in law to `Exp(c)` for `Nₙ ~ Geom(pₙ)`,
  `n pₙ → c > 0`, the characteristic function `pₙ/(1 − (1 − pₙ) e^{it/n})` tending to `c/(c − it)`;
  and the sum of `m + 1` independent copies tends in law to `Γ(m + 1, c)`
  (`tendsto_map_sum_pi_geometricMeasure_div`), the gamma law as a limit of negative binomial laws.
* `tendsto_map_pi_inv_sqrt_mul_sum`, `tendsto_map_pi_uniform_sum_standardize`,
  `tendsto_map_pi_rademacher_sum`, `tendsto_map_pi_gaussianReal_sum_sq_standardize` — **the central
  limit theorem on the product space**:
  `(√n)⁻¹ ∑_{i < n} xᵢ` tends in law to `N(0, 1)` under `ν^{⊗n}` for `ν` of mean `0` and variance `1`,
  from mathlib's estimate `φ_ν(t/√n)ⁿ → e^{−t²/2}`; so `(∑ Uᵢ − n/2)/√(n/12) → N(0, 1)` for
  independent uniforms (the Irwin–Hall laws), `Sₙ/√n → N(0, 1)` for the simple random walk and
  `(∑ Xᵢ² − n)/√(2n) → N(0, 1)` for independent standard Gaussians (the chi-square laws); in standard
  form (`tendsto_map_pi_sum_standardize`, Lindeberg–Lévy), `(∑ xᵢ − nm)/(σ√n) → N(0, 1)` for `ν` with a
  second moment, mean `m` and variance `σ² > 0`; and **Pólya's characterization under a second moment
  only** (`eq_gaussianReal_of_map_add_div_sqrt_two_of_sq`): a law with `∫ x² = 1` fixed by
  `(X + Y)/√2` is `N(0, 1)`, as `φ(t) = φ(t/√(2ᵏ))^{2ᵏ} → e^{−t²/2}`, which drops the hypothesis of
  all moments in `eq_gaussianReal_of_map_add_div_sqrt_two` (`ClassicalAnalysis/Gaussian/GaussianMoments.lean`).
* `tendsto_measureReal_Iic_of_tendsto_gaussianReal`, `tendsto_measureReal_binomial_standardize_le`,
  `tendsto_measureReal_poissonMeasure_standardize_le`, `tendsto_measureReal_gammaMeasure_standardize_le`
  — **the distribution functions converge**: convergence in law to `N(0, 1)` gives `μₙ(−∞, t] → Φ(t)`
  for every `t` (mathlib's portmanteau theorem, `γ` having no atoms), so the de Moivre–Laplace theorem
  `P((N − np)/√(np(1 − p)) ≤ t) → Φ(t)` and its Poisson and gamma analogues; with `Φ(0) = 1/2`
  (`measureReal_gaussianReal_Iic_zero`), the simple random walk has `P(Sₙ ≤ 0) → 1/2`
  (`tendsto_measureReal_rademacher_sum_le_zero`), and **the median of the Poisson laws**,
  `∑_{k ≤ n} e^{−n} nᵏ/k! → 1/2` (`tendsto_sum_poisson_le_self`), and of the gamma laws,
  `Γ(n, 1)(−∞, n] → 1/2` (`tendsto_measureReal_gammaMeasure_Iic_self`), and of the binomial laws,
  `Bin(n, p){k ≤ np} → 1/2` for `0 < p < 1` (`tendsto_measureReal_binomial_le_mul`).
* `isLittleO_charFun_sub_one_add`, `tendsto_map_pi_inv_mul_sum` — **the weak law of large numbers in
  law**: `(1/n) ∑_{i < n} xᵢ` tends in law to `δ_m` under `ν^{⊗n}` for `ν` integrable with mean `m`,
  from `φ_ν(s) = 1 + ims + o(s)` (mathlib's Taylor expansion of characteristic functions); and
  **Bernoulli's law of large numbers** `N/n → δ_p` in law for `N ~ Bin(n, p)`
  (`tendsto_map_binomial_div`), through `(1 + p(e^{it/n} − 1))ⁿ → e^{itp}`, so, pointwise,
  **Bernstein's theorem** `∑_{k ≤ n} C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ f(k/n) → f(p)` for bounded continuous `f`
  (`tendsto_sum_choose_mul_bernstein`); likewise `N/n → δ_x` in law for `N ~ Po(nx)`
  (`tendsto_map_poissonMeasure_div`), so the Szász–Mirakyan operators converge pointwise,
  `∑_k e^{−nx} (nx)ᵏ/k! f(k/n) → f(x)` (`tendsto_tsum_szasz`); and `Γ(n, n/x) → δ_x` in law
  (`tendsto_gammaMeasure_nat_div`), so `∫ f dΓ(n, n/x) → f(x)`
  (`tendsto_integral_gammaMeasure_nat_div`); and `N(x, vₙ) → δ_x` for `vₙ → 0`
  (`tendsto_gaussianReal_of_tendsto_zero`), so Weierstrass's smoothing `∫ f dN(x, 1/n) → f(x)`
  (`tendsto_integral_gaussianReal_inv`); and `C(x, σₙ) → δ_x` for `σₙ → 0`
  (`tendsto_cauchyMeasure_of_tendsto_zero`), so the Poisson integral of the upper half-plane has
  boundary values `f`, `∫ f dC(x, y) → f(x)` as `y = 1/n → 0` (`tendsto_integral_cauchyMeasure_inv`).

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex
open scoped NNReal Nat ENNReal

namespace ClassicalAnalysis

/-- `(1 − pₙ)^{⌈nt⌉} → e^{−ct}` for `n pₙ → c`, `t ≥ 0`. -/
theorem tendsto_one_sub_pow_ceil {c t : ℝ} (ht : 0 ≤ t) {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ => n * p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1 - p n) ^ ⌈(n : ℝ) * t⌉₊) atTop (𝓝 (rexp (-(c * t)))) := by
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp_apply]
    field_simp
  have hlog : Tendsto (fun n : ℕ => n * Real.log (1 + -p n)) atTop (𝓝 (-c)) :=
    Real.tendsto_nat_mul_log_one_add_of_tendsto (by simpa only [mul_neg] using hp.neg)
  have hceil : Tendsto (fun n : ℕ => (⌈(n : ℝ) * t⌉₊ : ℝ) / n) atTop (𝓝 t) := by
    have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, mul_comm t]
  have hlim := (hceil.mul hlog).rexp
  rw [show t * -c = -(c * t) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp0.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn hn0
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [show (⌈(n : ℝ) * t⌉₊ : ℝ) / n * (n * Real.log (1 + -p n)) =
      ⌈(n : ℝ) * t⌉₊ * Real.log (1 + -p n) by field_simp, ← sub_eq_add_neg, Real.exp_nat_mul,
    Real.exp_log (by linarith)]

/-- **The exponential law as a limit of geometric laws**: for `Nₙ ~ Geom(pₙ)` with `n pₙ → c > 0`,
`P(Nₙ ≥ nt) → e^{−ct}`, `t ≥ 0`, so `Nₙ/n` tends in law to `Exp(c)`. -/
theorem tendsto_measureReal_geometricMeasure_Ici {c : ℝ} (hc : 0 < c) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (geometricMeasure (p n)).real (Ici ⌈(n : ℝ) * t⌉₊)) atTop
      (𝓝 (rexp (-(c * t)))) := by
  refine (tendsto_one_sub_pow_ceil ht hp).congr' ?_
  filter_upwards [hp.eventually (lt_mem_nhds hc)] with n hn
  have hpn : p n ≠ 0 := by
    rintro h
    rw [h] at hn
    simp at hn
  rw [measureReal_geometricMeasure_Ici hpn]

/-- **The law of rare events**: `Bin(n, pₙ){k} → Po(c){k}` for `n pₙ → c`. The atom is
`(n)ₖ pₙᵏ/k! · (1 − pₙ)ⁿ/(1 − pₙ)ᵏ`, with `(n − i) pₙ → c` for each `i < k`, `(1 − pₙ)ⁿ → e^{−c}` and
`pₙ → 0`. -/
theorem tendsto_binomial_real_singleton {c : ℝ≥0} {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n => (binomial n (p n)).real {k}) atTop (𝓝 (Po(c).real {k})) := by
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    have h := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp_apply]
    field_simp
  have hA : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) * p n)) atTop
      (𝓝 ((c : ℝ) ^ k)) := by
    rw [show (c : ℝ) ^ k = ∏ _i ∈ Finset.range k, (c : ℝ) by simp]
    refine tendsto_finsetProd _ fun i _ => ?_
    have h := hp.sub (hp0.const_mul (i : ℝ))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [Nat.cast_sub hn]
    ring
  have hB : Tendsto (fun n : ℕ => (1 - (p n : ℝ)) ^ n) atTop (𝓝 (rexp (-c))) := by
    have h := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => -(p n : ℝ))
      (by simpa only [mul_neg] using hp.neg)
    simpa only [← sub_eq_add_neg] using h
  have hC : Tendsto (fun n : ℕ => (1 - (p n : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).pow k
  have hlim := ((hA.div_const (k ! : ℝ)).mul hB).div hC one_ne_zero
  rw [poissonMeasure_real_singleton]
  convert hlim.congr' ?_ using 2
  · ring
  filter_upwards [eventually_ge_atTop k, hp0.eventually (gt_mem_nhds one_pos)] with n hn hpn
  have h1 : (1 - (p n : ℝ)) ≠ 0 := by linarith
  have hd : (n.descFactorial k : ℝ) = (k ! : ℝ) * n.choose k := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  simp only [Pi.div_apply]
  rw [binomial_real_singleton, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, hd, pow_sub₀ _ h1 hn]
  field_simp

/-- `r (e^{iu} − 1 − iu) → −t²/2` for `u = t/√r`, `r → ∞`, from `|e^{z} − 1 − z − z²/2| ≤ C|z|³`. -/
theorem tendsto_mul_cexp_sub_one_sub {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (t : ℝ) :
    Tendsto (fun n => (r n : ℂ) * (cexp ((t / √(r n) : ℝ) * I) - 1 - (t / √(r n) : ℝ) * I))
      atTop (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
  have hsq : Tendsto (fun n => √(r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hr
  have hbound : Tendsto (fun n => |t| ^ 3 / √(r n) * (2 / 9 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hsq).mul_const (2 / 9 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
  filter_upwards [hsq.eventually_ge_atTop (max |t| 1), hr.eventually_gt_atTop 0]
    with n hn hrn
  have hs : 0 < √(r n) := Real.sqrt_pos.2 hrn
  set u := t / √(r n)
  have hu : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact (le_max_left _ _).trans hn
  have hx : ‖(u : ℂ) * I‖ = |u| := by simp
  have hb := Complex.exp_bound (x := (u : ℂ) * I) (by rw [hx]; exact hu) (n := 3) (by norm_num)
  set E := cexp ((u : ℂ) * I) - 1 - (u : ℂ) * I - ((u : ℂ) * I) ^ 2 / 2
  have hE : ‖E‖ ≤ |u| ^ 3 * (2 / 9) := by
    have : E = cexp ((u : ℂ) * I) - ∑ m ∈ Finset.range 3, ((u : ℂ) * I) ^ m / (m ! : ℕ) := by
      simp only [E, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [this, hx] at *
    convert hb using 2
    norm_num [Nat.factorial]
  have hru : (r n : ℂ) * ((u : ℂ) * I) ^ 2 / 2 = -((t : ℂ) ^ 2 / 2) := by
    have h1 : r n * u ^ 2 = t ^ 2 := by
      simp only [u, div_pow, Real.sq_sqrt hrn.le]; field_simp
    have h' : (r n : ℂ) * (u : ℂ) ^ 2 = (t : ℂ) ^ 2 := by exact_mod_cast h1
    rw [mul_pow, I_sq]
    linear_combination (-1 / 2 : ℂ) * h'
  have hid : (r n : ℂ) * (cexp ((u : ℂ) * I) - 1 - (u : ℂ) * I) - -((t : ℂ) ^ 2 / 2) =
      (r n : ℂ) * E := by
    simp only [E]
    linear_combination hru
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn.le]
  calc r n * ‖E‖ ≤ r n * (|u| ^ 3 * (2 / 9)) := by gcongr
    _ = |t| ^ 3 / √(r n) * (2 / 9) := by
        have h3 : √(r n) ^ 3 = r n * √(r n) := by
          rw [pow_succ, Real.sq_sqrt hrn.le]
        simp only [u, abs_div, abs_of_pos hs, div_pow, h3]
        field_simp

/-- The characteristic function of the standardised Poisson law:
`E e^{it(N − r)/√r} = exp(r(e^{iu} − 1 − iu))`, `u = t/√r`, for `N ~ Po(r)`. -/
theorem charFun_map_poissonMeasure_standardize (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map fun k : ℕ => ((k : ℝ) - r) / √r) t =
      cexp ((r : ℂ) * (cexp ((t / √r : ℝ) * I) - 1 - (t / √r : ℝ) * I)) := by
  rcases (show (0 : ℝ≥0) ≤ r from bot_le).eq_or_lt with h | h
  · subst h
    simp
  have hs : 0 < √(r : ℝ) := Real.sqrt_pos.2 h
  rw [show (fun k : ℕ => ((k : ℝ) - r) / √r) = (fun x : ℝ => (x - r) / √r) ∘ (Nat.cast : ℕ → ℝ)
    from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  have : ∀ x : ℝ, cexp ((t : ℂ) * (((x - r) / √r : ℝ) : ℂ) * I) =
      cexp (-((t / √r : ℝ) * r : ℝ) * I) * cexp (((t / √r : ℝ) : ℂ) * x * I) := fun x => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [this]
  rw [integral_const_mul, ← charFun_apply_real, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The Gaussian limit of the Poisson law**: for `N ~ Po(rₙ)` with `rₙ → ∞`, `(N − rₙ)/√rₙ`
tends in law to `N(0, 1)`, by Lévy's continuity theorem. -/
theorem tendsto_map_poissonMeasure_standardize {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(poissonMeasure (r n)).map
        fun k : ℕ => ((k : ℝ) - r n) / √(r n), inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_map_poissonMeasure_standardize, charFun_gaussianReal]
  have h := (tendsto_mul_cexp_sub_one_sub hr t).cexp
  convert h using 2
  push_cast
  ring_nf

/-- The second-order Taylor bound `|e^{ia} − 1 − ia + a²/2| ≤ (2/9)|a|³` for real `|a| ≤ 1`. -/
theorem norm_cexp_mul_I_sub_le {a : ℝ} (ha : |a| ≤ 1) :
    ‖cexp (a * I) - 1 - a * I + (a : ℂ) ^ 2 / 2‖ ≤ (2 / 9) * |a| ^ 3 := by
  have hx : ‖(a : ℂ) * I‖ = |a| := by simp
  have hb := Complex.exp_bound (x := (a : ℂ) * I) (by rw [hx]; exact ha) (n := 3) (by norm_num)
  have : cexp (a * I) - 1 - a * I + (a : ℂ) ^ 2 / 2 =
      cexp ((a : ℂ) * I) - ∑ m ∈ Finset.range 3, ((a : ℂ) * I) ^ m / (m ! : ℕ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    simp only [mul_pow, I_sq, pow_zero, pow_one]
    ring
  rw [this]
  rw [hx] at hb
  convert hb using 1
  norm_num [Nat.factorial]
  ring

/-- `n ((1 − p) e^{−ipu} + p e^{i(1−p)u} − 1) → −t²/2` for `u = t/(σ√n)`, `σ² = p(1 − p)`. -/
theorem tendsto_nat_mul_binomial_charFun_sub_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * ((1 - p) * cexp (-(p * (t / (√(p * (1 - p)) * √n)) : ℝ) * I) +
        p * cexp (((1 - p) * (t / (√(p * (1 - p)) * √n)) : ℝ) * I) - 1))
      atTop (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
  set σ := √(p * (1 - p))
  have hσ : 0 < σ := Real.sqrt_pos.2 (by nlinarith)
  have hσ2 : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (by nlinarith)
  have hsq : Tendsto (fun n : ℕ => σ * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  have hbound : Tendsto (fun n : ℕ => (2 / 9) * |t| ^ 3 / σ ^ 2 / (σ * √(n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
  filter_upwards [hsq.eventually_ge_atTop (max |t| 1), eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < σ * √(n : ℝ) := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  set u := t / (σ * √(n : ℝ))
  have hu : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact (le_max_left _ _).trans hn
  have hn' : (n : ℝ) * u ^ 2 * σ ^ 2 = t ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [u, div_pow, mul_pow, Real.sq_sqrt this.le]
    field_simp
  have h1 := norm_cexp_mul_I_sub_le (a := -(p * u)) (by
    rw [abs_neg, abs_mul, abs_of_pos hp0]; nlinarith [abs_nonneg u])
  have h2 := norm_cexp_mul_I_sub_le (a := (1 - p) * u) (by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - p)]; nlinarith [abs_nonneg u])
  set E1 := cexp ((-(p * u) : ℝ) * I) - 1 - ((-(p * u) : ℝ) : ℂ) * I + ((-(p * u) : ℝ) : ℂ) ^ 2 / 2
  set E2 := cexp (((1 - p) * u : ℝ) * I) - 1 - (((1 - p) * u : ℝ) : ℂ) * I +
    (((1 - p) * u : ℝ) : ℂ) ^ 2 / 2
  have hE : ‖(1 - (p : ℂ)) * E1 + p * E2‖ ≤ (2 / 9) * |u| ^ 3 := by
    calc ‖(1 - (p : ℂ)) * E1 + p * E2‖ ≤ (1 - p) * ‖E1‖ + p * ‖E2‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, show (1 : ℂ) - p = ((1 - p : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hp0.le]
      _ ≤ (1 - p) * ((2 / 9) * |-(p * u)| ^ 3) + p * ((2 / 9) * |(1 - p) * u| ^ 3) := by
          gcongr
      _ ≤ (2 / 9) * |u| ^ 3 := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (by linarith : 0 < 1 - p)]
          have hu0 := abs_nonneg u
          have : (1 - p) * p ^ 3 + p * (1 - p) ^ 3 ≤ 1 := by nlinarith
          nlinarith [pow_nonneg hu0 3]
  have h' : (n : ℂ) * (u : ℂ) ^ 2 * ((p : ℂ) * (1 - p)) = (t : ℂ) ^ 2 := by
    have := hn'
    rw [hσ2] at this
    exact_mod_cast this
  calc _ = ‖(n : ℂ) * ((1 - p) * E1 + p * E2)‖ := by
        congr 1
        simp only [E1, E2]
        push_cast
        linear_combination (-1 / 2 : ℂ) * h'
    _ = (n : ℝ) * ‖(1 - (p : ℂ)) * E1 + p * E2‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ n * ((2 / 9) * |u| ^ 3) := by gcongr
    _ = (2 / 9) * |t| ^ 3 / σ ^ 2 / (σ * √(n : ℝ)) := by
        have : (0 : ℝ) < n := by exact_mod_cast hn0
        have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt this.le
        simp only [u, abs_div, abs_of_pos hs, div_pow, mul_pow]
        have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 this
        field_simp
        rw [hsn]
        ring

/-- **The de Moivre–Laplace theorem**: for `N ~ Bin(n, p)`, `0 < p < 1`, `(N − np)/(σ√n)`,
`σ² = p(1 − p)`, tends in law to `N(0, 1)`: its characteristic function is
`((1 − p) e^{−ipu} + p e^{i(1−p)u})ⁿ`, `u = t/(σ√n)`, which tends to `e^{−t²/2}`. -/
theorem tendsto_map_binomial_standardize {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(binomial n p).map
        fun k : ℕ => ((k : ℝ) - n * p) / (√(p * (1 - p)) * √n), inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto
    (tendsto_nat_mul_binomial_charFun_sub_one hp0 hp1 t)
  convert h using 1
  · ext n
    set u := t / (√(p * (1 - p)) * √(n : ℝ))
    rw [show (fun k : ℕ => ((k : ℝ) - n * p) / (√(p * (1 - p)) * √n)) =
        (fun x : ℝ => (x - n * p) / (√(p * (1 - p)) * √n)) ∘ (Nat.cast : ℕ → ℝ) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    have : ∀ x : ℝ, cexp ((t : ℂ) * (((x - n * p) / (√(p * (1 - p)) * √n) : ℝ) : ℂ) * I) =
        cexp (-((p * u : ℝ) : ℂ) * I) ^ n * cexp ((u : ℂ) * x * I) := fun x => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [u]
      push_cast
      ring
    simp only [this]
    rw [integral_const_mul, ← charFun_apply_real, charFun_map_cast_binomial, ← mul_pow]
    congr 1
    rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_comm _ (p : ℂ), mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · congr 1
    push_cast
    ring_nf

/-- `m (e^{−iu}/(1 − iu) − 1) → −t²/2` for `u = t/√m`. -/
theorem tendsto_nat_mul_gamma_charFun_sub_one (t : ℝ) :
    Tendsto (fun m : ℕ => (m : ℂ) * (cexp (-((t / √m : ℝ) : ℂ) * I) / (1 - (t / √m : ℝ) * I) - 1))
      atTop (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
  have hsq : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun m : ℕ => (13 / 18) * |t| ^ 3 / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
  filter_upwards [hsq.eventually_ge_atTop (max |t| 1), eventually_gt_atTop 0] with m hm hm0
  have hs : 0 < √(m : ℝ) := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set u := t / √(m : ℝ)
  have hu : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact (le_max_left _ _).trans hm
  have hmu : (m : ℝ) * u ^ 2 = t ^ 2 := by
    simp only [u, div_pow, Real.sq_sqrt hm'.le]; field_simp
  have hmu' : (m : ℂ) * (u : ℂ) ^ 2 = (t : ℂ) ^ 2 := by exact_mod_cast hmu
  have hE := norm_cexp_mul_I_sub_le (a := -u) (by rwa [abs_neg])
  set E := cexp (((-u : ℝ) : ℂ) * I) - 1 - ((-u : ℝ) : ℂ) * I + ((-u : ℝ) : ℂ) ^ 2 / 2
  have hD : (1 : ℂ) - u * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hD1 : 1 ≤ ‖(1 : ℂ) - u * I‖ := by
    have := Complex.re_le_norm ((1 : ℂ) - u * I); simpa using this
  calc _ = ‖(m : ℂ) * ((E - I * (u : ℂ) ^ 3 / 2) / (1 - u * I))‖ := by
        congr 1
        simp only [E]
        push_cast
        generalize cexp (-(u : ℂ) * I) = z
        rw [div_sub_one hD, mul_div_assoc', mul_div_assoc', sub_eq_iff_eq_add,
          div_add' _ _ _ hD, div_left_inj' hD]
        linear_combination (-(1 : ℂ) / 2 + I * u / 2) * hmu'
    _ ≤ m * ((‖E‖ + |u| ^ 3 / 2) / 1) := by
        rw [norm_mul, Complex.norm_natCast, norm_div]
        gcongr
        refine (norm_sub_le _ _).trans_eq ?_
        simp [norm_pow]
    _ ≤ m * (((2 / 9) * |u| ^ 3 + |u| ^ 3 / 2) / 1) := by
        rw [abs_neg] at hE; gcongr
    _ = (13 / 18) * |t| ^ 3 / √(m : ℝ) := by
        have hsn : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm'.le
        simp only [u, abs_div, abs_of_pos hs, div_pow]
        field_simp
        rw [hsn]
        ring

/-- **The Gaussian limit of the gamma laws**: `(X − m)/√m` tends in law to `N(0, 1)` for
`X ~ Γ(m, 1)`, `m → ∞`, `m` an integer; the characteristic function is
`(e^{−iu}/(1 − iu))^m`, `u = t/√m`, which tends to `e^{−t²/2}`. -/
theorem tendsto_map_gammaMeasure_standardize :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(gammaMeasure ((n : ℝ) + 1) 1).map
        fun x => (x - ((n : ℝ) + 1)) / √((n : ℝ) + 1), by
          have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1) (by positivity) one_pos
          infer_instance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have h := (Complex.tendsto_one_add_pow_exp_of_tendsto
    (tendsto_nat_mul_gamma_charFun_sub_one t)).comp (tendsto_add_atTop_nat 1)
  convert h using 1
  · ext n
    simp only [Function.comp_apply, add_sub_cancel, Nat.cast_add, Nat.cast_one]
    set u := t / √((n : ℝ) + 1)
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have : ∀ x : ℝ, cexp ((t : ℂ) * (((x - ((n : ℝ) + 1)) / √((n : ℝ) + 1) : ℝ) : ℂ) * I) =
        cexp (-(u : ℂ) * I) ^ (n + 1) * cexp ((u : ℂ) * x * I) := fun x => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [u]
      push_cast
      ring
    simp only [this]
    rw [integral_const_mul, ← charFun_apply_real, charFun_gammaMeasure_nat one_pos, ← mul_pow]
    congr 1
    rw [ofReal_one, ← mul_div_assoc, mul_one]
  · congr 1
    push_cast
    ring_nf

/-- `n (e^{it/n} − 1) → it`. -/
theorem tendsto_nat_mul_cexp_div_sub_one (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (cexp ((t / n : ℝ) * I) - 1)) atTop (𝓝 (t * I)) := by
  have hbound : Tendsto (fun n : ℕ => t ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max |t| 1),
    eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hx : ‖((t / n : ℝ) : ℂ) * I‖ = |t| / n := by simp
  have hb := Complex.norm_exp_sub_one_sub_id_le (x := ((t / n : ℝ) : ℂ) * I) (by
    rw [hx, div_le_one hn']; exact (le_max_left _ _).trans hn)
  calc _ = ‖(n : ℂ) * (cexp ((t / n : ℝ) * I) - 1 - ((t / n : ℝ) : ℂ) * I)‖ := by
        congr 1
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        push_cast
        field_simp
    _ ≤ n * (|t| / n) ^ 2 := by
        rw [norm_mul, Complex.norm_natCast, ← hx]; gcongr
    _ = t ^ 2 / n := by
        rw [div_pow, sq_abs]; field_simp

/-- **The exponential law as the limit in law of rescaled geometric laws**: for `Nₙ ~ Geom(pₙ)`
with `n pₙ → c > 0`, `Nₙ/n` tends in law to `Exp(c)`; the characteristic function
`pₙ/(1 − (1 − pₙ) e^{it/n}) = n pₙ/(n(1 − e^{it/n}) + n pₙ e^{it/n})` tends to `c/(c − it)`. -/
theorem tendsto_map_geometricMeasure_div {c : ℝ} (hc : 0 < c) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(geometricMeasure (p n)).map
        fun k : ℕ => (k : ℝ) / n, inferInstance⟩) atTop
      (𝓝 ⟨expMeasure c, isProbabilityMeasure_expMeasure hc⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_expMeasure hc]
  have hpc : Tendsto (fun n : ℕ => ((n * (p n : ℝ) : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hp
  have he : Tendsto (fun n : ℕ => cexp ((t / n : ℝ) * I)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => ((t / n : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      have h := ((Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := t)).div_atTop tendsto_natCast_atTop_atTop)).mul_const I
      simpa using h
    simpa using this.cexp
  have hD : (-(t * I) + c * 1 : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hlim := hpc.div (((tendsto_nat_mul_cexp_div_sub_one t).neg).add (hpc.mul he)) hD
  rw [show (c : ℂ) / (c - t * I) = c / (-(t * I) + c * 1) by congr 1; ring]
  refine hlim.congr' ?_
  filter_upwards [hp.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with n hn hn0
  simp only [Pi.div_apply]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hpn : p n ≠ 0 := fun h => by rw [h] at hn; simp at hn
  have hp0 : (0 : ℝ) < p n := lt_of_le_of_ne (p n).2.1 (Ne.symm fun h => hpn (Subtype.ext h))
  set e := cexp ((t / n : ℝ) * I)
  have hen : ‖e‖ = 1 := by simp only [e]; exact Complex.norm_exp_ofReal_mul_I _
  have hD1 : (1 : ℂ) - (1 - p n) * e ≠ 0 := fun h => by
    have h1 : ‖(1 - (p n : ℂ)) * e‖ = 1 := by rw [← (sub_eq_zero.1 h), norm_one]
    rw [norm_mul, hen, mul_one, show (1 : ℂ) - p n = ((1 - p n : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [(p n).2.2])] at h1
    linarith
  have hD2 : -((n : ℂ) * (e - 1)) + ((n * (p n : ℝ) : ℝ) : ℂ) * e ≠ 0 := by
    rw [show -((n : ℂ) * (e - 1)) + ((n * (p n : ℝ) : ℝ) : ℂ) * e = n * (1 - (1 - p n) * e) by
      push_cast; ring]
    exact mul_ne_zero hn' hD1
  rw [show (fun k : ℕ => (k : ℝ) / n) = (fun x : ℝ => x / n) ∘ (Nat.cast : ℕ → ℝ) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [show ∀ x : ℝ, (t : ℂ) * ((x / n : ℝ) : ℂ) * I = ((t / n : ℝ) : ℂ) * x * I from
    fun x => by push_cast; ring]
  rw [← charFun_apply_real, charFun_map_cast_geometricMeasure hpn, div_eq_div_iff hD2 hD1]
  push_cast
  ring

/-- **The central limit theorem on the product space**: for a probability measure `ν` on `ℝ` with
mean `0` and variance `1`, `(√n)⁻¹ ∑_{i < n} xᵢ` tends in law to `N(0, 1)` under `ν^{⊗n}`; the
characteristic function is `φ_ν(t/√n)ⁿ` (mathlib's estimate for it). -/
theorem tendsto_map_pi_inv_sqrt_mul_sum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ∫ x, x ∂ν = 0) (h1 : ∫ x, x ^ 2 ∂ν = 1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n => ν).map
        fun x => (√n)⁻¹ * ∑ i, x i, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := ν) (X := id) aemeasurable_id
    (by simpa using h0) (by simpa using h1) t
  simp only [Measure.map_id] at h
  convert h using 2 with n
  · rw [charFun_map_mul_comp (by fun_prop), charFun_map_sum_pi_eq_prod]
    simp
  · push_cast; ring_nf

/-- **The Gaussian limit of the Irwin–Hall laws**: for independent uniforms `U₁, …, Uₙ` on `(0, 1)`,
`(∑ Uᵢ − n/2)/√(n/12)` tends in law to `N(0, 1)`, the uniform law standardised by
`y = √12 (x − 1/2)` having mean `0` and variance `1`. -/
theorem tendsto_map_pi_uniform_sum_standardize :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n =>
        (volume : Measure ℝ).restrict (Ioo 0 1)).map fun x => (∑ i, x i - n / 2) / √(n / 12), by
          have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
          infer_instance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  set g : ℝ → ℝ := fun x => √12 * (x - 1 / 2)
  have hp : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ := fun k =>
    (continuous_pow k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨m1, v1⟩ := integral_id_uniform
  have h0 : ∫ y, y ∂(μ.map g) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [g]
    rw [integral_const_mul, integral_sub (by simpa using hp 1) (integrable_const _), m1]
    simp
  have h1 : ∫ y, y ^ 2 ∂(μ.map g) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have h12 : √12 ^ 2 = (12 : ℝ) := Real.sq_sqrt (by norm_num)
    have : ∀ x : ℝ, g x ^ 2 = 12 * x ^ 2 - 12 * x + 3 := fun x => by
      simp only [g]; rw [mul_pow, h12]; ring
    simp only [this]
    have hx : Integrable (fun x : ℝ => x) μ := by simpa using hp 1
    have hi1 : Integrable (fun x : ℝ => 12 * x ^ 2 - 12 * x) μ :=
      ((hp 2).const_mul 12).sub (hx.const_mul 12)
    rw [integral_add hi1 (integrable_const _), integral_sub ((hp 2).const_mul 12) (hx.const_mul 12),
      integral_const_mul, integral_const_mul, integral_const]
    simp only [μ, probReal_univ, smul_eq_mul, one_mul] at m1 v1 ⊢
    nlinarith [m1, v1]
  have h := tendsto_map_pi_inv_sqrt_mul_sum (μ.map g) h0 h1
  refine h.congr fun n => Subtype.ext ?_
  simp only
  rw [← Measure.pi_map_pi (fun _ => by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, g, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 12)]
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have : 0 < √(12 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- **The Gaussian limit of the simple random walk**: for independent steps `±1` with probability
`1/2` each, `Sₙ/√n` tends in law to `N(0, 1)`. -/
theorem tendsto_map_pi_rademacher_sum :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n =>
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))).map
        fun x => (√n)⁻¹ * ∑ i, x i, by
          have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
              (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := ⟨by
            simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
            rw [ENNReal.add_halves]⟩
          infer_instance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.add_halves]⟩
  refine tendsto_map_pi_inv_sqrt_mul_sum _ ?_ ?_
  · rw [integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  · rw [integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num

/-- **The law of rare events in law**: `Bin(n, pₙ) → Po(c)` weakly for `n pₙ → c`, the
characteristic function `(1 + pₙ(e^{it} − 1))ⁿ` tending to `exp(c(e^{it} − 1))`. -/
theorem tendsto_map_cast_binomial {c : ℝ≥0} {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(binomial n (p n)).map (Nat.cast : ℕ → ℝ),
        inferInstance⟩) atTop (𝓝 ⟨(poissonMeasure c).map (Nat.cast : ℕ → ℝ), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_map_cast_binomial, charFun_map_cast_poissonMeasure]
  have hpc : Tendsto (fun n : ℕ => ((n * (p n : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((c : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hp
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => (p n : ℂ) * (cexp (t * I) - 1)) (t := (c : ℂ) * (cexp (t * I) - 1))
    (by simpa only [← mul_assoc, ofReal_mul, ofReal_natCast] using hpc.mul_const (cexp (t * I) - 1))
  convert h using 2 with n
  ring

/-- **The gamma law as a limit of negative binomial laws**: for `m + 1` independent copies of
`Nₙ/n`, `Nₙ ~ Geom(pₙ)`, `n pₙ → c > 0`, the sum tends in law to `Γ(m + 1, c)`, the
characteristic functions being the `(m + 1)`-st powers of those of `Nₙ/n` and `Exp(c)`. -/
theorem tendsto_map_sum_pi_geometricMeasure_div {c : ℝ} (hc : 0 < c) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 c)) (m : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(Measure.pi fun _ : Fin (m + 1) =>
        (geometricMeasure (p n)).map fun k : ℕ => (k : ℝ) / n).map fun x => ∑ i, x i,
        inferInstance⟩) atTop
      (𝓝 ⟨gammaMeasure ((m : ℝ) + 1) c, isProbabilityMeasure_gammaMeasure (by positivity) hc⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (tendsto_map_geometricMeasure_div hc hp) t).pow (m + 1)
  simp only [ProbabilityMeasure.coe_mk, charFun_expMeasure hc] at h
  simp only [ProbabilityMeasure.coe_mk, charFun_map_sum_pi_eq_prod, Finset.prod_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, charFun_gammaMeasure_nat hc]
  exact h

open Asymptotics in
/-- `φ_ν(s) = 1 + i m s + o(s)` at `0` for `ν` integrable with mean `m`. -/
theorem isLittleO_charFun_sub_one_add (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) :
    (fun s : ℝ => charFun ν s - (1 + s * I * ∫ x, x ∂ν)) =o[𝓝 0] fun s => s := by
  have hm : MemLp id ((1 : ℕ) : ℝ≥0∞) ν := by simpa using memLp_one_iff_integrable.2 hν
  have h := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hm)
  simp only [sub_zero, pow_one] at h
  convert h using 3 with s
  rw [taylorWithinEval_charFun_zero hm]
  simp [Finset.sum_range_succ]

open Asymptotics in
/-- **The weak law of large numbers in law, on the product space**: for an integrable probability
measure `ν` on `ℝ` with mean `m`, the law of `(1/n) ∑_{i < n} xᵢ` under `ν^{⊗n}` tends to `δ_m`, the
characteristic function `φ_ν(t/n)ⁿ` tending to `e^{itm}`. -/
theorem tendsto_map_pi_inv_mul_sum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n => ν).map
        fun x => (n : ℝ)⁻¹ * ∑ i, x i, inferInstance⟩) atTop
      (𝓝 ⟨Measure.dirac (∫ x, x ∂ν), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac]
  have e : ∀ n : ℕ, charFun ((Measure.pi fun _ : Fin n => ν).map fun x => (n : ℝ)⁻¹ * ∑ i, x i) t =
      charFun ν ((n : ℝ)⁻¹ * t) ^ n := fun n => by
    rw [charFun_map_mul_comp (by fun_prop), charFun_map_sum_pi_eq_prod]
    simp
  simp only [e]
  apply tendsto_pow_exp_of_isLittleO_sub_add_div
  have hs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const t
  have h := (isLittleO_charFun_sub_one_add ν hν).comp_tendsto hs
  have aux : (fun n : ℕ => ‖(1 / n : ℂ)‖) = fun n : ℕ => ‖(1 / n : ℝ)‖ := by simp
  rw [← isLittleO_norm_right, aux, isLittleO_norm_right]
  refine .of_const_mul_right (c := t) ?_
  convert h using 2 with n
  · simp only [Function.comp_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
  · simp only [Function.comp_apply]
    ring

/-- **The Gaussian limit of the chi-square laws**: for independent standard Gaussians
`X₁, …, Xₙ`, `(∑ Xᵢ² − n)/√(2n)` tends in law to `N(0, 1)`, the law of `(X² − 1)/√2` having mean `0`
and variance `(3 − 2 + 1)/2 = 1`. -/
theorem tendsto_map_pi_gaussianReal_sum_sq_standardize :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n =>
        gaussianReal 0 1).map fun x => (∑ i, x i ^ 2 - n) / √(2 * n), inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  set μ := gaussianReal 0 1
  set g : ℝ → ℝ := fun x => (x ^ 2 - 1) / √2
  have hp : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ := fun k => by
    simpa using (memLp_aeval_gaussianReal (Polynomial.X ^ k : Polynomial ℤ)).integrable one_le_two
  have m2 : ∫ x, x ^ 2 ∂μ = 1 := by simpa using integral_pow_two_mul_gaussianReal 1
  have m4 : ∫ x, x ^ 4 ∂μ = 3 := by simpa using integral_pow_two_mul_gaussianReal 2
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : ∫ y, y ∂(μ.map g) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [g]
    rw [integral_div, integral_sub (hp 2) (integrable_const _), m2]
    simp
  have h1 : ∫ y, y ^ 2 ∂(μ.map g) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have : ∀ x : ℝ, g x ^ 2 = (x ^ 4 - 2 * x ^ 2 + 1) / 2 := fun x => by
      simp only [g]; rw [div_pow, hs2]; ring
    simp only [this]
    have hi1 : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) μ := (hp 4).sub ((hp 2).const_mul 2)
    rw [integral_div, integral_add hi1 (integrable_const _), integral_sub (hp 4) ((hp 2).const_mul 2),
      integral_const_mul, integral_const, m2, m4]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have h := tendsto_map_pi_inv_sqrt_mul_sum (μ.map g) h0 h1
  refine h.congr fun n => Subtype.ext ?_
  simp only
  rw [← Measure.pi_map_pi (fun _ => by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- **Bernoulli's law of large numbers in law**: `N/n → δ_p` in law for `N ~ Bin(n, p)`, the
characteristic function `(1 + p(e^{it/n} − 1))ⁿ` tending to `e^{itp}`. -/
theorem tendsto_map_binomial_div (p : unitInterval) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(binomial n p).map fun k : ℕ => (k : ℝ) / n,
        inferInstance⟩) atTop (𝓝 ⟨Measure.dirac (p : ℝ), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac]
  have e : ∀ n : ℕ, charFun ((binomial n p).map fun k : ℕ => (k : ℝ) / n) t =
      (1 + (p : ℂ) * (cexp ((t / n : ℝ) * I) - 1)) ^ n := fun n => by
    rw [show (fun k : ℕ => (k : ℝ) / n) = (fun x : ℝ => x / n) ∘ (Nat.cast : ℕ → ℝ) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [show ∀ x : ℝ, (t : ℂ) * ((x / n : ℝ) : ℂ) * I = ((t / n : ℝ) : ℂ) * x * I from
      fun x => by push_cast; ring]
    rw [← charFun_apply_real, charFun_map_cast_binomial]
    ring
  simp only [e]
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n : ℕ => (p : ℂ) * (cexp ((t / n : ℝ) * I) - 1)) (t := (p : ℂ) * (t * I))
    (((tendsto_nat_mul_cexp_div_sub_one t).const_mul (p : ℂ)).congr fun n => by ring)
  convert h using 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring_nf

/-- **The central limit theorem of Lindeberg–Lévy, on the product space**: for a probability
measure `ν` on `ℝ` with a second moment, mean `m` and variance `σ² > 0`, `(∑_{i < n} xᵢ − nm)/(σ√n)`
tends in law to `N(0, 1)` under `ν^{⊗n}`. -/
theorem tendsto_map_pi_sum_standardize (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {σ : ℝ} (hσ : 0 < σ)
    (hv : ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν = σ ^ 2) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n => ν).map
        fun x => (∑ i, x i - n * ∫ y, y ∂ν) / (σ * √n), inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  set m := ∫ y, y ∂ν
  set g : ℝ → ℝ := fun x => (x - m) / σ
  have hi : Integrable (fun x : ℝ => x) ν := hν.integrable one_le_two
  have hi2 : Integrable (fun x : ℝ => (x - m) ^ 2) ν :=
    (hν.sub (memLp_const m)).integrable_sq
  have h0 : ∫ y, y ∂(ν.map g) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [g]
    rw [integral_div, integral_sub hi (integrable_const _)]
    simp [m]
  have h1 : ∫ y, y ^ 2 ∂(ν.map g) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [g, div_pow]
    rw [integral_div, hv]
    field_simp
  have h := tendsto_map_pi_inv_sqrt_mul_sum (ν.map g) h0 h1
  refine h.congr fun n => Subtype.ext ?_
  simp only
  rw [← Measure.pi_map_pi (fun _ => by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  field_simp

/-- **The Poisson limit of negative binomial laws**: for `r` independent `Geom(pᵣ)` variables with
`r(1 − pᵣ) → λ`, the sum tends in law to `Po(λ)`; with `q = 1 − p`, the characteristic function of
`Geom(p)` is `1 + w`, `w = q(e^{it} − 1)/(1 − q e^{it})`, and `r w → λ(e^{it} − 1)`. -/
theorem tendsto_map_sum_pi_geometricMeasure {c : ℝ≥0} {p : ℕ → unitInterval}
    (hp : Tendsto (fun r : ℕ => r * (1 - (p r : ℝ))) atTop (𝓝 c)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun r => ⟨(Measure.pi fun _ : Fin r =>
        (geometricMeasure (p r)).map (Nat.cast : ℕ → ℝ)).map fun x => ∑ i, x i,
        inferInstance⟩) atTop (𝓝 ⟨(poissonMeasure c).map (Nat.cast : ℕ → ℝ), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_map_sum_pi_eq_prod, Finset.prod_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, charFun_map_cast_poissonMeasure]
  set q : ℕ → ℝ := fun r => 1 - (p r : ℝ)
  have h' : Tendsto q atTop (𝓝 0) := by
    have h := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [Function.comp_apply, q]
    field_simp
  have hq0 : Tendsto (fun r => ((q r : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h'
  have hrq : Tendsto (fun r : ℕ => ((r * q r : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto _).comp hp
  set e := cexp (t * I)
  have hD : Tendsto (fun r => 1 - ((q r : ℝ) : ℂ) * e) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hq0.mul_const e)
  have hw := (hrq.mul_const (e - 1)).div hD one_ne_zero
  rw [div_one] at hw
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun r => ((q r : ℝ) : ℂ) * (e - 1) / (1 - ((q r : ℝ) : ℂ) * e)) (t := (c : ℂ) * (e - 1))
    (hw.congr fun r => by simp only [Pi.div_apply]; push_cast; ring)
  refine h.congr' ?_
  filter_upwards [h'.eventually (gt_mem_nhds one_pos)] with r hr
  have hq : 0 ≤ q r := by simp only [q]; linarith [(p r).2.2]
  have hpn : p r ≠ 0 := fun h => by simp only [q, h] at hr; norm_num at hr
  have hen : ‖e‖ = 1 := by simp only [e]; exact Complex.norm_exp_ofReal_mul_I _
  have hD1 : (1 : ℂ) - ((q r : ℝ) : ℂ) * e ≠ 0 := fun h => by
    have h1 : ‖((q r : ℝ) : ℂ) * e‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg hq] at h1
    linarith
  rw [charFun_map_cast_geometricMeasure hpn]
  congr 1
  rw [eq_div_iff (by simpa [q] using hD1)]
  field_simp
  simp only [q]
  push_cast
  ring

open BoundedContinuousFunction in
/-- **Bernstein's theorem, pointwise, by Bernoulli's law of large numbers**: for a bounded continuous
`f`, `∑_{k ≤ n} C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ f(k/n) = E f(N/n) → f(p)`, `N ~ Bin(n, p)`. -/
theorem tendsto_sum_choose_mul_bernstein (p : unitInterval) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)) * f (k / n)) atTop (𝓝 (f p)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_map_binomial_div p)) f
  simp only [ProbabilityMeasure.coe_mk, integral_dirac] at h
  refine h.congr fun n => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_binomial]
  simp only [smul_eq_mul]

/-- **The law of large numbers for the Poisson laws, in law**: `N/n → δ_x` for `N ~ Po(nx)`, the
characteristic function `exp(nx(e^{it/n} − 1))` tending to `e^{itx}`. -/
theorem tendsto_map_poissonMeasure_div (x : ℝ≥0) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(poissonMeasure (n * x)).map
        fun k : ℕ => (k : ℝ) / n, inferInstance⟩) atTop (𝓝 ⟨Measure.dirac (x : ℝ), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac]
  have e : ∀ n : ℕ, charFun ((poissonMeasure (n * x)).map fun k : ℕ => (k : ℝ) / n) t =
      cexp ((x : ℂ) * (n * (cexp ((t / n : ℝ) * I) - 1))) := fun n => by
    rw [show (fun k : ℕ => (k : ℝ) / n) = (fun y : ℝ => y / n) ∘ (Nat.cast : ℕ → ℝ) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [show ∀ y : ℝ, (t : ℂ) * ((y / n : ℝ) : ℂ) * I = ((t / n : ℝ) : ℂ) * y * I from
      fun y => by push_cast; ring]
    rw [← charFun_apply_real, charFun_map_cast_poissonMeasure]
    push_cast
    ring_nf
  simp only [e]
  have h := (((tendsto_nat_mul_cexp_div_sub_one t).const_mul (x : ℂ))).cexp
  convert h using 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring_nf

open BoundedContinuousFunction in
/-- **The Szász–Mirakyan operators converge pointwise**: for a bounded continuous `f` and `x ≥ 0`,
`∑_k e^{−nx} (nx)ᵏ/k! f(k/n) = E f(N/n) → f(x)`, `N ~ Po(nx)`. -/
theorem tendsto_tsum_szasz (x : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, (rexp (-(n * x)) * (n * x) ^ k / k !) * f (k / n)) atTop
      (𝓝 (f x)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_map_poissonMeasure_div x)) f
  simp only [ProbabilityMeasure.coe_mk, integral_dirac] at h
  refine h.congr fun n => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_poissonMeasure]
  simp only [smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]

/-- **The gamma laws concentrate**: `Γ(n, n/x) → δ_x` in law for `x > 0`, `n → ∞` through the
integers, the characteristic function `(1 − itx/n)^{−n}` tending to `e^{itx}`. -/
theorem tendsto_gammaMeasure_nat_div {x : ℝ} (hx : 0 < x) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun m : ℕ => ⟨gammaMeasure ((m : ℝ) + 1) (((m : ℝ) + 1) / x),
        isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)⟩) atTop
      (𝓝 ⟨Measure.dirac x, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac]
  have h := ((Complex.tendsto_one_add_div_pow_exp (-((t * x : ℝ) : ℂ) * I)).comp
    (tendsto_add_atTop_nat 1)).inv₀ (Complex.exp_ne_zero _)
  rw [← Complex.exp_neg] at h
  convert h using 2 with m
  · simp only [Function.comp_apply]
    rw [charFun_gammaMeasure_nat (by positivity), ← inv_pow]
    congr 1
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hD : (1 + (m : ℂ)) - x * t * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    push_cast
    field_simp
    ring_nf
  · simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf

open BoundedContinuousFunction in
/-- **The gamma operators converge pointwise**: `∫ f dΓ(n, n/x) → f(x)` for a bounded continuous `f`
and `x > 0`, the approximation behind the Post–Widder inversion of the Laplace transform. -/
theorem tendsto_integral_gammaMeasure_nat_div {x : ℝ} (hx : 0 < x) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ y, f y ∂(gammaMeasure ((m : ℝ) + 1) (((m : ℝ) + 1) / x))) atTop
      (𝓝 (f x)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_gammaMeasure_nat_div hx)) f
  simpa only [ProbabilityMeasure.coe_mk, integral_dirac] using h

/-- **The Gaussian laws concentrate**: `N(x, vₙ) → δ_x` in law for `vₙ → 0`, the characteristic
function `e^{itx − vₙt²/2}` tending to `e^{itx}`. -/
theorem tendsto_gaussianReal_of_tendsto_zero (x : ℝ) {v : ℕ → ℝ≥0}
    (hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨gaussianReal x (v n), inferInstance⟩) atTop
      (𝓝 ⟨Measure.dirac x, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac, charFun_gaussianReal]
  have hc : Tendsto (fun n => ((v n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hv
  have h := ((tendsto_const_nhds (x := (t : ℂ) * x * I)).sub
    (hc.mul_const ((t : ℂ) ^ 2 / 2))).cexp
  convert h using 2 with n
  · ring_nf
  · simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf

open BoundedContinuousFunction in
/-- **Weierstrass's smoothing converges pointwise**: `∫ f dN(x, 1/n) → f(x)` for a bounded continuous
`f`, the integral against the heat kernel `√(n/2π) e^{−n(y−x)²/2}`. -/
theorem tendsto_integral_gaussianReal_inv (x : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ y, f y ∂(gaussianReal x (n : ℝ≥0)⁻¹)) atTop (𝓝 (f x)) := by
  have hv : Tendsto (fun n : ℕ => (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_gaussianReal_of_tendsto_zero x hv)) f
  simpa only [ProbabilityMeasure.coe_mk, integral_dirac] using h

/-- **The Cauchy laws concentrate**: `C(x, σₙ) → δ_x` in law for `σₙ → 0`, the characteristic
function `e^{itx − σₙ|t|}` tending to `e^{itx}`. -/
theorem tendsto_cauchyMeasure_of_tendsto_zero (x : ℝ) {σ : ℕ → ℝ≥0}
    (hσ : Tendsto (fun n => (σ n : ℝ)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨cauchyMeasure x (σ n), inferInstance⟩) atTop
      (𝓝 ⟨Measure.dirac x, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac, charFun_cauchyMeasure]
  have hc : Tendsto (fun n => ((σ n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hσ
  have h := ((tendsto_const_nhds (x := (t : ℂ) * x * I)).sub (hc.mul_const ((|t| : ℝ) : ℂ))).cexp
  convert h using 2 with n
  · simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf

open BoundedContinuousFunction in
/-- **The Poisson integral of the upper half-plane has boundary values `f`**: for a bounded
continuous `f`, `∫ f dC(x, y) = (1/π) ∫ f(s) y/((s − x)² + y²) ds → f(x)` as `y = 1/n → 0`. -/
theorem tendsto_integral_cauchyMeasure_inv (x : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ s, f s ∂(cauchyMeasure x (n : ℝ≥0)⁻¹)) atTop (𝓝 (f x)) := by
  have hv : Tendsto (fun n : ℕ => (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_cauchyMeasure_of_tendsto_zero x hv)) f
  simpa only [ProbabilityMeasure.coe_mk, integral_dirac] using h

/-- **Pólya's characterization under a second moment only**: a probability measure `ν` on `ℝ` with
`∫ x² dν = 1` such that `(X + Y)/√2 ~ ν` for independent `X, Y ~ ν` is `N(0, 1)`. The mean is `0`, as
`m = √2 m`; for `φ = φ_ν`, `φ(t) = φ(t/√2)²` gives `φ(t) = φ(t/√(2ᵏ))^{2ᵏ}`, which tends to
`e^{−t²/2}` by the central limit estimate along `n = 2ᵏ`. -/
theorem eq_gaussianReal_of_map_add_div_sqrt_two_of_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h1 : ∫ x, x ^ 2 ∂ν = 1)
    (hfix : (ν.prod ν).map (fun q : ℝ × ℝ => (q.1 + q.2) / √2) = ν) :
    ν = gaussianReal 0 1 := by
  have hi2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    by_contra h; rw [integral_undef h] at h1; norm_num at h1
  have hi : Integrable (fun x : ℝ => x) ν :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi2).integrable one_le_two
  have h0 : ∫ x, x ∂ν = 0 := by
    have h := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) hfix
    rw [integral_map (by fun_prop) (by fun_prop), integral_div,
      integral_add (hi.comp_fst ν) (hi.comp_snd ν), integral_fun_fst (f := fun x => x),
      integral_fun_snd (f := fun x => x)] at h
    simp only [probReal_univ, one_smul] at h
    have hs2 : √(2 : ℝ) < 2 := by
      have := Real.sq_sqrt (zero_le_two (α := ℝ))
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    field_simp at h
    rcases mul_eq_mul_left_iff.1 h with h | h
    · linarith
    · exact h
  have hφ : ∀ t, charFun ν t = charFun ν (t / √2) ^ 2 := fun t => by
    conv_lhs => rw [← hfix]
    rw [show (fun q : ℝ × ℝ => (q.1 + q.2) / √2) = (fun x => (√2)⁻¹ * x) ∘ (fun q : ℝ × ℝ => q.1 + q.2)
      from funext fun q => by simp [div_eq_inv_mul],
      ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_mul, ← Measure.conv, charFun_conv]
    rw [div_eq_inv_mul, sq]
  have hk : ∀ (k : ℕ) t, charFun ν t = charFun ν ((√(2 ^ k : ℕ))⁻¹ * t) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [ih t, hφ ((√(2 ^ k : ℕ))⁻¹ * t), ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
      congr 2
      rw [div_eq_inv_mul, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      push_cast
      ring_nf
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hlim := (tendsto_charFun_inv_sqrt_mul_pow (P := ν) (X := id) aemeasurable_id
    (by simpa using h0) (by simpa using h1) t).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simp only [Measure.map_id] at hlim
  have hc : Tendsto (fun k : ℕ => charFun ν t) atTop (𝓝 (cexp (-(t : ℂ) ^ 2 / 2))) :=
    hlim.congr fun k => (hk k t).symm
  rw [tendsto_const_nhds_iff.1 hc, charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- **Convergence in law to `N(0, 1)` gives convergence of the distribution functions**:
`μₙ(−∞, t] → Φ(t)` for every `t`, the frontier `{t}` of `(−∞, t]` carrying no Gaussian mass
(mathlib's portmanteau theorem). -/
theorem tendsto_measureReal_Iic_of_tendsto_gaussianReal {μ : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) (t : ℝ) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic t))) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := Iic t) (by
    rw [frontier_Iic]
    exact measure_singleton (μ := gaussianReal 0 1) t)
  have h'' := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Iic t))).comp h'
  simpa [Function.comp_def, measureReal_def] using h''

/-- **The de Moivre–Laplace theorem for the distribution function**: for `N ~ Bin(n, p)`,
`0 < p < 1`, `P((N − np)/√(np(1 − p)) ≤ t) → Φ(t)` for every `t`. -/
theorem tendsto_measureReal_binomial_standardize_le {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ((binomial n p).map
        fun k : ℕ => ((k : ℝ) - n * p) / (√(p * (1 - p)) * √n)).real (Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic t))) :=
  tendsto_measureReal_Iic_of_tendsto_gaussianReal (tendsto_map_binomial_standardize hp0 hp1) t

/-- **The Gaussian limit of the Poisson distribution function**: for `N ~ Po(rₙ)`, `rₙ → ∞`,
`P((N − rₙ)/√rₙ ≤ t) → Φ(t)` for every `t`. -/
theorem tendsto_measureReal_poissonMeasure_standardize_le {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => ((poissonMeasure (r n)).map
        fun k : ℕ => ((k : ℝ) - r n) / √(r n)).real (Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic t))) :=
  tendsto_measureReal_Iic_of_tendsto_gaussianReal (tendsto_map_poissonMeasure_standardize hr) t

/-- **The Gaussian limit of the gamma distribution function**: for `X ~ Γ(m, 1)`,
`P((X − m)/√m ≤ t) → Φ(t)` for every `t`, `m → ∞` through the integers. -/
theorem tendsto_measureReal_gammaMeasure_standardize_le (t : ℝ) :
    Tendsto (fun n : ℕ => ((gammaMeasure ((n : ℝ) + 1) 1).map
        fun x => (x - ((n : ℝ) + 1)) / √((n : ℝ) + 1)).real (Iic t)) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic t))) :=
  tendsto_measureReal_Iic_of_tendsto_gaussianReal tendsto_map_gammaMeasure_standardize t

/-- `Φ(0) = 1/2`: the standard Gaussian gives `(−∞, 0]` mass `1/2`, by symmetry and the absence of
atoms. -/
theorem measureReal_gaussianReal_Iic_zero : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hs : (gaussianReal 0 1).real (Ioi 0) = (gaussianReal 0 1).real (Iic 0) := by
    have h := congrArg (fun μ : Measure ℝ => μ.real (Ioi 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
    simp only [neg_zero] at h
    rw [← h, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioi,
      show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp, ← measureReal_def,
      measureReal_congr Iio_ae_eq_Iic]
  have h1 := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := Iic 0)
    measurableSet_Iic
  rw [compl_Iic, hs, probReal_univ] at h1
  linarith

/-- **The simple random walk is nonpositive with asymptotic probability `1/2`**: `P(Sₙ ≤ 0) → 1/2`,
the event being that of `Sₙ/√n ≤ 0`. -/
theorem tendsto_measureReal_rademacher_sum_le_zero :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n =>
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))).map
        fun x => (√n)⁻¹ * ∑ i, x i).real (Iic 0)) atTop (𝓝 (1 / 2)) := by
  rw [← measureReal_gaussianReal_Iic_zero]
  exact tendsto_measureReal_Iic_of_tendsto_gaussianReal tendsto_map_pi_rademacher_sum 0

/-- **The median of the Poisson laws**: `∑_{k ≤ n} e^{−n} nᵏ/k! → 1/2`, the
probability `P(N ≤ n)` for `N ~ Po(n)`, by the Gaussian limit of the Poisson distribution function at
`t = 0` and `Φ(0) = 1/2`. -/
theorem tendsto_sum_poisson_le_self :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), rexp (-n) * (n : ℝ) ^ k / k !) atTop
      (𝓝 (1 / 2)) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ≥0) : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have h := tendsto_measureReal_poissonMeasure_standardize_le hr 0
  rw [measureReal_gaussianReal_Iic_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
  have e : (fun k : ℕ => ((k : ℝ) - ((n : ℝ≥0) : ℝ)) / √((n : ℝ≥0) : ℝ)) ⁻¹' Iic 0 =
      ↑(Finset.range (n + 1)) := by
    ext k
    simp only [mem_preimage, mem_Iic, NNReal.coe_natCast, Finset.coe_range, mem_Iio]
    rw [div_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_le.2 hs)
      · have : (k : ℝ) ≤ n := by linarith
        exact Nat.lt_succ_of_le (by exact_mod_cast this)
    · intro h
      right
      exact ⟨by have : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 h
                linarith, hs.le⟩
  rw [e, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [poissonMeasure_real_singleton]
  simp

/-- **The median of the gamma laws**: `Γ(n, 1)(−∞, n] → 1/2`, `n → ∞` through the integers, by the
Gaussian limit of the gamma distribution function at `t = 0`. -/
theorem tendsto_measureReal_gammaMeasure_Iic_self :
    Tendsto (fun n : ℕ => (gammaMeasure ((n : ℝ) + 1) 1).real (Iic ((n : ℝ) + 1))) atTop
      (𝓝 (1 / 2)) := by
  have h := tendsto_measureReal_gammaMeasure_standardize_le 0
  rw [measureReal_gaussianReal_Iic_zero] at h
  refine h.congr fun n => ?_
  have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic, div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.2 hs)
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hs.le⟩

/-- **The median of the binomial laws**: `Bin(n, p){k ≤ np} → 1/2` for `0 < p < 1`, by the
de Moivre–Laplace theorem for the distribution function at `t = 0`. -/
theorem tendsto_measureReal_binomial_le_mul {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ => (binomial n p).real {k : ℕ | (k : ℝ) ≤ n * p}) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_measureReal_binomial_standardize_le hp0 hp1 0
  rw [measureReal_gaussianReal_Iic_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < √((p : ℝ) * (1 - p)) * √(n : ℝ) :=
    mul_pos (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_pos.2 (by exact_mod_cast hn))
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
  congr 1
  ext k
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.2 hs)
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hs.le⟩

open Finset in
/-- **The fixed points of a random map are asymptotically Poisson**: the proportion of the maps
`Fin n → Fin n` with exactly `k` fixed points, `Bin(n, 1/n){k}`, tends to `e^{−1}/k!` by the law of
rare events. -/
theorem tendsto_card_card_fixedPoints_eq_div (k : ℕ) :
    Tendsto (fun n : ℕ => (#{f : Fin n → Fin n | #{i | f i = i} = k} : ℝ) / n ^ n) atTop
      (𝓝 (rexp (-1) / k !)) := by
  set p : ℕ → unitInterval := fun n => ⟨1 / (n : ℝ), by positivity, by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h⟩
  have hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp [p, this]
  have h := tendsto_binomial_real_singleton hp k
  rw [poissonMeasure_real_singleton] at h
  simp only [NNReal.coe_one, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [binomial_real_singleton, card_card_fixedPoints_eq, Nat.cast_mul, Nat.cast_pow]
  rcases le_or_gt k n with hk | hk
  · rw [Nat.cast_sub hn, Nat.cast_one]
    simp only [p]
    rw [show (n : ℝ) ^ n = n ^ k * n ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
    rw [show (n.choose k : ℝ) * (1 / n) ^ k * ((n - 1) / n) ^ (n - k) * n ^ k * n ^ (n - k) =
        n.choose k * ((1 / n) ^ k * n ^ k) * (((n - 1) / n) ^ (n - k) * n ^ (n - k)) by ring,
      ← mul_pow, ← mul_pow, one_div_mul_cancel hn', div_mul_cancel₀ _ hn', one_pow, mul_one]
  · simp [Nat.choose_eq_zero_of_lt hk]


end ClassicalAnalysis
