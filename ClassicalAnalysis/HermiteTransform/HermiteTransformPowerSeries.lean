/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformMulti
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Everywhere convergent power series and their derivatives

The coefficient formulas behind the generating functions of [BDeSS03, §3]: a real power series
`∑ₙ bₙ tⁿ` in one variable, or `∑_β c_β u^β` in `m` variables, whose coefficients satisfy
`∑ |bₙ| rⁿ < ∞` (`∑ |c_β| r^β < ∞`) for every `r ≥ 0` may be differentiated termwise, and its
derivatives at `0` are `dᵏ/dtᵏ (∑ bₙ tⁿ)|₀ = k! b_k` and `∂^α (∑ c_β u^β)|₀ = α! c_α`.

## Main results

* `hasDerivAt_tsum_mul_pow`, `iteratedDeriv_tsum_mul_pow_zero` — termwise differentiation and the
  Taylor coefficients in one variable;
* `euclideanMonomial` — the monomials `u^β = ∏ⱼ uⱼ^{βⱼ}` on `ℝᵐ`;
* `euclideanPartial_tsum_mul_euclideanMonomial` — `∂/∂uⱼ ∑_β c_β u^β = ∑_β (βⱼ + 1) c_{β + eⱼ} u^β`;
* `euclideanPartialMulti_tsum_mul_euclideanMonomial` — `∂^α ∑_β c_β u^β = ∑_β c^{(α)}_β u^β`, and
  `euclideanPartialMulti_tsum_mul_euclideanMonomial_zero` — its value `α! c_α` at `u = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-! ### One variable -/

/-- The coefficients `(n + 1) b_{n+1}` of the derivative of `∑ₙ bₙ tⁿ`. -/
def powerSeriesDerivCoeff (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n + 1) * b (n + 1)

/-- `(n + 1) rⁿ ≤ (2(r + 1))^{n+1}` for `r ≥ 0`. -/
theorem succ_mul_pow_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((n : ℝ) + 1) * r ^ n ≤ (2 * (r + 1)) ^ (n + 1) := by
  have h1 : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
    have := (Nat.lt_two_pow_self (n := n + 1)).le
    exact_mod_cast this.trans' (by omega)
  have h2 : r ^ n ≤ (r + 1) ^ (n + 1) :=
    (pow_le_pow_left₀ hr (by linarith) n).trans (pow_le_pow_right₀ (by linarith) (by omega))
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- `n rⁿ⁻¹ ≤ (2r)ⁿ` for `r ≥ 1`. -/
theorem nat_mul_pow_pred_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (n : ℝ) * r ^ (n - 1) ≤ (2 * r) ^ n := by
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : r ^ (n - 1) ≤ r ^ n := pow_le_pow_right₀ hr (Nat.sub_le n 1)
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

variable {b : ℕ → ℝ}

/-- The derivative series converges absolutely everywhere with the series. -/
theorem summable_powerSeriesDerivCoeff (hb : ∀ r : ℝ, 0 ≤ r → Summable fun n => |b n| * r ^ n)
    (r : ℝ) (hr : 0 ≤ r) : Summable fun n => |powerSeriesDerivCoeff b n| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).2 (hb (2 * (r + 1)) (by positivity)))
  rw [powerSeriesDerivCoeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  calc ((n : ℝ) + 1) * |b (n + 1)| * r ^ n = |b (n + 1)| * ((n + 1) * r ^ n) := by ring
    _ ≤ |b (n + 1)| * (2 * (r + 1)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (succ_mul_pow_le n hr) (abs_nonneg _)

/-- **Termwise differentiation** of an everywhere absolutely convergent power series:
`d/dt ∑ₙ bₙ tⁿ = ∑ₙ (n + 1) b_{n+1} tⁿ`. -/
theorem hasDerivAt_tsum_mul_pow (hb : ∀ r : ℝ, 0 ≤ r → Summable fun n => |b n| * r ^ n)
    (t : ℝ) :
    HasDerivAt (fun s => ∑' n, b n * s ^ n) (∑' n, powerSeriesDerivCoeff b n * t ^ n) t := by
  set R := |t| + 1
  have hR : 1 ≤ R := by simp only [R]; linarith [abs_nonneg t]
  have hbound : ∀ n (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖b n * (n * y ^ (n - 1))‖ ≤ |b n| * (2 * R) ^ n := fun n y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine le_trans ?_ (nat_mul_pow_pred_le n hR)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy.le _) (by positivity)
  have ht : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; simp only [R]; linarith
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n s => b n * s ^ n)
    (g' := fun n s => b n * (n * s ^ (n - 1))) (hb (2 * R) (by positivity)) Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul (b n))
    hbound ht (Summable.of_norm_bounded (hb |t| (abs_nonneg t)) fun n => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]) ht
  have hs : Summable fun n => b n * (n * t ^ (n - 1)) :=
    Summable.of_norm_bounded (hb (2 * R) (by positivity)) fun n => hbound n t ht
  convert key using 1
  rw [hs.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
    add_tsub_cancel_right, powerSeriesDerivCoeff]
  congr 1
  funext n
  ring

/-- `dᵏ/dtᵏ ∑ₙ bₙ tⁿ = ∑ₙ b^{(k)}ₙ tⁿ` with the iterated derivative coefficients. -/
theorem iteratedDeriv_tsum_mul_pow (k : ℕ) :
    ∀ {b : ℕ → ℝ}, (∀ r : ℝ, 0 ≤ r → Summable fun n => |b n| * r ^ n) →
      iteratedDeriv k (fun s => ∑' n, b n * s ^ n) =
        fun s => ∑' n, (powerSeriesDerivCoeff^[k] b) n * s ^ n := by
  induction k with
  | zero => intro b _; simp
  | succ k ih =>
    intro b hb
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have : deriv (fun s => ∑' n, b n * s ^ n) =
        fun s => ∑' n, powerSeriesDerivCoeff b n * s ^ n :=
      funext fun t => (hasDerivAt_tsum_mul_pow hb t).deriv
    rw [this]
    exact ih (summable_powerSeriesDerivCoeff hb)

/-- `b^{(k)}ₙ = (n + k)!/n! b_{n+k}`. -/
theorem iterate_powerSeriesDerivCoeff_apply (k : ℕ) :
    ∀ (b : ℕ → ℝ) (n : ℕ),
      (powerSeriesDerivCoeff^[k] b) n = ((n + k).descFactorial k : ℝ) * b (n + k) := by
  induction k with
  | zero => intro b n; simp
  | succ k ih =>
    intro b n
    rw [Function.iterate_succ_apply, ih, powerSeriesDerivCoeff,
      show n + (k + 1) = n + k + 1 by omega, Nat.succ_descFactorial_succ]
    push_cast
    ring

/-- A power series at `0`: `∑ₙ cₙ 0ⁿ = c₀`. -/
theorem tsum_mul_zero_pow (c : ℕ → ℝ) : ∑' n, c n * (0 : ℝ) ^ n = c 0 := by
  rw [tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

/-- **The Taylor coefficients** of an everywhere absolutely convergent power series:
`dᵏ/dtᵏ (∑ₙ bₙ tⁿ)|_{t=0} = k! b_k`. -/
theorem iteratedDeriv_tsum_mul_pow_zero
    (hb : ∀ r : ℝ, 0 ≤ r → Summable fun n => |b n| * r ^ n) (k : ℕ) :
    iteratedDeriv k (fun s => ∑' n, b n * s ^ n) 0 = k.factorial * b k := by
  rw [iteratedDeriv_tsum_mul_pow k hb]
  dsimp only
  rw [tsum_mul_zero_pow, iterate_powerSeriesDerivCoeff_apply, zero_add, Nat.descFactorial_self]

/-! ### Several variables -/

section Multi

variable {m : ℕ}

/-- The monomial `u^β = ∏ⱼ uⱼ^{βⱼ}` of a multi-index `β` on `ℝᵐ`. -/
def euclideanMonomial (β : Fin m → ℕ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ j, u j ^ β j

/-- The coefficients `(βⱼ + 1) c_{β + eⱼ}` of `∂/∂uⱼ ∑_β c_β u^β`. -/
def euclideanPowerSeriesShift (j : Fin m) (c : (Fin m → ℕ) → ℝ) (β : Fin m → ℕ) : ℝ :=
  (β j + 1) * c (β + Pi.single j 1)

variable {c : (Fin m → ℕ) → ℝ}

/-- The coefficients of `∂/∂uⱼ` satisfy the same convergence condition. -/
theorem summable_euclideanPowerSeriesShift
    (hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i)
    (j : Fin m) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Summable fun β => |euclideanPowerSeriesShift j c β| * ∏ i, r i ^ β i := by
  classical
  set R : Fin m → ℝ := fun i => 2 * (r i + 1)
  have hR : ∀ i, 0 ≤ R i := fun i => by simp only [R]; linarith [hr i]
  have hrR : ∀ i, r i ≤ R i := fun i => by simp only [R]; linarith [hr i]
  have hs := (hc R hR).comp_injective (add_left_injective (Pi.single j 1 : Fin m → ℕ))
  refine Summable.of_nonneg_of_le
    (fun β => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _))
    (fun β => ?_) hs
  have e2 : ∏ i, R i ^ (β + (Pi.single j 1 : Fin m → ℕ)) i =
      R j ^ (β j + 1) * ∏ i ∈ Finset.univ.erase j, R i ^ (β i + (Pi.single j 1 : Fin m → ℕ) i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp
  simp only [Function.comp_apply, euclideanPowerSeriesShift]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β j + 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), e2]
  have hrest : ∏ i ∈ Finset.univ.erase j, r i ^ β i ≤
      ∏ i ∈ Finset.univ.erase j, R i ^ (β i + (Pi.single j 1 : Fin m → ℕ) i) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hr i) _) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
      exact pow_le_pow_left₀ (hr i) (hrR i) _
  have hj := succ_mul_pow_le (β j) (hr j)
  calc ((β j : ℝ) + 1) * |c (β + Pi.single j 1)| *
        (r j ^ β j * ∏ i ∈ Finset.univ.erase j, r i ^ β i)
      = |c (β + Pi.single j 1)| * ((((β j : ℝ) + 1) * r j ^ β j) *
          ∏ i ∈ Finset.univ.erase j, r i ^ β i) := by ring
    _ ≤ |c (β + Pi.single j 1)| * (R j ^ (β j + 1) *
          ∏ i ∈ Finset.univ.erase j, R i ^ (β i + (Pi.single j 1 : Fin m → ℕ) i)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hj hrest
          (Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _) (pow_nonneg (hR j) _))
          (abs_nonneg _)

/-- `|u^β| = ∏ |uᵢ|^{βᵢ}`. -/
theorem abs_euclideanMonomial (β : Fin m → ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    |euclideanMonomial β u| = ∏ i, |u i| ^ β i := by
  rw [euclideanMonomial, Finset.abs_prod]
  simp only [abs_pow]

/-- The power series `∑_β c_β u^β` converges absolutely at every `u`. -/
theorem summable_mul_euclideanMonomial
    (hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i)
    (u : EuclideanSpace ℝ (Fin m)) : Summable fun β => c β * euclideanMonomial β u :=
  Summable.of_norm_bounded (hc (fun i => |u i|) fun i => abs_nonneg _) fun β => by
    rw [Real.norm_eq_abs, abs_mul, abs_euclideanMonomial]

/-- **Termwise partial differentiation** of an everywhere absolutely convergent power series on
`ℝᵐ`: `∂/∂uⱼ ∑_β c_β u^β = ∑_β (βⱼ + 1) c_{β + eⱼ} u^β`. -/
theorem euclideanPartial_tsum_mul_euclideanMonomial
    (hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i)
    (j : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    euclideanPartial j (fun v => ∑' β, c β * euclideanMonomial β v) u =
      ∑' β, euclideanPowerSeriesShift j c β * euclideanMonomial β u := by
  classical
  set P : (Fin m → ℕ) → ℝ := fun β => ∏ i ∈ Finset.univ.erase j, u i ^ β i
  have hline : ∀ β (t : ℝ), euclideanMonomial β (u + t • EuclideanSpace.single j 1) =
      (u j + t) ^ β j * P β := fun β t => by
    rw [euclideanMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
  have hmono : ∀ β, euclideanMonomial β u = u j ^ β j * P β := fun β => by
    simpa using hline β 0
  set R : Fin m → ℝ := fun i => 2 * (|u i| + 1)
  have hR : ∀ i, 0 ≤ R i := fun i => by simp only [R]; positivity
  have hP : ∀ β, |P β| ≤ ∏ i ∈ Finset.univ.erase j, R i ^ β i := fun β => by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [R]; linarith [abs_nonneg (u i)]) _
  have hbound : ∀ β (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ‖c β * ((β j : ℝ) * (u j + t) ^ (β j - 1) * P β)‖ ≤ |c β| * ∏ i, R i ^ β i := by
    intro β t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.norm_eq_abs, abs_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    have h1 : |u j + t| ≤ |u j| + 1 := (abs_add_le _ _).trans (by linarith)
    have h2 : (β j : ℝ) * |u j + t| ^ (β j - 1) ≤ R j ^ β j :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 _) (by positivity)).trans
        (nat_mul_pow_pred_le (β j) (by linarith [abs_nonneg (u j)]))
    exact mul_le_mul h2 (hP β) (abs_nonneg _) (pow_nonneg (hR j) _)
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun β (t : ℝ) => c β * ((u j + t) ^ β j * P β))
    (g' := fun β t => c β * ((β j : ℝ) * (u j + t) ^ (β j - 1) * P β))
    (hc R hR) Metric.isOpen_ball (convex_ball (0 : ℝ) 1).isPreconnected
    (fun β t _ => by
      have h := (((hasDerivAt_pow (β j) (u j + t)).comp t
        ((hasDerivAt_id t).const_add (u j))).mul_const (P β)).const_mul (c β)
      simp only [Function.comp_def, mul_one] at h
      exact h)
    hbound (y₀ := 0) (by simp)
    (by simpa [← hmono] using summable_mul_euclideanMonomial hc u) (y := 0) (by simp)
  have hf : (fun t : ℝ => ∑' β, c β * euclideanMonomial β (u + t • EuclideanSpace.single j 1)) =
      fun t => ∑' β, c β * ((u j + t) ^ β j * P β) := funext fun t => by simp_rw [hline]
  unfold euclideanPartial lineDeriv
  rw [hf, key.deriv]
  simp only [add_zero]
  -- reindex `β = γ + eⱼ`
  rw [← (add_left_injective (Pi.single j 1 : Fin m → ℕ)).tsum_eq
    (f := fun β => c β * ((β j : ℝ) * u j ^ (β j - 1) * P β))]
  · congr 1
    funext γ
    simp only [euclideanPowerSeriesShift, hmono, Pi.add_apply, Pi.single_eq_same,
      Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, P]
    have : ∏ i ∈ Finset.univ.erase j, u i ^ (γ i + (Pi.single j 1 : Fin m → ℕ) i) =
        ∏ i ∈ Finset.univ.erase j, u i ^ γ i :=
      Finset.prod_congr rfl fun i hi => by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
    rw [this]
    ring
  · intro β hβ
    have hj : β j ≠ 0 := fun h => hβ (by simp [h])
    refine ⟨β - Pi.single j 1, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hij]

/-- `∂ⁿ/∂uⱼⁿ ∑_β c_β u^β = ∑_β c^{(n)}_β u^β`, the coefficients shifted `n` times. -/
theorem iterate_euclideanPartial_tsum_mul_euclideanMonomial (j : Fin m) (n : ℕ) :
    ∀ {c : (Fin m → ℕ) → ℝ},
      (∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i) →
      (euclideanPartial j)^[n] (fun v => ∑' β, c β * euclideanMonomial β v) =
        fun v => ∑' β, ((euclideanPowerSeriesShift j)^[n] c) β * euclideanMonomial β v := by
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : euclideanPartial j (fun v => ∑' β, c β * euclideanMonomial β v) =
        fun v => ∑' β, euclideanPowerSeriesShift j c β * euclideanMonomial β v :=
      funext (euclideanPartial_tsum_mul_euclideanMonomial hc j)
    rw [this]
    exact ih (summable_euclideanPowerSeriesShift hc j)

/-- The shifted coefficients keep the convergence condition. -/
theorem summable_iterate_euclideanPowerSeriesShift (j : Fin m) (n : ℕ) :
    ∀ {c : (Fin m → ℕ) → ℝ},
      (∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i) →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) →
        Summable fun β => |((euclideanPowerSeriesShift j)^[n] c) β| * ∏ i, r i ^ β i := by
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply]
    exact ih (summable_euclideanPowerSeriesShift hc j)

/-- The coefficients of `∂^α ∑_β c_β u^β`. -/
def euclideanPowerSeriesMultiShift (α : Fin m → ℕ) (c : (Fin m → ℕ) → ℝ) :
    (Fin m → ℕ) → ℝ :=
  (List.finRange m).foldr (fun j c => (euclideanPowerSeriesShift j)^[α j] c) c

/-- **Termwise multi-index differentiation** of an everywhere absolutely convergent power
series on `ℝᵐ`: `∂^α ∑_β c_β u^β = ∑_β c^{(α)}_β u^β`. -/
theorem euclideanPartialMulti_tsum_mul_euclideanMonomial (α : Fin m → ℕ)
    (hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i) :
    euclideanPartialMulti α (fun v => ∑' β, c β * euclideanMonomial β v) =
      fun v => ∑' β, euclideanPowerSeriesMultiShift α c β * euclideanMonomial β v := by
  have key : ∀ l : List (Fin m),
      l.foldr (fun j g => (euclideanPartial j)^[α j] g)
          (fun v => ∑' β, c β * euclideanMonomial β v) =
        (fun v => ∑' β, (l.foldr (fun j c => (euclideanPowerSeriesShift j)^[α j] c) c) β *
          euclideanMonomial β v) ∧
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β =>
        |(l.foldr (fun j c => (euclideanPowerSeriesShift j)^[α j] c) c) β| * ∏ i, r i ^ β i := by
    intro l
    induction l with
    | nil => exact ⟨rfl, hc⟩
    | cons j l ih =>
      refine ⟨?_, ?_⟩
      · rw [List.foldr_cons, List.foldr_cons, ih.1]
        exact iterate_euclideanPartial_tsum_mul_euclideanMonomial j (α j) ih.2
      · rw [List.foldr_cons]
        exact summable_iterate_euclideanPowerSeriesShift j (α j) ih.2
  exact (key _).1

@[deprecated (since := "2026-11-18")]
alias euclideanMultiPartial_tsum_mul_euclideanMonomial :=
  euclideanPartialMulti_tsum_mul_euclideanMonomial

/-- `c^{(n eⱼ)}_β = (βⱼ + n)!/βⱼ! c_{β + n eⱼ}`. -/
theorem iterate_euclideanPowerSeriesShift_apply (j : Fin m) (n : ℕ) :
    ∀ (c : (Fin m → ℕ) → ℝ) (β : Fin m → ℕ),
      ((euclideanPowerSeriesShift j)^[n] c) β =
        ((β j + n).descFactorial n : ℝ) * c (Function.update β j (β j + n)) := by
  induction n with
  | zero => intro c β; simp
  | succ n ih =>
    intro c β
    rw [Function.iterate_succ_apply, ih, euclideanPowerSeriesShift]
    have h1 : (Function.update β j (β j + n) + Pi.single j 1) =
        Function.update β j (β j + (n + 1)) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; ring
      · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
    rw [h1, Function.update_self, show β j + (n + 1) = β j + n + 1 by ring,
      Nat.succ_descFactorial_succ]
    push_cast
    ring

/-- The coefficient of `∂^α` along a list of distinct coordinates. -/
theorem foldr_euclideanPowerSeriesShift_apply (α : Fin m → ℕ) (c : (Fin m → ℕ) → ℝ) :
    ∀ l : List (Fin m), l.Nodup → ∀ β : Fin m → ℕ,
      (l.foldr (fun j c => (euclideanPowerSeriesShift j)^[α j] c) c) β =
        (l.map fun i => ((β i + α i).descFactorial (α i) : ℝ)).prod *
          c (fun i => if i ∈ l then β i + α i else β i) := by
  classical
  intro l hl
  induction l with
  | nil => intro β; simp
  | cons j l ih =>
    intro β
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, iterate_euclideanPowerSeriesShift_apply, ih hl.2, List.map_cons,
      List.prod_cons]
    have hmap : (l.map fun i => ((Function.update β j (β j + α j) i + α i).descFactorial
        (α i) : ℝ)) = l.map fun i => ((β i + α i).descFactorial (α i) : ℝ) :=
      List.map_congr_left fun i hi => by
        have hij : i ≠ j := fun h => hl.1 (h ▸ hi)
        rw [Function.update_of_ne hij]
    have harg : (fun i => if i ∈ l then Function.update β j (β j + α j) i + α i
        else Function.update β j (β j + α j) i) =
        fun i => if i ∈ j :: l then β i + α i else β i := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hl.1]
      · simp [hij]
    rw [hmap, harg]
    ring

/-- `∂^α (∑_β c_β u^β)` has the coefficient `c^{(α)}_0 = α! c_α` at `β = 0`. -/
theorem euclideanPowerSeriesMultiShift_zero (α : Fin m → ℕ) (c : (Fin m → ℕ) → ℝ) :
    euclideanPowerSeriesMultiShift α c 0 = (∏ j, ((α j).factorial : ℝ)) * c α := by
  rw [euclideanPowerSeriesMultiShift,
    foldr_euclideanPowerSeriesShift_apply α c _ (List.nodup_finRange m), Fin.prod_univ_def]
  simp only [Pi.zero_apply, zero_add, Nat.descFactorial_self, List.mem_finRange, ite_true]

/-- A power series on `ℝᵐ` at `0`: `∑_β c_β 0^β = c₀`. -/
theorem tsum_mul_euclideanMonomial_zero (c : (Fin m → ℕ) → ℝ) :
    ∑' β, c β * euclideanMonomial β 0 = c 0 := by
  classical
  have h : ∀ β : Fin m → ℕ, euclideanMonomial β 0 = if β = 0 then 1 else 0 := fun β => by
    rw [euclideanMonomial]
    split_ifs with hβ
    · subst hβ; simp
    · obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
        by_contra h; push Not at h; exact hβ (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [h, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq 0 _

/-- **The Taylor coefficients on `ℝᵐ`**: for an everywhere absolutely convergent power series,
`∂^α (∑_β c_β u^β)|_{u=0} = α! c_α`. -/
theorem euclideanPartialMulti_tsum_mul_euclideanMonomial_zero (α : Fin m → ℕ)
    (hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i) :
    euclideanPartialMulti α (fun v => ∑' β, c β * euclideanMonomial β v) 0 =
      (∏ j, ((α j).factorial : ℝ)) * c α := by
  rw [euclideanPartialMulti_tsum_mul_euclideanMonomial α hc]
  dsimp only
  rw [tsum_mul_euclideanMonomial_zero, euclideanPowerSeriesMultiShift_zero]

@[deprecated (since := "2026-11-18")]
alias euclideanMultiPartial_tsum_mul_euclideanMonomial_zero :=
  euclideanPartialMulti_tsum_mul_euclideanMonomial_zero

end Multi

end ClassicalAnalysis
