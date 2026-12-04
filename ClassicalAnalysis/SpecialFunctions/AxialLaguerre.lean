/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The radial pairs of the Clifford–Laguerre polynomials

Clifford-free.  A `ℂ_m`-valued function of axial type `u(r) P⁺ + v(r) P⁻`, `r = |x|`,
`P^± = ½(1 ± iω)`, is the pair `(u, v)` of complex functions of `r > 0`; the Dirac operator acts on
it as

`−∂(u P⁺ + v P⁻) = i(u′ + c(u − v)/r) P⁺ − i(v′ − c(u − v)/r) P⁻`,   `c = (m − 1)/2`

(`Transform/CliffordHeavisideAxial.lean`).  Starting from `(e^{−r} r^α, 0)` (the function
`e^{−|x|} |x|^α P⁺` of [BDeSS04, §3]) or `(0, e^{−r} r^α)` (`e^{−|x|} |x|^α P⁻`), the `k`-th power
of this operator is `e^{−r} r^{α−2k}(A_k(r), B_k(r))` with complex polynomials `A_k`, `B_k` given by

`A_{k+1} = i(−r²A_k + (α − 2k) r A_k + r² A_k′ + c r (A_k − B_k))`,
`B_{k+1} = i(r²B_k − (α − 2k) r B_k − r² B_k′ + c r (A_k − B_k))`

(`laguerreAxialPair`, `laguerreAxialStep`; the derivative step `laguerreAxialU_step`,
`laguerreAxialV_step`).  The Clifford–Laguerre polynomials of [BDeSS04] are these polynomials read in
the vector variable: since `x P⁺ = −ir P⁺` and `x P⁻ = ir P⁻`,
`L^{+,+}_k(x) = A_k(ix)` and `L^{+,−}_k(x) = B_k(−ix)` (`laguerreCliffordPP`, `laguerreCliffordPM`).

## Main results

* `laguerreAxialU_step`, `laguerreAxialV_step` — the derivative step above, for `r > 0`;
* `laguerreCliffordPP_one`, …, `laguerreCliffordPM_three` — `L^{+,±}_k` for `k ≤ 3`, as in
  [BDeSS04, §3];
* `natDegree_laguerreCliffordPP` — `L^{+,+}_k` has degree `2k`; `natDegree_laguerreCliffordPM_odd`,
  `natDegree_laguerreCliffordPM_even` — `L^{+,−}_k` has degree `2k − 1` for odd `k` and `2k − 2` for
  even `k ≥ 2`, `m ≠ 1`;
* `laguerreAxialPair_swap` — the pairs from `(0, 1)` are the swapped complex conjugates of those from
  `(1, 0)`: `L^{−,+}_k = conj L^{+,−}_k`, `L^{−,−}_k = conj L^{+,+}_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Filter Topology

namespace ClassicalAnalysis

/-- One step of the recurrence of the radial pairs, with exponent `β` (`β = α − 2k` at step `k`):
`(A, B) ↦ (i(−r²A + βrA + r²A′ + c r(A − B)), i(r²B − βrB − r²B′ + c r(A − B)))`,
`c = (m − 1)/2`. -/
def laguerreAxialStep (m : ℕ) (β : ℝ) (p : ℂ[X] × ℂ[X]) : ℂ[X] × ℂ[X] :=
  (C I * (-(X ^ 2 * p.1) + C (β : ℂ) * X * p.1 + X ^ 2 * derivative p.1 +
      C (((m : ℂ) - 1) / 2) * X * (p.1 - p.2)),
    C I * (X ^ 2 * p.2 - C (β : ℂ) * X * p.2 - X ^ 2 * derivative p.2 +
      C (((m : ℂ) - 1) / 2) * X * (p.1 - p.2)))

/-- **The radial pairs** `(A_k, B_k)` from the initial pair `p₀`, by `laguerreAxialStep` with
exponent `α − 2k` at step `k`. -/
def laguerreAxialPair (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) : ℕ → ℂ[X] × ℂ[X]
  | 0 => p₀
  | k + 1 => laguerreAxialStep m (α - 2 * k) (laguerreAxialPair m α p₀ k)

/-- The first component `e^{−r} r^{α−2k} A_k(r)`. -/
def laguerreAxialU (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) (r : ℝ) : ℂ :=
  ((Real.exp (-r) * r ^ (α - 2 * k) : ℝ) : ℂ) * (laguerreAxialPair m α p₀ k).1.eval (r : ℂ)

/-- The second component `e^{−r} r^{α−2k} B_k(r)`. -/
def laguerreAxialV (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) (r : ℝ) : ℂ :=
  ((Real.exp (-r) * r ^ (α - 2 * k) : ℝ) : ℂ) * (laguerreAxialPair m α p₀ k).2.eval (r : ℂ)

theorem laguerreAxialPair_zero (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) :
    laguerreAxialPair m α p₀ 0 = p₀ := rfl

theorem laguerreAxialPair_succ (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) :
    laguerreAxialPair m α p₀ (k + 1) = laguerreAxialStep m (α - 2 * k) (laguerreAxialPair m α p₀ k) :=
  rfl

theorem hasDerivAt_eval_ofReal (q : ℂ[X]) (r : ℝ) :
    HasDerivAt (fun t : ℝ => q.eval (t : ℂ)) ((derivative q).eval (r : ℂ)) r := by
  simpa using (Polynomial.hasDerivAt q (r : ℂ)).comp_ofReal

/-- The derivative of `e^{−r} r^γ q(r)`, `r > 0`: `e^{−r} r^{γ−1}(γ q − r q + r q′)`. -/
theorem hasDerivAt_exp_mul_rpow_mul_eval (γ : ℝ) (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => ((Real.exp (-t) * t ^ γ : ℝ) : ℂ) * q.eval (t : ℂ))
      (((Real.exp (-r) * r ^ (γ - 1) : ℝ) : ℂ) *
        ((γ : ℂ) * q.eval (r : ℂ) - r * q.eval (r : ℂ) + r * (derivative q).eval (r : ℂ))) r := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t) * t ^ γ)
      (-Real.exp (-r) * r ^ γ + Real.exp (-r) * (γ * r ^ (γ - 1))) r := by
    have := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).mul (Real.hasDerivAt_rpow_const
      (p := γ) (Or.inl hr.ne'))
    convert this using 1
    · funext t; simp [Function.comp_def]
    · simp only [Function.comp_apply]; ring
  have h2 := hasDerivAt_eval_ofReal q r
  have h3 := (h1.ofReal_comp).mul h2
  convert h3 using 1
  have hrr : r ^ γ = r ^ (γ - 1) * r := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  rw [hrr]
  push_cast
  ring

/-- **The derivative step of the first component**: for `r > 0`,
`i(U_k′(r) + c(U_k(r) − V_k(r))/r) = U_{k+1}(r)`, `c = (m − 1)/2`. -/
theorem laguerreAxialU_step (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    I * (deriv (laguerreAxialU m α p₀ k) r +
        (((m : ℂ) - 1) / 2) * (laguerreAxialU m α p₀ k r - laguerreAxialV m α p₀ k r) / r) =
      laguerreAxialU m α p₀ (k + 1) r := by
  have hd := hasDerivAt_exp_mul_rpow_mul_eval (α - 2 * k) (laguerreAxialPair m α p₀ k).1 hr
  have hfun : laguerreAxialU m α p₀ k = fun t : ℝ => ((Real.exp (-t) * t ^ (α - 2 * k) : ℝ) : ℂ) *
      (laguerreAxialPair m α p₀ k).1.eval (t : ℂ) := rfl
  rw [hfun, hd.deriv]
  simp only [laguerreAxialU, laguerreAxialV, laguerreAxialPair_succ, laguerreAxialStep, eval_mul,
    eval_add, eval_sub, eval_neg, eval_pow, eval_X, eval_C]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : r ^ (α - 2 * k - 1) = r ^ (α - 2 * ((k + 1 : ℕ) : ℝ)) * r := by
    rw [← Real.rpow_add_one hr.ne']; push_cast; ring_nf
  have e2 : r ^ (α - 2 * k) = r ^ (α - 2 * ((k + 1 : ℕ) : ℝ)) * r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; push_cast; ring_nf
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- **The derivative step of the second component**: for `r > 0`,
`−i(V_k′(r) − c(U_k(r) − V_k(r))/r) = V_{k+1}(r)`, `c = (m − 1)/2`. -/
theorem laguerreAxialV_step (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    -I * (deriv (laguerreAxialV m α p₀ k) r -
        (((m : ℂ) - 1) / 2) * (laguerreAxialU m α p₀ k r - laguerreAxialV m α p₀ k r) / r) =
      laguerreAxialV m α p₀ (k + 1) r := by
  have hd := hasDerivAt_exp_mul_rpow_mul_eval (α - 2 * k) (laguerreAxialPair m α p₀ k).2 hr
  have hfun : laguerreAxialV m α p₀ k = fun t : ℝ => ((Real.exp (-t) * t ^ (α - 2 * k) : ℝ) : ℂ) *
      (laguerreAxialPair m α p₀ k).2.eval (t : ℂ) := rfl
  rw [hfun, hd.deriv]
  simp only [laguerreAxialU, laguerreAxialV, laguerreAxialPair_succ, laguerreAxialStep, eval_mul,
    eval_add, eval_sub, eval_pow, eval_X, eval_C]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : r ^ (α - 2 * k - 1) = r ^ (α - 2 * ((k + 1 : ℕ) : ℝ)) * r := by
    rw [← Real.rpow_add_one hr.ne']; push_cast; ring_nf
  have e2 : r ^ (α - 2 * k) = r ^ (α - 2 * ((k + 1 : ℕ) : ℝ)) * r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; push_cast; ring_nf
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-! ## The Clifford–Laguerre polynomials in the vector variable -/

/-- **`L^{+,+}_{k,m,α}`** [BDeSS04, §3]: the `P⁺`-polynomial of `e^{−|x|}|x|^α P⁺`,
`L^{+,+}_k(x) = A_k(ix)`. -/
def laguerreCliffordPP (m : ℕ) (α : ℝ) (k : ℕ) : ℂ[X] :=
  (laguerreAxialPair m α (1, 0) k).1.comp (C I * X)

/-- **`L^{+,−}_{k,m,α}`** [BDeSS04, §3]: the `P⁻`-polynomial of `e^{−|x|}|x|^α P⁺`,
`L^{+,−}_k(x) = B_k(−ix)`. -/
def laguerreCliffordPM (m : ℕ) (α : ℝ) (k : ℕ) : ℂ[X] :=
  (laguerreAxialPair m α (1, 0) k).2.comp (C (-I) * X)

/-- **`L^{−,+}_{k,m,α}`** [BDeSS04, §3]: the `P⁺`-polynomial of `e^{−|x|}|x|^α P⁻`. -/
def laguerreCliffordMP (m : ℕ) (α : ℝ) (k : ℕ) : ℂ[X] :=
  (laguerreAxialPair m α (0, 1) k).1.comp (C I * X)

/-- **`L^{−,−}_{k,m,α}`** [BDeSS04, §3]: the `P⁻`-polynomial of `e^{−|x|}|x|^α P⁻`. -/
def laguerreCliffordMM (m : ℕ) (α : ℝ) (k : ℕ) : ℂ[X] :=
  (laguerreAxialPair m α (0, 1) k).2.comp (C (-I) * X)

theorem eval_laguerreCliffordPP (m : ℕ) (α : ℝ) (k : ℕ) (z : ℂ) :
    (laguerreCliffordPP m α k).eval z = (laguerreAxialPair m α (1, 0) k).1.eval (I * z) := by
  simp [laguerreCliffordPP, eval_comp]

theorem eval_laguerreCliffordPM (m : ℕ) (α : ℝ) (k : ℕ) (z : ℂ) :
    (laguerreCliffordPM m α k).eval z = (laguerreAxialPair m α (1, 0) k).2.eval (-I * z) := by
  simp [laguerreCliffordPM, eval_comp]

theorem eval_laguerreCliffordMP (m : ℕ) (α : ℝ) (k : ℕ) (z : ℂ) :
    (laguerreCliffordMP m α k).eval z = (laguerreAxialPair m α (0, 1) k).1.eval (I * z) := by
  simp [laguerreCliffordMP, eval_comp]

theorem eval_laguerreCliffordMM (m : ℕ) (α : ℝ) (k : ℕ) (z : ℂ) :
    (laguerreCliffordMM m α k).eval z = (laguerreAxialPair m α (0, 1) k).2.eval (-I * z) := by
  simp [laguerreCliffordMM, eval_comp]

/-- Powers of `i` up to the twelfth, for normalizing. -/
theorem I_pow_reduce :
    I ^ 2 = -1 ∧ I ^ 3 = -I ∧ I ^ 4 = 1 ∧ I ^ 5 = I ∧ I ^ 6 = -1 ∧ I ^ 7 = -I ∧ I ^ 8 = 1 ∧
      I ^ 9 = I ∧ I ^ 10 = -1 ∧ I ^ 11 = -I ∧ I ^ 12 = 1 := by
  refine ⟨I_sq, ?_, I_pow_four, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [show ∀ n : ℕ, I ^ n = I ^ (n % 4) * (I ^ 4) ^ (n / 4) from fun n => by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]]
      norm_num [I_pow_four, pow_succ, I_mul_I]

/-- The initial pair `(1, 0)`: `L^{+,+}_0 = 1`, `L^{+,−}_0 = 0` [BDeSS04, §3]. -/
theorem laguerreCliffordPP_zero (m : ℕ) (α : ℝ) : laguerreCliffordPP m α 0 = 1 := by
  simp [laguerreCliffordPP, laguerreAxialPair_zero]

theorem laguerreCliffordPM_zero (m : ℕ) (α : ℝ) : laguerreCliffordPM m α 0 = 0 := by
  simp [laguerreCliffordPM, laguerreAxialPair_zero]

/-- **`L^{+,+}_1`** [BDeSS04, §3]: `i x² + ((1 − m)/2 − α) x`. -/
theorem laguerreCliffordPP_one (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 1 = C I * X ^ 2 + C (((1 - m) / 2 - α : ℂ)) * X := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPP]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`L^{+,−}_1`** [BDeSS04, §3]: `((m − 1)/2) x`. -/
theorem laguerreCliffordPM_one (m : ℕ) (α : ℝ) :
    laguerreCliffordPM m α 1 = C (((m - 1) / 2 : ℂ)) * X := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPM]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`L^{+,+}_2`** [BDeSS04, §3]: `−x⁴ + i(−2α − m + 1)x³ + (α(α − 2) + 1/2 − m/2 + mα)x²`. -/
theorem laguerreCliffordPP_two (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 2 = -X ^ 4 + C ((I * (-2 * α - m + 1) : ℂ)) * X ^ 3 +
      C ((α * (α - 2) + 1 / 2 - m / 2 + m * α : ℂ)) * X ^ 2 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPP]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`L^{+,−}_2`** [BDeSS04, §3]: `((m − 1)/2) x²`. -/
theorem laguerreCliffordPM_two (m : ℕ) (α : ℝ) :
    laguerreCliffordPM m α 2 = C (((m - 1) / 2 : ℂ)) * X ^ 2 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPM]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`L^{+,+}_3`** [BDeSS04, §3], as printed. -/
theorem laguerreCliffordPP_three (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 3 = -C I * X ^ 6 + C ((3 * α + 3 * (m / 2) - 3 / 2 : ℂ)) * X ^ 5 +
      C ((I * (α * (α - 2) + 3 * m * α - 5 / 2 * m + 2 + 2 * α ^ 2 - 4 * α + m ^ 2 / 2) : ℂ)) * X ^ 4 +
      C ((-α * (α - 2) * (α - 4) - 3 / 2 * m * α ^ 2 + 4 * m * α + 5 / 2 * α - 2 * m + 3 / 2 -
        3 / 2 * α ^ 2 - m ^ 2 * α / 2 + m ^ 2 / 2 : ℂ)) * X ^ 3 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPP]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`L^{+,−}_3`** [BDeSS04, §3], as printed. -/
theorem laguerreCliffordPM_three (m : ℕ) (α : ℝ) :
    laguerreCliffordPM m α 3 = C (((1 - m) / 2 : ℂ)) * X ^ 5 +
      C ((I * (-(3 / 2) * m + 1 - α + m * α + m ^ 2 / 2) : ℂ)) * X ^ 4 +
      C ((-2 * m * α + 2 * m + 3 / 2 * α - α ^ 2 / 2 - 3 / 2 + m * α ^ 2 / 2 + m ^ 2 * α / 2 -
        m ^ 2 / 2 : ℂ)) * X ^ 3 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_laguerreCliffordPM]
  simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

theorem eval_map_conj (p : ℂ[X]) (z : ℂ) :
    (p.map (starRingEnd ℂ)).eval z = starRingEnd ℂ (p.eval (starRingEnd ℂ z)) := by
  rw [eval_map, eval₂_eq_sum_range, eval_eq_sum_range, map_sum]
  simp [map_mul, map_pow]

/-! ## The pairs of `e^{−|x|}|x|^α P⁻` -/

/-- The step commutes with the swapped complex conjugation `(A, B) ↦ (B̄, Ā)`. -/
theorem laguerreAxialStep_swap (m : ℕ) (β : ℝ) (p : ℂ[X] × ℂ[X]) :
    laguerreAxialStep m β (p.2.map (starRingEnd ℂ), p.1.map (starRingEnd ℂ)) =
      ((laguerreAxialStep m β p).2.map (starRingEnd ℂ), (laguerreAxialStep m β p).1.map (starRingEnd ℂ)) := by
  have hc : (starRingEnd ℂ) (((m : ℂ) - 1) / 2) = ((m : ℂ) - 1) / 2 := by
    rw [map_div₀, map_sub, map_natCast, map_one, map_ofNat]
  simp only [laguerreAxialStep, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, conj_I, conj_ofReal,
    hc, Polynomial.derivative_map, Prod.mk.injEq]
  constructor <;> simp only [map_neg] <;> ring

/-- **The pairs of `P⁻` are the swapped conjugates of those of `P⁺`**: `(A⁻_k, B⁻_k) = (B̄_k, Ā_k)`. -/
theorem laguerreAxialPair_swap (m : ℕ) (α : ℝ) (k : ℕ) :
    laguerreAxialPair m α (0, 1) k =
      ((laguerreAxialPair m α (1, 0) k).2.map (starRingEnd ℂ),
        (laguerreAxialPair m α (1, 0) k).1.map (starRingEnd ℂ)) := by
  induction k with
  | zero => simp [laguerreAxialPair_zero]
  | succ k ih => rw [laguerreAxialPair_succ, laguerreAxialPair_succ, ih, laguerreAxialStep_swap]

/-- **`L^{−,+}_k` is the complex conjugate of `L^{+,−}_k`** [BDeSS04, §3]. -/
theorem laguerreCliffordMP_eq_map (m : ℕ) (α : ℝ) (k : ℕ) :
    laguerreCliffordMP m α k = (laguerreCliffordPM m α k).map (starRingEnd ℂ) := by
  rw [laguerreCliffordMP, laguerreCliffordPM, laguerreAxialPair_swap, Polynomial.map_comp]
  simp

/-- **`L^{−,−}_k` is the complex conjugate of `L^{+,+}_k`** [BDeSS04, §3]. -/
theorem laguerreCliffordMM_eq_map (m : ℕ) (α : ℝ) (k : ℕ) :
    laguerreCliffordMM m α k = (laguerreCliffordPP m α k).map (starRingEnd ℂ) := by
  rw [laguerreCliffordMM, laguerreCliffordPP, laguerreAxialPair_swap, Polynomial.map_comp]
  simp

/-! ## Coefficients and degrees -/

theorem coeff_laguerreAxialStep_fst (m : ℕ) (β : ℝ) (p : ℂ[X] × ℂ[X]) (n : ℕ) :
    (laguerreAxialStep m β p).1.coeff (n + 2) =
      I * (-p.1.coeff n + ((β : ℂ) + (n + 1) + ((m : ℂ) - 1) / 2) * p.1.coeff (n + 1) -
        ((m : ℂ) - 1) / 2 * p.2.coeff (n + 1)) := by
  simp only [laguerreAxialStep, coeff_C_mul, coeff_add, coeff_neg, coeff_sub, coeff_X_pow_mul',
    mul_assoc, coeff_X_mul, coeff_derivative]
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
  ring

theorem coeff_laguerreAxialStep_snd (m : ℕ) (β : ℝ) (p : ℂ[X] × ℂ[X]) (n : ℕ) :
    (laguerreAxialStep m β p).2.coeff (n + 2) =
      I * (p.2.coeff n - ((β : ℂ) + (n + 1) + ((m : ℂ) - 1) / 2) * p.2.coeff (n + 1) +
        ((m : ℂ) - 1) / 2 * p.1.coeff (n + 1)) := by
  simp only [laguerreAxialStep, coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow_mul',
    mul_assoc, coeff_X_mul, coeff_derivative]
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
  ring

/-- The degree bounds and the leading coefficient of the pairs of `P⁺`: `A_k` has degree `≤ 2k` with
`[A_k]_{2k} = (−i)ᵏ`, and `B_k` has degree `< 2k`. -/
theorem laguerreAxialPair_coeff_top (m : ℕ) (α : ℝ) (k : ℕ) :
    (∀ n, 2 * k < n → (laguerreAxialPair m α (1, 0) k).1.coeff n = 0) ∧
      (laguerreAxialPair m α (1, 0) k).1.coeff (2 * k) = (-I) ^ k ∧
      ∀ n, 2 * k ≤ n → (laguerreAxialPair m α (1, 0) k).2.coeff n = 0 := by
  induction k with
  | zero =>
    refine ⟨fun n hn => ?_, by simp [laguerreAxialPair_zero], fun n _ => by simp [laguerreAxialPair_zero]⟩
    simp only [laguerreAxialPair_zero, coeff_one, ite_eq_right_iff]
    omega
  | succ k ih =>
    obtain ⟨hA, hAt, hB⟩ := ih
    refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [laguerreAxialPair_succ, coeff_laguerreAxialStep_fst, hA n (by omega), hA (n + 1) (by omega),
        hB (n + 1) (by omega)]
      ring
    · rw [laguerreAxialPair_succ, show 2 * (k + 1) = 2 * k + 2 by ring, coeff_laguerreAxialStep_fst,
        hAt, hA (2 * k + 1) (by omega), hB (2 * k + 1) (by omega), pow_succ]
      ring
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [laguerreAxialPair_succ, coeff_laguerreAxialStep_snd, hA (n + 1) (by omega), hB n (by omega),
        hB (n + 1) (by omega)]
      ring

/-- The two coefficients below the top of the pairs of `P⁺`, by parity of the index:
for `k = 2j + 1`, `[A_k]_{4j+1} = i(2j + 1)(−1)ʲ a`, `[B_k]_{4j+1} = i c (−1)ʲ`,
`[B_k]_{4j} = i j (−1)^{j+1} 2c(a − 1/2)`; for `k = 2j + 2`, `[A_k]_{4j+3} = (2j + 2)(−1)ʲ a`,
`[B_k]_{4j+3} = 0`, `[B_k]_{4j+2} = (j + 1)(−1)^{j+1} c`; `c = (m − 1)/2`, `a = α + c`. -/
theorem laguerreAxialPair_coeff_sub (m : ℕ) (α : ℝ) (j : ℕ) :
    ((laguerreAxialPair m α (1, 0) (2 * j + 1)).1.coeff (4 * j + 1) =
        I * (2 * j + 1) * (-1) ^ j * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
      (laguerreAxialPair m α (1, 0) (2 * j + 1)).2.coeff (4 * j + 1) = I * (((m : ℂ) - 1) / 2) * (-1) ^ j ∧
      (laguerreAxialPair m α (1, 0) (2 * j + 1)).2.coeff (4 * j) =
        I * j * (-1) ^ (j + 1) * 2 * (((m : ℂ) - 1) / 2) * ((α : ℂ) + ((m : ℂ) - 1) / 2 - 1 / 2)) ∧
    ((laguerreAxialPair m α (1, 0) (2 * j + 2)).1.coeff (4 * j + 3) =
        (2 * j + 2) * (-1) ^ j * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
      (laguerreAxialPair m α (1, 0) (2 * j + 2)).2.coeff (4 * j + 3) = 0 ∧
      (laguerreAxialPair m α (1, 0) (2 * j + 2)).2.coeff (4 * j + 2) =
        (j + 1) * (-1) ^ (j + 1) * (((m : ℂ) - 1) / 2)) := by
  have hI : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  have hev : ∀ j : ℕ, (-I) ^ (2 * j) = (-1) ^ j := fun j => by rw [pow_mul, hI]
  -- the odd block from the even block below it
  have odd_zero :
      ((laguerreAxialPair m α (1, 0) (2 * 0 + 1)).1.coeff (4 * 0 + 1) =
          I * (2 * (0 : ℕ) + 1) * (-1) ^ 0 * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
        (laguerreAxialPair m α (1, 0) (2 * 0 + 1)).2.coeff (4 * 0 + 1) = I * (((m : ℂ) - 1) / 2) * (-1) ^ 0 ∧
        (laguerreAxialPair m α (1, 0) (2 * 0 + 1)).2.coeff (4 * 0) =
          I * (0 : ℕ) * (-1) ^ (0 + 1) * 2 * (((m : ℂ) - 1) / 2) * ((α : ℂ) + ((m : ℂ) - 1) / 2 - 1 / 2)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [laguerreAxialPair_succ, laguerreAxialPair_zero, laguerreAxialStep, coeff_X]
  have odd_succ : ∀ i : ℕ,
      (laguerreAxialPair m α (1, 0) (2 * i + 2)).1.coeff (4 * i + 3) =
          (2 * i + 2) * (-1) ^ i * ((α : ℂ) + ((m : ℂ) - 1) / 2) →
        (laguerreAxialPair m α (1, 0) (2 * i + 2)).2.coeff (4 * i + 3) = 0 →
        (laguerreAxialPair m α (1, 0) (2 * i + 2)).2.coeff (4 * i + 2) =
          (i + 1) * (-1) ^ (i + 1) * (((m : ℂ) - 1) / 2) →
        ((laguerreAxialPair m α (1, 0) (2 * (i + 1) + 1)).1.coeff (4 * (i + 1) + 1) =
            I * (2 * ((i + 1 : ℕ) : ℂ) + 1) * (-1) ^ (i + 1) * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
          (laguerreAxialPair m α (1, 0) (2 * (i + 1) + 1)).2.coeff (4 * (i + 1) + 1) =
            I * (((m : ℂ) - 1) / 2) * (-1) ^ (i + 1) ∧
          (laguerreAxialPair m α (1, 0) (2 * (i + 1) + 1)).2.coeff (4 * (i + 1)) =
            I * ((i + 1 : ℕ) : ℂ) * (-1) ^ (i + 1 + 1) * 2 * (((m : ℂ) - 1) / 2) *
              ((α : ℂ) + ((m : ℂ) - 1) / 2 - 1 / 2)) := by
    intro i h1 h2 h3
    obtain ⟨hA, hAt, hB⟩ := laguerreAxialPair_coeff_top m α (2 * i + 2)
    rw [show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by ring]
    refine ⟨?_, ?_, ?_⟩
    · rw [laguerreAxialPair_succ, show 4 * (i + 1) + 1 = (4 * i + 3) + 2 by ring,
        coeff_laguerreAxialStep_fst, show 4 * i + 3 + 1 = 2 * (2 * i + 2) by ring, hAt, h1,
        hB _ le_rfl, show 2 * i + 2 = 2 * (i + 1) by ring, hev]
      push_cast; ring
    · rw [laguerreAxialPair_succ, show 4 * (i + 1) + 1 = (4 * i + 3) + 2 by ring,
        coeff_laguerreAxialStep_snd, show 4 * i + 3 + 1 = 2 * (2 * i + 2) by ring, hAt, h2,
        hB _ le_rfl, show 2 * i + 2 = 2 * (i + 1) by ring, hev]
      push_cast; ring
    · rw [laguerreAxialPair_succ, show 4 * (i + 1) = (4 * i + 2) + 2 by ring,
        coeff_laguerreAxialStep_snd, show 4 * i + 2 + 1 = 4 * i + 3 by ring, h1, h2, h3]
      push_cast; ring
  -- the even block from the odd block below it
  have even_of : ∀ j : ℕ,
      ((laguerreAxialPair m α (1, 0) (2 * j + 1)).1.coeff (4 * j + 1) =
          I * (2 * j + 1) * (-1) ^ j * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
        (laguerreAxialPair m α (1, 0) (2 * j + 1)).2.coeff (4 * j + 1) = I * (((m : ℂ) - 1) / 2) * (-1) ^ j ∧
        (laguerreAxialPair m α (1, 0) (2 * j + 1)).2.coeff (4 * j) =
          I * j * (-1) ^ (j + 1) * 2 * (((m : ℂ) - 1) / 2) * ((α : ℂ) + ((m : ℂ) - 1) / 2 - 1 / 2)) →
      ((laguerreAxialPair m α (1, 0) (2 * j + 2)).1.coeff (4 * j + 3) =
          (2 * j + 2) * (-1) ^ j * ((α : ℂ) + ((m : ℂ) - 1) / 2) ∧
        (laguerreAxialPair m α (1, 0) (2 * j + 2)).2.coeff (4 * j + 3) = 0 ∧
        (laguerreAxialPair m α (1, 0) (2 * j + 2)).2.coeff (4 * j + 2) =
          (j + 1) * (-1) ^ (j + 1) * (((m : ℂ) - 1) / 2)) := by
    rintro j ⟨h1, h2, h3⟩
    obtain ⟨hA, hAt, hB⟩ := laguerreAxialPair_coeff_top m α (2 * j + 1)
    have hodd : (-I) ^ (2 * j + 1) = (-1) ^ j * -I := by rw [pow_succ, hev]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, laguerreAxialPair_succ,
        show 4 * j + 3 = (4 * j + 1) + 2 by ring, coeff_laguerreAxialStep_fst,
        show 4 * j + 1 + 1 = 2 * (2 * j + 1) by ring, hAt, h1, hB _ le_rfl, hodd]
      push_cast; ring_nf; simp only [I_sq]; ring_nf
    · rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, laguerreAxialPair_succ,
        show 4 * j + 3 = (4 * j + 1) + 2 by ring, coeff_laguerreAxialStep_snd,
        show 4 * j + 1 + 1 = 2 * (2 * j + 1) by ring, hAt, h2, hB _ le_rfl, hodd]
      ring_nf
    · rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, laguerreAxialPair_succ,
        show 4 * j + 2 = (4 * j) + 2 by ring, coeff_laguerreAxialStep_snd, h1, h2, h3]
      push_cast; ring_nf; simp only [I_sq]; ring_nf
  induction j with
  | zero => exact ⟨by simpa using odd_zero, even_of 0 (by simpa using odd_zero)⟩
  | succ j ih =>
    obtain ⟨-, e1, e2, e3⟩ := ih
    have h := odd_succ j e1 e2 e3
    exact ⟨h, even_of (j + 1) (by simpa using h)⟩

theorem natDegree_C_I_mul_X : (C I * X : ℂ[X]).natDegree = 1 := natDegree_C_mul_X I I_ne_zero

theorem natDegree_C_neg_I_mul_X : (C (-I) * X : ℂ[X]).natDegree = 1 :=
  natDegree_C_mul_X (-I) (neg_ne_zero.2 I_ne_zero)

/-- **`L^{+,+}_{k,m,α}` is a polynomial of degree `2k`** [BDeSS04, §3]. -/
theorem natDegree_laguerreCliffordPP (m : ℕ) (α : ℝ) (k : ℕ) :
    (laguerreCliffordPP m α k).natDegree = 2 * k := by
  obtain ⟨hA, hAt, -⟩ := laguerreAxialPair_coeff_top m α k
  rw [laguerreCliffordPP, natDegree_comp, natDegree_C_I_mul_X, mul_one]
  refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_le_iff_coeff_eq_zero).2 fun n hn => ?_) ?_
  · exact hA n (by exact_mod_cast hn)
  · rw [hAt]; exact pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)

/-- **`L^{+,−}_{k,m,α}` has degree `2k − 1` for odd `k`** [BDeSS04, §3], `m ≠ 1`. -/
theorem natDegree_laguerreCliffordPM_odd {m : ℕ} (hm : m ≠ 1) (α : ℝ) (j : ℕ) :
    (laguerreCliffordPM m α (2 * j + 1)).natDegree = 2 * (2 * j + 1) - 1 := by
  obtain ⟨-, -, hB⟩ := laguerreAxialPair_coeff_top m α (2 * j + 1)
  obtain ⟨⟨-, h2, -⟩, -⟩ := laguerreAxialPair_coeff_sub m α j
  have hc : ((m : ℂ) - 1) / 2 ≠ 0 := by
    rw [div_ne_zero_iff, sub_ne_zero]; exact ⟨by exact_mod_cast hm, two_ne_zero⟩
  rw [laguerreCliffordPM, natDegree_comp, natDegree_C_neg_I_mul_X, mul_one,
    show 2 * (2 * j + 1) - 1 = 4 * j + 1 by omega]
  refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_le_iff_coeff_eq_zero).2 fun n hn => ?_) ?_
  · exact hB n (by have : 4 * j + 1 < n := by exact_mod_cast hn
                   omega)
  · rw [h2]; exact mul_ne_zero (mul_ne_zero I_ne_zero hc) (pow_ne_zero _ (by norm_num))

/-- **`L^{+,−}_{k,m,α}` has degree `2k − 2` for even `k ≥ 2`** [BDeSS04, §3], `m ≠ 1`. -/
theorem natDegree_laguerreCliffordPM_even {m : ℕ} (hm : m ≠ 1) (α : ℝ) (j : ℕ) :
    (laguerreCliffordPM m α (2 * j + 2)).natDegree = 2 * (2 * j + 2) - 2 := by
  obtain ⟨-, -, hB⟩ := laguerreAxialPair_coeff_top m α (2 * j + 2)
  obtain ⟨-, -, h2, h3⟩ := laguerreAxialPair_coeff_sub m α j
  have hc : ((m : ℂ) - 1) / 2 ≠ 0 := by
    rw [div_ne_zero_iff, sub_ne_zero]; exact ⟨by exact_mod_cast hm, two_ne_zero⟩
  rw [laguerreCliffordPM, natDegree_comp, natDegree_C_neg_I_mul_X, mul_one,
    show 2 * (2 * j + 2) - 2 = 4 * j + 2 by omega]
  refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_le_iff_coeff_eq_zero).2 fun n hn => ?_) ?_
  · have hn' : 4 * j + 2 < n := by exact_mod_cast hn
    rcases (show n = 4 * j + 3 ∨ 4 * j + 4 ≤ n by omega) with rfl | h
    · exact h2
    · exact hB n (by omega)
  · rw [h3]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) hc
    exact_mod_cast Nat.succ_ne_zero j

/-! ## Radial moments -/

/-- `e^{−r} r^γ q(r)` for a complex polynomial `q`. -/
def expRpowPoly (γ : ℝ) (q : ℂ[X]) (r : ℝ) : ℂ := ((Real.exp (-r) * r ^ γ : ℝ) : ℂ) * q.eval (r : ℂ)

theorem laguerreAxialU_eq (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) :
    laguerreAxialU m α p₀ k = expRpowPoly (α - 2 * k) (laguerreAxialPair m α p₀ k).1 := rfl

theorem laguerreAxialV_eq (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) :
    laguerreAxialV m α p₀ k = expRpowPoly (α - 2 * k) (laguerreAxialPair m α p₀ k).2 := rfl

theorem pow_mul_expRpowPoly (N : ℕ) (γ : ℝ) (q : ℂ[X]) (r : ℝ) :
    (r : ℂ) ^ N * expRpowPoly γ q r = expRpowPoly γ (X ^ N * q) r := by
  simp only [expRpowPoly, eval_mul, eval_pow, eval_X]; ring

/-- `r^N e^{−r} r^γ q(r) = e^{−r} r^{γ+N} q(r)` for `r > 0`. -/
theorem pow_mul_expRpowPoly_eq_shift (N : ℕ) (γ : ℝ) (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ N * expRpowPoly γ q r = expRpowPoly (γ + N) q r := by
  simp only [expRpowPoly, Real.rpow_add hr, Real.rpow_natCast]; push_cast; ring

theorem expRpowPoly_eq_sum (γ : ℝ) (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    expRpowPoly γ q r = ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j * ((Real.exp (-r) * r ^ (γ + j) : ℝ) : ℂ) := by
  rw [expRpowPoly, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_add hr, Real.rpow_natCast]; push_cast; ring

theorem integrableOn_expRpowPoly {γ : ℝ} (hγ : -1 < γ) (q : ℂ[X]) :
    IntegrableOn (expRpowPoly γ q) (Ioi 0) := by
  have hsum : IntegrableOn (fun r : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j * ((Real.exp (-r) * r ^ (γ + j) : ℝ) : ℂ)) (Ioi 0) := by
    refine integrable_finsetSum _ fun j _ => Integrable.const_mul ?_ _
    have h := Real.GammaIntegral_convergent (s := γ + j + 1)
      (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
    rw [show γ + j + 1 - 1 = γ + j by ring] at h
    exact h.ofReal
  exact hsum.congr_fun (fun r hr => (expRpowPoly_eq_sum γ q hr).symm) measurableSet_Ioi

theorem continuousOn_expRpowPoly (γ : ℝ) (q : ℂ[X]) : ContinuousOn (expRpowPoly γ q) (Ioi 0) := by
  intro r hr
  have hr : 0 < r := hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold expRpowPoly
  refine ContinuousAt.mul ?_ (((Polynomial.continuous q).comp Complex.continuous_ofReal).continuousAt)
  exact Complex.continuous_ofReal.continuousAt.comp
    ((Real.continuous_exp.comp continuous_neg).continuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')))

theorem tendsto_expRpowPoly_atTop (γ : ℝ) (q : ℂ[X]) : Tendsto (expRpowPoly γ q) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j * ((Real.exp (-r) * r ^ (γ + j) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * ((0 : ℝ) : ℂ) by simp]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ (Complex.continuous_ofReal.tendsto 0 |>.comp ?_)
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (γ + j) 1 one_pos
    simpa [mul_comm] using this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr using (expRpowPoly_eq_sum γ q hr).symm

theorem tendsto_expRpowPoly_zero {γ : ℝ} (hγ : 0 < γ) (q : ℂ[X]) :
    Tendsto (expRpowPoly γ q) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ => ((Real.exp (-r) * r ^ γ : ℝ) : ℂ) * q.eval (r : ℂ)) 0 := by
    refine ContinuousAt.mul ?_ (((Polynomial.continuous q).comp Complex.continuous_ofReal).continuousAt)
    exact Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_exp.comp continuous_neg).continuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inr hγ.le)))
  have h0 : Tendsto (fun r : ℝ => ((Real.exp (-r) * r ^ γ : ℝ) : ℂ) * q.eval (r : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hc.tendsto
  exact h0.mono_left nhdsWithin_le_nhds

/-- The derivative of `e^{−r} r^γ q(r)` is `e^{−r} r^{γ−1}(γ q − r q + r q′)(r)`. -/
theorem hasDerivAt_expRpowPoly (γ : ℝ) (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expRpowPoly γ q) (expRpowPoly (γ - 1) (C (γ : ℂ) * q - X * q + X * derivative q) r) r := by
  have h := hasDerivAt_exp_mul_rpow_mul_eval γ q hr
  convert h using 1
  · rfl
  · simp only [expRpowPoly, eval_add, eval_sub, eval_mul, eval_C, eval_X]

/-- **Integration by parts against `r^N`**: for `N ≥ 1` and `N + γ > 0`,
`∫₀^∞ r^N (e^{−r} r^γ q)′ dr = −N ∫₀^∞ r^{N−1} e^{−r} r^γ q dr`. -/
theorem integral_pow_mul_deriv_expRpowPoly {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < N + γ) (q : ℂ[X]) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ N * deriv (expRpowPoly γ q) r =
      -(N : ℂ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (N - 1) * expRpowPoly γ q r := by
  set q' := C (γ : ℂ) * q - X * q + X * derivative q
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), deriv (expRpowPoly γ q) r = expRpowPoly (γ - 1) q' r :=
    fun r hr => (hasDerivAt_expRpowPoly γ q hr).deriv
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => (r : ℂ) ^ N) ((N : ℂ) * (x : ℂ) ^ (N - 1)) x :=
    fun x _ => by simpa using ((hasDerivAt_id (x : ℂ)).pow N).comp_ofReal
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (expRpowPoly γ q) (deriv (expRpowPoly γ q) x) x :=
    fun x hx => (hasDerivAt_expRpowPoly γ q hx).differentiableAt.hasDerivAt
  have hint1 : IntegrableOn ((fun r : ℝ => (r : ℂ) ^ N) * deriv (expRpowPoly γ q)) (Ioi 0) := by
    refine (integrableOn_expRpowPoly (γ := γ - 1 + N) (by linarith) q').congr_fun (fun r hr => ?_)
      measurableSet_Ioi
    rw [Pi.mul_apply, hderiv r hr, pow_mul_expRpowPoly_eq_shift N _ _ hr]
  have hint2 : IntegrableOn ((fun x : ℝ => (N : ℂ) * (x : ℂ) ^ (N - 1)) * expRpowPoly γ q) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_expRpowPoly (γ := γ + (N - 1 : ℕ)) ?_ q).const_mul (N : ℂ))
      (fun r hr => ?_) measurableSet_Ioi
    · have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
      rw [this]; linarith
    · rw [Pi.mul_apply, mul_assoc, pow_mul_expRpowPoly_eq_shift _ _ _ hr]
  have hzero : Tendsto ((fun r : ℝ => (r : ℂ) ^ N) * expRpowPoly γ q) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_expRpowPoly_zero (γ := γ + N) (by linarith) q).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Pi.mul_apply, pow_mul_expRpowPoly_eq_shift _ _ _ hr]
  have hinf : Tendsto ((fun r : ℝ => (r : ℂ) ^ N) * expRpowPoly γ q) atTop (𝓝 0) := by
    refine (tendsto_expRpowPoly_atTop γ (X ^ N * q)).congr' ?_
    filter_upwards with r
    rw [Pi.mul_apply, pow_mul_expRpowPoly]
  rw [integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint1 hint2 hzero hinf, sub_zero, zero_sub,
    ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  ring

/-- **The radial moment** `M_t(u, v) = ∫₀^∞ r^{m−1}((−ir)ᵗ u(r) + (ir)ᵗ v(r)) dr`: the integral of
`xᵗ (u P⁺ + v P⁻)` over `ℝᵐ` is `(A_m/2) M_t(u, v)`. -/
def laguerreAxialMoment (m t : ℕ) (u v : ℝ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (m - 1) * ((-I * r) ^ t * u r + (I * r) ^ t * v r)

theorem integrableOn_pow_mul_laguerreAxialU (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k N : ℕ)
    (h : -1 < (N : ℝ) + (α - 2 * k)) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ N * laguerreAxialU m α p₀ k r) (Ioi 0) :=
  (integrableOn_expRpowPoly (γ := α - 2 * k + N) (by linarith) _).congr_fun
    (fun r hr => (pow_mul_expRpowPoly_eq_shift N _ _ hr).symm) measurableSet_Ioi

theorem integrableOn_pow_mul_laguerreAxialV (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k N : ℕ)
    (h : -1 < (N : ℝ) + (α - 2 * k)) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ N * laguerreAxialV m α p₀ k r) (Ioi 0) :=
  (integrableOn_expRpowPoly (γ := α - 2 * k + N) (by linarith) _).congr_fun
    (fun r hr => (pow_mul_expRpowPoly_eq_shift N _ _ hr).symm) measurableSet_Ioi

theorem integrableOn_pow_mul_deriv_expRpowPoly (N : ℕ) {γ : ℝ} (h : 0 < (N : ℝ) + γ) (q : ℂ[X]) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ N * deriv (expRpowPoly γ q) r) (Ioi 0) :=
  (integrableOn_expRpowPoly (γ := γ - 1 + N) (by linarith) _).congr_fun
    (fun r hr => by rw [(hasDerivAt_expRpowPoly γ q hr).deriv, pow_mul_expRpowPoly_eq_shift N _ _ hr])
    measurableSet_Ioi

/-- **One step of the moments**: with `N = m − 1 + T ≥ 1`, `N + α − 2k > 0`, `c = (m − 1)/2` and
`X_U = ∫ r^{N−1} U_k`, `X_V = ∫ r^{N−1} V_k`,
`M_T(U_{k+1}, V_{k+1}) = N(−i(−i)ᵀ X_U + i·iᵀ X_V) + c i((−i)ᵀ + iᵀ)(X_U − X_V)`. -/
theorem laguerreAxialMoment_step (m : ℕ) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k T : ℕ) (hN : 1 ≤ m - 1 + T)
    (h : 0 < ((m - 1 + T : ℕ) : ℝ) + (α - 2 * k)) :
    laguerreAxialMoment m T (laguerreAxialU m α p₀ (k + 1)) (laguerreAxialV m α p₀ (k + 1)) =
      ((m - 1 + T : ℕ) : ℂ) * (-I * (-I) ^ T * (∫ r in Ioi (0 : ℝ),
          (r : ℂ) ^ (m - 1 + T - 1) * laguerreAxialU m α p₀ k r) +
        I * I ^ T * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (m - 1 + T - 1) * laguerreAxialV m α p₀ k r) +
      ((m : ℂ) - 1) / 2 * I * ((-I) ^ T + I ^ T) *
        ((∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (m - 1 + T - 1) * laguerreAxialU m α p₀ k r) -
          ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (m - 1 + T - 1) * laguerreAxialV m α p₀ k r) := by
  set N := m - 1 + T with hNdef
  set U := laguerreAxialU m α p₀ k
  set V := laguerreAxialV m α p₀ k
  have hpt : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ^ (m - 1) * ((-I * r) ^ T * laguerreAxialU m α p₀ (k + 1) r +
      (I * r) ^ T * laguerreAxialV m α p₀ (k + 1) r) =
      I * (-I) ^ T * ((r : ℂ) ^ N * deriv U r) - I * I ^ T * ((r : ℂ) ^ N * deriv V r) +
        ((m : ℂ) - 1) / 2 * I * ((-I) ^ T + I ^ T) * ((r : ℂ) ^ (N - 1) * U r - (r : ℂ) ^ (N - 1) * V r) := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    rw [← laguerreAxialU_step m α p₀ k hr, ← laguerreAxialV_step m α p₀ k hr]
    have hN1 : (r : ℂ) ^ N = (r : ℂ) ^ (N - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    have hN2 : (r : ℂ) ^ (m - 1) * (r : ℂ) ^ T = (r : ℂ) ^ (N - 1) * r := by
      rw [← hN1, hNdef, pow_add]
    rw [mul_pow, mul_pow, hN1]
    have e : ∀ X Y : ℂ, (r : ℂ) ^ (m - 1) * ((-I) ^ T * (r : ℂ) ^ T * X + I ^ T * (r : ℂ) ^ T * Y) =
        ((r : ℂ) ^ (m - 1) * (r : ℂ) ^ T) * ((-I) ^ T * X + I ^ T * Y) := fun X Y => by ring
    rw [e, hN2]
    field_simp
    ring
  have hNe : (0 : ℝ) < (N : ℝ) + (α - 2 * k) := h
  have iU' := integrableOn_pow_mul_deriv_expRpowPoly N hNe (laguerreAxialPair m α p₀ k).1
  have iV' := integrableOn_pow_mul_deriv_expRpowPoly N hNe (laguerreAxialPair m α p₀ k).2
  have hN1r : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
  have iU := integrableOn_pow_mul_laguerreAxialU m α p₀ k (N - 1) (by rw [hN1r]; linarith)
  have iV := integrableOn_pow_mul_laguerreAxialV m α p₀ k (N - 1) (by rw [hN1r]; linarith)
  rw [laguerreAxialMoment, setIntegral_congr_fun measurableSet_Ioi hpt, integral_add, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub iU iV]
  · simp only [U, V, laguerreAxialU_eq, laguerreAxialV_eq]
    rw [integral_pow_mul_deriv_expRpowPoly hN hNe, integral_pow_mul_deriv_expRpowPoly hN hNe]
    ring
  · exact iU'.const_mul _
  · exact iV'.const_mul _
  · exact (iU'.const_mul _).sub (iV'.const_mul _)
  · exact (iU.sub iV).const_mul _

/-- **The moments of the pairs**: for `m ≥ 2`, `T ≥ 1` and `m + T + α − 2k > 1`,
`M_T(U_{k+1}, V_{k+1}) = κ_T M_{T−1}(U_k, V_k)`, `κ_T = −(m − 1 + T) + ((m − 1)/2)(1 + (−1)ᵀ)`. -/
theorem laguerreAxialMoment_succ (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k t : ℕ)
    (h : 0 < ((m - 1 + (t + 1) : ℕ) : ℝ) + (α - 2 * k)) :
    laguerreAxialMoment m (t + 1) (laguerreAxialU m α p₀ (k + 1)) (laguerreAxialV m α p₀ (k + 1)) =
      (-((m : ℂ) - 1 + (t + 1)) + ((m : ℂ) - 1) / 2 * (1 + (-1) ^ (t + 1))) *
        laguerreAxialMoment m t (laguerreAxialU m α p₀ k) (laguerreAxialV m α p₀ k) := by
  rw [laguerreAxialMoment_step m α p₀ k (t + 1) (by omega) h]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ^ (m - 1) * ((-I * r) ^ t * laguerreAxialU m α p₀ k r +
      (I * r) ^ t * laguerreAxialV m α p₀ k r) =
      (-I) ^ t * ((r : ℂ) ^ (m - 1 + (t + 1) - 1) * laguerreAxialU m α p₀ k r) +
        I ^ t * ((r : ℂ) ^ (m - 1 + (t + 1) - 1) * laguerreAxialV m α p₀ k r) := by
    intro r _
    rw [show m - 1 + (t + 1) - 1 = (m - 1) + t by omega, pow_add, mul_pow, mul_pow]
    ring
  have hN1r : ((m - 1 + (t + 1) - 1 : ℕ) : ℝ) = ((m - 1 + (t + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have iU := integrableOn_pow_mul_laguerreAxialU m α p₀ k (m - 1 + (t + 1) - 1) (by rw [hN1r]; linarith)
  have iV := integrableOn_pow_mul_laguerreAxialV m α p₀ k (m - 1 + (t + 1) - 1) (by rw [hN1r]; linarith)
  rw [laguerreAxialMoment, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (iU.const_mul _) (iV.const_mul _), integral_const_mul, integral_const_mul]
  have hcast : ((m - 1 + (t + 1) : ℕ) : ℂ) = (m : ℂ) - 1 + (t + 1) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have he : (-1 : ℂ) ^ (t * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  ring_nf
  simp only [I_pow_reduce, he]
  ring_nf

/-- **The zeroth moment of a step vanishes**: for `m ≥ 2` and `m − 1 + α − 2k > 0`,
`M_0(U_{k+1}, V_{k+1}) = 0`. -/
theorem laguerreAxialMoment_zero_succ (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ)
    (h : 0 < ((m - 1 + 0 : ℕ) : ℝ) + (α - 2 * k)) :
    laguerreAxialMoment m 0 (laguerreAxialU m α p₀ (k + 1)) (laguerreAxialV m α p₀ (k + 1)) = 0 := by
  rw [laguerreAxialMoment_step m α p₀ k 0 (by omega) h]
  have hcast : ((m - 1 + 0 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    rw [Nat.add_zero, Nat.cast_sub (by omega)]; simp
  rw [hcast]
  ring

/-- **The moments below the order vanish**: for `m ≥ 2`, `k ≥ 1`, `t < k` and `α − 2k > −m`,
`M_t(U_k, V_k) = 0` for the pairs of any initial pair. -/
theorem laguerreAxialMoment_eq_zero (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) :
    ∀ t k : ℕ, t < k → -(m : ℝ) < α - 2 * k →
      laguerreAxialMoment m t (laguerreAxialU m α p₀ k) (laguerreAxialV m α p₀ k) = 0 := by
  intro t
  induction t with
  | zero =>
    intro k hk hα
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine laguerreAxialMoment_zero_succ m hm α p₀ k ?_
    rw [Nat.add_zero, Nat.cast_sub (by omega)]; push_cast at hα ⊢; linarith
  | succ t ih =>
    intro k hk hα
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [laguerreAxialMoment_succ m hm α p₀ k t, ih k (by omega), mul_zero]
    · push_cast at hα ⊢; linarith
    · rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast at hα ⊢; linarith

end ClassicalAnalysis
