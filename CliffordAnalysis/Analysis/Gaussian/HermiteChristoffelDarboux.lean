/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeck


/-!
# The Christoffel–Darboux formula, Turán's inequality and the zeros of the Hermite polynomials

For the Hermite polynomials `Heₙ`, orthogonal for `γ` with `‖Heₙ‖² = n!`, from the recurrence
`Heₙ₊₂ = x Heₙ₊₁ − (n + 1) Heₙ` (`aeval_hermite_succ_succ`):

* `sub_mul_sum_aeval_hermite` — **the Christoffel–Darboux formula**
  `(x − y) ∑_{k ≤ n} Heₖ(x) Heₖ(y)/k! = (Heₙ₊₁(x) Heₙ(y) − Heₙ(x) Heₙ₊₁(y))/n!`;
* `aeval_hermite_sq_sub_mul` — its confluent form, the Turán identity
  `Heₙ₊₁² − Heₙ Heₙ₊₂ = n! ∑_{k ≤ n} Heₖ²/k!`;
* `factorial_le_aeval_hermite_sq_sub_mul` — **Turán's inequality** `Heₙ₊₁² − Heₙ Heₙ₊₂ ≥ n! > 0`;
* `aeval_hermite_ne_zero_or`, `aeval_derivative_hermite_ne_zero` — consecutive Hermite polynomials
  have no common zero, so the real zeros of `Heₙ` are simple;
* `sum_aeval_hermite_sq_eq`, `mul_aeval_hermite_pos_of_root` — the confluent Christoffel–Darboux
  formula `∑_{k ≤ n} Heₖ²/k! = (Heₙ₊₁′ Heₙ − Heₙ′ Heₙ₊₁)/n!`, so `Heₙ₊₁′(z) Heₙ(z) > 0` at every zero
  `z` of `Heₙ₊₁`;
* `integral_aeval_hermite_mul_eval`, `integral_aeval_hermite_mul_eval_eq_zero` — `∫ Heₖ f dγ =
  ∫ f⁽ᵏ⁾ dγ` for polynomials `f`, so `Heₙ` is orthogonal to the polynomials of degree `< n`;
* `card_roots_hermiteReal`, `nodup_roots_hermiteReal`, `splits_hermiteReal` — **`Heₙ` has `n`
  distinct real zeros**: fewer sign changes would give a polynomial `q` of degree `< n` with `Heₙ q`
  of constant sign;
* `exists_root_hermite_between` — **the interlacing of the zeros**: between consecutive zeros
  `a < b` of `Heₙ₊₁` lies a zero of `Heₙ`, `Heₙ₊₁′` and so `Heₙ` having opposite signs at `a`, `b`;
* `aeval_neg_hermite`, `aeval_hermite_neg_eq_zero_iff`, `sum_roots_hermiteReal` — `Heₙ(−x) =
  (−1)ⁿ Heₙ(x)`, so the zeros are symmetric about `0` and sum to `0`.
* `abs_le_of_aeval_hermite_eq_zero`, `abs_lt_two_mul_sqrt_of_aeval_hermite_eq_zero` — **the zeros
  of `Heₙ₊₂` satisfy `|z| ≤ √(n + 1) + √n`**, so those of `Heₙ` lie in `(−2√n, 2√n)`: with
  `wₖ = Heₖ(z)/√k!`, `z wₖ = √(k + 1) wₖ₊₁ + √k wₖ₋₁` and `wₙ = 0`, evaluated at a largest `|wₖ|`.
* `sum_sq_roots_hermiteReal`, `exists_root_hermiteReal_le_sq` — **`∑ z² = n(n − 1)`** over the
  zeros of `Heₙ`, by Vieta's formulas, so some zero has `|z| ≥ √(n − 1)`.
* `eval_derivative_prod_X_sub_C`, `sum_inv_sub_roots_hermiteReal` — **Stieltjes' relation**
  `∑_{w ≠ z} 1/(z − w) = z/2` at every zero `z` of `Heₙ`, from Hermite's equation.
* `eval_derivative_derivative_prod_X_sub_C`, `sq_sub_mul_derivative_hermite_pos` — **Laguerre's
  inequality** `Heₙ′² − Heₙ Heₙ″ > 0` on `ℝ`, `n ≥ 1`, equal to `Heₙ² ∑_z 1/(x − z)²` off the zeros.
* `aeval_hermite_eq_prod_roots`, `prod_roots_hermite`, `abs_prod_roots_derivative_hermite` —
  **the discriminant** `∏_z |Heₙ′(z)| = ∏_{k ≤ n} kᵏ`, from the resultant recursion
  `∏_{Heₙ₊₂(z) = 0} Heₙ₊₁(z) = (−(n + 1))ⁿ⁺¹ ∏_{Heₙ₊₁(z) = 0} Heₙ(z)`.
* `aeval_hermite_pos_of_forall_root_lt`, `exists_root_hermite_succ_gt` — **the largest zero of `Heₙ`
  increases strictly with `n`**: above every zero of `Heₙ` lies a zero of `Heₙ₊₁`.
Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace CliffordAnalysis

/-- The three-term recurrence `Heₖ₊₂(x) = x Heₖ₊₁(x) − (k + 1) Heₖ(x)`, evaluated. -/
theorem aeval_hermite_succ_succ (k : ℕ) (x : ℝ) :
    aeval x (hermite (k + 2)) = x * aeval x (hermite (k + 1)) - (k + 1) * aeval x (hermite k) := by
  rw [hermite_succ_succ]
  simp only [map_sub, map_mul, aeval_X, map_natCast]
  push_cast; ring

/-- **The Christoffel–Darboux formula** for the Hermite polynomials: for `n ≥ 0`,
`(x − y) ∑_{k ≤ n} Heₖ(x) Heₖ(y)/k! = (Heₙ₊₁(x) Heₙ(y) − Heₙ(x) Heₙ₊₁(y))/n!`. -/
theorem sub_mul_sum_aeval_hermite (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (n + 1), aeval x (hermite k) * aeval y (hermite k) / k.factorial =
      (aeval x (hermite (n + 1)) * aeval y (hermite n) -
        aeval x (hermite n) * aeval y (hermite (n + 1))) / n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, aeval_hermite_succ_succ, aeval_hermite_succ_succ,
      Nat.factorial_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp
    ring

/-- **The Turán identity**: `Heₙ₊₁(x)² − Heₙ(x) Heₙ₊₂(x) = n! ∑_{k ≤ n} Heₖ(x)²/k!`. -/
theorem aeval_hermite_sq_sub_mul (n : ℕ) (x : ℝ) :
    aeval x (hermite (n + 1)) ^ 2 - aeval x (hermite n) * aeval x (hermite (n + 2)) =
      n.factorial * ∑ k ∈ Finset.range (n + 1), aeval x (hermite k) ^ 2 / k.factorial := by
  induction n with
  | zero =>
    rw [aeval_hermite_succ_succ]
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.factorial_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have e : ((n + 1) * n.factorial : ℕ) * ∑ k ∈ Finset.range (n + 1),
        aeval x (hermite k) ^ 2 / k.factorial = (n + 1) * (aeval x (hermite (n + 1)) ^ 2 -
          aeval x (hermite n) * aeval x (hermite (n + 2))) := by
      rw [ih]; push_cast; ring
    rw [e, aeval_hermite_succ_succ (n + 1), aeval_hermite_succ_succ n]
    push_cast
    field_simp
    ring

/-- **Turán's inequality** for the Hermite polynomials: `Heₙ₊₁(x)² − Heₙ(x) Heₙ₊₂(x) ≥ n! > 0`. -/
theorem factorial_le_aeval_hermite_sq_sub_mul (n : ℕ) (x : ℝ) :
    (n.factorial : ℝ) ≤ aeval x (hermite (n + 1)) ^ 2 - aeval x (hermite n) * aeval x (hermite (n + 2)) := by
  rw [aeval_hermite_sq_sub_mul]
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), aeval x (hermite k) ^ 2 / k.factorial := by
    rw [Finset.sum_range_succ']
    simp only [hermite_zero, map_one, one_pow, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ k ∈ Finset.range n, aeval x (hermite (k + 1)) ^ 2 / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    simpa using this
  nlinarith

/-- **Consecutive Hermite polynomials have no common zero**. -/
theorem aeval_hermite_ne_zero_or (n : ℕ) (x : ℝ) :
    aeval x (hermite n) ≠ 0 ∨ aeval x (hermite (n + 1)) ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have h1 := factorial_le_aeval_hermite_sq_sub_mul n x
  rw [h.1, h.2] at h1
  norm_num at h1
  exact n.factorial_ne_zero h1

/-- **The confluent Christoffel–Darboux formula**:
`∑_{k ≤ n} Heₖ(x)²/k! = (Heₙ₊₁′(x) Heₙ(x) − Heₙ′(x) Heₙ₊₁(x))/n!`. -/
theorem sum_aeval_hermite_sq_eq (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), aeval x (hermite k) ^ 2 / k.factorial =
      (aeval x (derivative (hermite (n + 1))) * aeval x (hermite n) -
        aeval x (derivative (hermite n)) * aeval x (hermite (n + 1))) / n.factorial := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [derivative_hermite_succ, map_mul, map_natCast]
  rcases n with _ | n
  · simp
  · rw [derivative_hermite_succ, map_mul, map_natCast, Finset.sum_range_succ,
      eq_div_iff hn, add_mul, Nat.factorial_succ]
    have h := aeval_hermite_sq_sub_mul n x
    have hn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have e : (∑ k ∈ Finset.range (n + 1), aeval x (hermite k) ^ 2 / k.factorial) =
        (aeval x (hermite (n + 1)) ^ 2 - aeval x (hermite n) * aeval x (hermite (n + 2))) /
          n.factorial := by rw [h]; field_simp
    rw [e]
    push_cast
    field_simp
    ring

/-- **At a zero `z` of `Heₙ₊₁`, `Heₙ₊₁′(z) Heₙ(z) > 0`**: so `Heₙ` alternates in sign along the
zeros of `Heₙ₊₁`, where `Heₙ₊₁′` does — the interlacing of the zeros. -/
theorem mul_aeval_hermite_pos_of_root {n : ℕ} {z : ℝ} (h : aeval z (hermite (n + 1)) = 0) :
    0 < aeval z (derivative (hermite (n + 1))) * aeval z (hermite n) := by
  have e := sum_aeval_hermite_sq_eq n z
  rw [h, mul_zero, sub_zero] at e
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), aeval z (hermite k) ^ 2 / k.factorial := by
    rw [Finset.sum_range_succ']
    simp only [hermite_zero, map_one, one_pow, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ k ∈ Finset.range n, aeval z (hermite (k + 1)) ^ 2 / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  rw [e, le_div_iff₀ hn] at h1
  nlinarith

/-! ## The zeros of `Heₙ` -/

section Zeros

open MeasureTheory ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- `∫ Heₖ f dγ = ∫ f⁽ᵏ⁾ dγ` for real polynomials `f`, by `k` integrations by parts. -/
theorem integral_aeval_hermite_mul_eval (k : ℕ) (f : ℝ[X]) :
    ∫ x, aeval x (hermite k) * f.eval x ∂γ = ∫ x, (derivative^[k] f).eval x ∂γ := by
  induction k generalizing f with
  | zero => simp [hermite_zero]
  | succ k ih =>
    have h := integral_aeval_hermite_mul_deriv (f := fun x => f.eval x)
      (f' := fun x => (derivative f).eval x) (fun x => Polynomial.hasDerivAt f x)
      (memLp_eval_gaussianReal f) (memLp_eval_gaussianReal _) k
    rw [← h, ih, Function.iterate_succ_apply]

/-- **`Heₙ` is orthogonal to the polynomials of lower degree**: `∫ Heₙ f dγ = 0` for
`deg f < n`. -/
theorem integral_aeval_hermite_mul_eval_eq_zero {n : ℕ} {f : ℝ[X]} (hf : f.natDegree < n) :
    ∫ x, aeval x (hermite n) * f.eval x ∂γ = 0 := by
  rw [integral_aeval_hermite_mul_eval, iterate_derivative_eq_zero hf]
  simp

/-- **The real zeros of `Heₙ₊₁` are simple**: `Heₙ₊₁(x) = 0` forces `Heₙ₊₁′(x) = (n + 1) Heₙ(x) ≠ 0`. -/
theorem aeval_derivative_hermite_ne_zero {n : ℕ} {x : ℝ} (h : aeval x (hermite (n + 1)) = 0) :
    aeval x (derivative (hermite (n + 1))) ≠ 0 := by
  rw [derivative_hermite_succ, map_mul, map_natCast]
  refine mul_ne_zero (by exact_mod_cast n.succ_ne_zero) ?_
  exact (aeval_hermite_ne_zero_or n x).resolve_right (not_not.2 h)

/-- `Heₙ` as a real polynomial. -/
def hermiteReal (n : ℕ) : ℝ[X] := (hermite n).map (algebraMap ℤ ℝ)

theorem eval_hermiteReal (n : ℕ) (x : ℝ) : (hermiteReal n).eval x = aeval x (hermite n) := by
  rw [hermiteReal, eval_map, aeval_def]

theorem natDegree_hermiteReal (n : ℕ) : (hermiteReal n).natDegree = n := by
  rw [hermiteReal, (hermite_monic n).natDegree_map, natDegree_hermite]

theorem hermiteReal_ne_zero (n : ℕ) : hermiteReal n ≠ 0 :=
  ((hermite_monic n).map (algebraMap ℤ ℝ)).ne_zero

/-- A real polynomial without real zeros has constant sign. -/
theorem forall_pos_or_forall_neg {r : ℝ[X]} (h : ∀ x, r.eval x ≠ 0) :
    (∀ x, 0 < r.eval x) ∨ ∀ x, r.eval x < 0 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (not_forall.1 hc.1) (not_forall.1 hc.2)
  have ha' : r.eval a < 0 := lt_of_le_of_ne (not_lt.1 ha) (h a)
  have hb' : 0 < r.eval b := lt_of_le_of_ne (not_lt.1 hb) (h b).symm
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (r.continuous.continuousOn (s := Set.uIcc a b))
    (Set.mem_uIcc.2 (Or.inl ⟨ha'.le, hb'.le⟩))
  exact h c hc

/-- `∫ u v² dγ > 0` for a real polynomial `u > 0` and a nonzero polynomial `v`. -/
theorem integral_eval_mul_sq_pos {u v : ℝ[X]} (hu : ∀ x, 0 < u.eval x) (hv : v ≠ 0) :
    0 < ∫ x, u.eval x * v.eval x ^ 2 ∂γ := by
  have hint : Integrable (fun x => u.eval x * v.eval x ^ 2) γ := by
    have := integrable_eval_gaussianReal (u * v ^ 2)
    simpa using this
  rw [integral_pos_iff_support_of_nonneg (fun x => by have := hu x; positivity) hint]
  have hs : {x | v.eval x ≠ 0} ⊆ Function.support (fun x => u.eval x * v.eval x ^ 2) := by
    intro x hx
    simp only [Function.mem_support]
    exact mul_ne_zero (hu x).ne' (pow_ne_zero 2 hx)
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  have hfin : ({x | v.eval x = 0} : Set ℝ).Finite := by
    have := (v.roots.toFinset.finite_toSet)
    refine this.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp [Multiset.mem_toFinset, mem_roots hv, IsRoot, hx]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h0 : γ {x | v.eval x = 0} = 0 := hfin.measure_zero γ
  have : {x | v.eval x ≠ 0} = {x | v.eval x = 0}ᶜ := by ext; simp
  rw [this, measure_compl (hfin.measurableSet) (measure_ne_top _ _), h0, measure_univ]
  simp

/-- **`Heₙ` has `n` real zeros**, counted with multiplicity: were there fewer, their product `q`,
of degree `< n`, would be orthogonal to `Heₙ`, yet `Heₙ q = r q²` with `r` of constant sign. -/
theorem card_roots_hermiteReal (n : ℕ) : (hermiteReal n).roots.card = n := by
  classical
  set p := hermiteReal n
  have hp := hermiteReal_ne_zero n
  refine le_antisymm ((card_roots' p).trans (natDegree_hermiteReal n).le) ?_
  by_contra hlt
  rw [not_le] at hlt
  set q := (p.roots.map fun a => X - C a).prod
  obtain ⟨r, hr⟩ := prod_multiset_X_sub_C_dvd p
  have hq0 : q ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hp hr
  have hrr : ∀ x, r.eval x ≠ 0 := by
    intro z hz
    have hqr : q * r ≠ 0 := by rw [← hr]; exact hp
    have hm := rootMultiplicity_mul (x := z) hqr
    rw [← hr] at hm
    have h1 : rootMultiplicity z q = p.roots.count z := by
      rw [← count_roots, roots_multiset_prod_X_sub_C]
    have h2 : 0 < rootMultiplicity z r := (rootMultiplicity_pos hr0).2 hz
    have h3 : p.roots.count z = rootMultiplicity z p := count_roots p
    omega
  have hdeg : q.natDegree < n := by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hlt
  have horth := integral_aeval_hermite_mul_eval_eq_zero hdeg
  have e : ∀ x, aeval x (hermite n) * q.eval x = r.eval x * q.eval x ^ 2 := fun x => by
    rw [← eval_hermiteReal]
    change p.eval x * q.eval x = _
    rw [hr, eval_mul]; ring
  simp_rw [e] at horth
  rcases forall_pos_or_forall_neg hrr with hpos | hneg
  · exact (integral_eval_mul_sq_pos hpos hq0).ne' horth
  · have h := integral_eval_mul_sq_pos (u := -r) (fun x => by rw [eval_neg]; linarith [hneg x]) hq0
    simp only [eval_neg, neg_mul, integral_neg] at h
    linarith

/-- **The zeros of `Heₙ` are real and simple**: `Heₙ` has `n` distinct real zeros. -/
theorem nodup_roots_hermiteReal (n : ℕ) : (hermiteReal n).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [count_roots]
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (hermiteReal_ne_zero n)] at h
  obtain ⟨h1, h2⟩ := h
  rcases n with _ | n
  · simp [hermiteReal, IsRoot] at h1
  · rw [IsRoot, eval_hermiteReal] at h1
    have h3 := aeval_derivative_hermite_ne_zero h1
    rw [IsRoot, hermiteReal, derivative_map, eval_map, ← aeval_def] at h2
    exact h3 h2

/-- `Heₙ` splits over `ℝ`. -/
theorem splits_hermiteReal (n : ℕ) : (hermiteReal n).Splits :=
  splits_iff_card_roots.2 (by rw [card_roots_hermiteReal, natDegree_hermiteReal])

end Zeros

/-! ## The interlacing of the zeros -/

section Interlacing

open Filter Topology Set

/-- If `p(a) = 0` and `p > 0` on `(a, b)`, then `p′(a) ≥ 0`. -/
theorem derivative_nonneg_of_pos_right {p : ℝ[X]} {a b : ℝ} (hab : a < b) (ha : p.eval a = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < p.eval x) : 0 ≤ p.derivative.eval a := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (p.hasDerivAt a)).mono_left
    (nhdsWithin_mono a (s := Ioi a) fun x hx => ne_of_gt hx)
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field, ha, sub_zero]
  exact div_nonneg (hpos x hx).le (by linarith [hx.1])

/-- If `p(b) = 0` and `p > 0` on `(a, b)`, then `p′(b) ≤ 0`. -/
theorem derivative_nonpos_of_pos_left {p : ℝ[X]} {a b : ℝ} (hab : a < b) (hb : p.eval b = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < p.eval x) : p.derivative.eval b ≤ 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (p.hasDerivAt b)).mono_left
    (nhdsWithin_mono b (s := Iio b) fun x hx => ne_of_lt hx)
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos x hx).le (by linarith [hx.2])

/-- `(Heₙ)′` evaluated through the real polynomial. -/
theorem eval_derivative_hermiteReal (n : ℕ) (x : ℝ) :
    (hermiteReal n).derivative.eval x = aeval x (derivative (hermite n)) := by
  rw [hermiteReal, derivative_map, eval_map, ← aeval_def]

/-- A polynomial without zeros on `(a, b)` has constant sign there. -/
theorem pos_or_neg_of_ne_zero_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, p.eval x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < p.eval x) ∨ ∀ x ∈ Ioo a b, p.eval x < 0 := by
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, p.eval x < 0 → ¬ 0 < p.eval y := by
    intro x hx y hy hx0 hy0
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (p.continuous.continuousOn (s := uIcc x y))
      (mem_uIcc.2 (Or.inl ⟨hx0.le, hy0.le⟩))
    have hc' : c ∈ Ioo a b := by
      rcases mem_uIcc.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hy.2⟩
      · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 hx.2⟩
    exact h c hc' hc0
  rcases lt_or_gt_of_ne (h m hm) with hneg | hpos
  · right
    intro x hx
    rcases lt_or_gt_of_ne (h x hx) with h1 | h1
    · exact h1
    · exact absurd h1 (key m hm x hx hneg)
  · left
    intro x hx
    rcases lt_or_gt_of_ne (h x hx) with h1 | h1
    · exact absurd hpos (key x hx m hm h1)
    · exact h1

/-- **The interlacing of the zeros**: between two consecutive zeros `a < b` of `Heₙ₊₁` lies a zero
of `Heₙ`. -/
theorem exists_root_hermite_between {n : ℕ} {a b : ℝ} (hab : a < b)
    (ha : aeval a (hermite (n + 1)) = 0) (hb : aeval b (hermite (n + 1)) = 0)
    (hno : ∀ x ∈ Ioo a b, aeval x (hermite (n + 1)) ≠ 0) :
    ∃ c ∈ Ioo a b, aeval c (hermite n) = 0 := by
  set q := hermiteReal (n + 1)
  have hqa : q.eval a = 0 := by rw [eval_hermiteReal]; exact ha
  have hqb : q.eval b = 0 := by rw [eval_hermiteReal]; exact hb
  have hq : ∀ x ∈ Ioo a b, q.eval x ≠ 0 := fun x hx => by rw [eval_hermiteReal]; exact hno x hx
  have hda := aeval_derivative_hermite_ne_zero ha
  have hdb := aeval_derivative_hermite_ne_zero hb
  have hpa := mul_aeval_hermite_pos_of_root ha
  have hpb := mul_aeval_hermite_pos_of_root hb
  -- `Heₙ` has opposite signs at `a` and `b`
  have hsign : aeval a (hermite n) * aeval b (hermite n) < 0 := by
    rcases pos_or_neg_of_ne_zero_Ioo hab hq with hpos | hneg
    · have h1 := derivative_nonneg_of_pos_right hab hqa hpos
      have h2 := derivative_nonpos_of_pos_left hab hqb hpos
      rw [eval_derivative_hermiteReal] at h1 h2
      have h1' : 0 < aeval a (derivative (hermite (n + 1))) := lt_of_le_of_ne h1 (Ne.symm hda)
      have h2' : aeval b (derivative (hermite (n + 1))) < 0 := lt_of_le_of_ne h2 hdb
      have ea : 0 < aeval a (hermite n) := pos_of_mul_pos_right hpa h1'.le
      have eb : aeval b (hermite n) < 0 := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      nlinarith
    · have hpos' : ∀ x ∈ Ioo a b, 0 < (-q).eval x := fun x hx => by rw [eval_neg]; linarith [hneg x hx]
      have h1 := derivative_nonneg_of_pos_right hab (by rw [eval_neg, hqa, neg_zero]) hpos'
      have h2 := derivative_nonpos_of_pos_left hab (by rw [eval_neg, hqb, neg_zero]) hpos'
      rw [derivative_neg, eval_neg, eval_derivative_hermiteReal] at h1 h2
      have h1' : aeval a (derivative (hermite (n + 1))) < 0 := lt_of_le_of_ne (by linarith) hda
      have h2' : 0 < aeval b (derivative (hermite (n + 1))) := lt_of_le_of_ne (by linarith) (Ne.symm hdb)
      have eb : 0 < aeval b (hermite n) := pos_of_mul_pos_right hpb h2'.le
      have ea : aeval a (hermite n) < 0 := by
        by_contra hc; rw [not_lt] at hc; nlinarith
      nlinarith
  -- the intermediate value theorem
  have hcont : ContinuousOn (fun x => (hermiteReal n).eval x) (uIcc a b) :=
    (hermiteReal n).continuous.continuousOn
  have h0 : (0 : ℝ) ∈ uIcc ((hermiteReal n).eval a) ((hermiteReal n).eval b) := by
    rw [eval_hermiteReal, eval_hermiteReal, mem_uIcc]
    rcases lt_or_gt_of_ne (show aeval a (hermite n) ≠ 0 by intro h; rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign) with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont h0
  simp only [eval_hermiteReal] at hc0
  rw [uIcc_of_le hab.le] at hc
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hc0⟩
  · rintro rfl; rw [hc0, zero_mul] at hsign; exact lt_irrefl _ hsign
  · rintro rfl; rw [hc0, mul_zero] at hsign; exact lt_irrefl _ hsign

end Interlacing

/-! ## The symmetry of the zeros -/

/-- **Parity**: `Heₙ(−x) = (−1)ⁿ Heₙ(x)`. -/
theorem aeval_neg_hermite (n : ℕ) (x : ℝ) :
    aeval (-x) (hermite n) = (-1) ^ n * aeval x (hermite n) := by
  have key : ∀ n, aeval (-x) (hermite n) = (-1) ^ n * aeval x (hermite n) ∧
      aeval (-x) (hermite (n + 1)) = (-1) ^ (n + 1) * aeval x (hermite (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [aeval_hermite_succ_succ, aeval_hermite_succ_succ, ih.1, ih.2]
      ring
  exact (key n).1

/-- The zeros of `Heₙ` are symmetric: `z` is a zero iff `−z` is. -/
theorem aeval_hermite_neg_eq_zero_iff (n : ℕ) (x : ℝ) :
    aeval (-x) (hermite n) = 0 ↔ aeval x (hermite n) = 0 := by
  rw [aeval_neg_hermite, mul_eq_zero, or_iff_right (pow_ne_zero n (by norm_num))]

/-- **The zeros of `Heₙ` sum to `0`**, `n ≥ 1`. -/
theorem sum_roots_hermiteReal {n : ℕ} (hn : 0 < n) : (hermiteReal n).roots.sum = 0 := by
  have h := (splits_hermiteReal n).nextCoeff_eq_neg_sum_roots_of_monic ((hermite_monic n).map _)
  rw [nextCoeff, natDegree_hermiteReal] at h
  simp only [Nat.pos_iff_ne_zero.1 hn, ite_false] at h
  have hc : (hermiteReal n).coeff (n - 1) = 0 := by
    rw [hermiteReal, coeff_map, coeff_hermite_of_odd_add (by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨m, by omega⟩), map_zero]
  rw [hc] at h
  linarith

/-- The normalized recurrence: with `wₖ = Heₖ(z)/√k!`, `z wⱼ₊₁ = √(j + 2) wⱼ₊₂ + √(j + 1) wⱼ`. -/
theorem mul_aeval_hermite_div_sqrt_factorial (z : ℝ) (j : ℕ) :
    z * (aeval z (hermite (j + 1)) / √((j + 1).factorial : ℝ)) =
      √((j + 2 : ℕ) : ℝ) * (aeval z (hermite (j + 2)) / √((j + 2).factorial : ℝ)) +
        √((j + 1 : ℕ) : ℝ) * (aeval z (hermite j) / √(j.factorial : ℝ)) := by
  have h := aeval_hermite_succ_succ j z
  have f1 : ((j + 1).factorial : ℝ) = (j + 1 : ℕ) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((j + 2).factorial : ℝ) = (j + 2 : ℕ) * (j + 1).factorial := by
    rw [show j + 2 = (j + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have p0 : 0 < √(j.factorial : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast j.factorial_pos)
  have p1 : 0 < √((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have p2 : 0 < √((j + 2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have s1 : √((j + 1).factorial : ℝ) = √((j + 1 : ℕ) : ℝ) * √(j.factorial : ℝ) := by
    rw [f1, Real.sqrt_mul (by positivity)]
  have s2 : √((j + 2).factorial : ℝ) = √((j + 2 : ℕ) : ℝ) * √((j + 1).factorial : ℝ) := by
    rw [f2, Real.sqrt_mul (by positivity)]
  have q1 : √((j + 1 : ℕ) : ℝ) ^ 2 = (j + 1 : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [s2, s1]
  field_simp
  rw [q1]
  linarith

/-- **A bound for the zeros of the Hermite polynomials**: every zero `z` of `Heₙ₊₂` has
`|z| ≤ √(n + 1) + √n`, by a Gershgorin argument on the normalized three-term recurrence. -/
theorem abs_le_of_aeval_hermite_eq_zero {n : ℕ} {z : ℝ} (hz : aeval z (hermite (n + 2)) = 0) :
    |z| ≤ √((n + 1 : ℕ) : ℝ) + √(n : ℝ) := by
  set w : ℕ → ℝ := fun k => aeval z (hermite k) / √(k.factorial : ℝ)
  have hw0 : w 0 = 1 := by simp [w]
  have hwN : w (n + 2) = 0 := by simp only [w, hz, zero_div]
  have hrec : ∀ j, z * w (j + 1) = √((j + 2 : ℕ) : ℝ) * w (j + 2) + √((j + 1 : ℕ) : ℝ) * w j :=
    mul_aeval_hermite_div_sqrt_factorial z
  have hrec0 : z * w 0 = w 1 := by simp [w]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (n + 2)) (fun k => |w k|)
    ⟨0, by simp⟩
  have hk' : k < n + 2 := Finset.mem_range.1 hk
  have hmax' : ∀ i, i < n + 2 → |w i| ≤ |w k| := fun i hi => hmax i (Finset.mem_range.2 hi)
  have hpos : 0 < |w k| := lt_of_lt_of_le (by rw [hw0]; norm_num) (hmax' 0 (by omega))
  have hsn : √((n : ℕ) : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hs0 : 0 ≤ √((n : ℕ) : ℝ) := Real.sqrt_nonneg _
  -- `|z| |w_k| ≤ (√(n + 1) + √n) |w_k|`
  suffices h : |z| * |w k| ≤ (√((n + 1 : ℕ) : ℝ) + √(n : ℝ)) * |w k| from le_of_mul_le_mul_right h hpos
  rcases k with _ | j
  · rw [← abs_mul, hrec0]
    have h1 := hmax' 1 (by omega)
    have : (1 : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [abs_nonneg (w 0)]
  · rw [← abs_mul, hrec j]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hj1 : |w j| ≤ |w (j + 1)| := hmax' j (by omega)
    rcases Nat.lt_or_ge (j + 2) (n + 2) with hlt | hge
    · have hj2 : |w (j + 2)| ≤ |w (j + 1)| := hmax' (j + 2) hlt
      have a2 : √((j + 2 : ℕ) : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega))
      have a1 : √((j + 1 : ℕ) : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega))
      have b2 := mul_le_mul a2 hj2 (abs_nonneg _) (Real.sqrt_nonneg _)
      have b1 := mul_le_mul a1 hj1 (abs_nonneg _) (Real.sqrt_nonneg _)
      linarith
    · have hjn : j = n := by omega
      subst hjn
      rw [hwN, abs_zero, mul_zero, zero_add]
      have b1 := mul_le_mul_of_nonneg_left hj1 (Real.sqrt_nonneg ((j + 1 : ℕ) : ℝ))
      nlinarith [abs_nonneg (w (j + 1))]

/-- **The zeros of `Heₙ` lie in `(−2√n, 2√n)`**. -/
theorem abs_lt_two_mul_sqrt_of_aeval_hermite_eq_zero {n : ℕ} {z : ℝ}
    (hz : aeval z (hermite n) = 0) : |z| < 2 * √(n : ℝ) := by
  rcases n with _ | _ | n
  · simp at hz
  · simp at hz; simp [hz]
  · refine (abs_le_of_aeval_hermite_eq_zero hz).trans_lt ?_
    have h1 : √((n + 1 : ℕ) : ℝ) < √((n + 2 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
    have h2 : √(n : ℝ) < √((n + 2 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
    linarith

/-- `∑ z² = (∑ z)² − 2 e₂` for a multiset of reals. -/
theorem multiset_sum_map_sq (s : Multiset ℝ) :
    (s.map (· ^ 2)).sum = s.sum ^ 2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.esymm_of_card_lt (by simp)]; simp
  | cons a s ih =>
    have he : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.powersetCard_one]
      rw [Multiset.sum_map_mul_left]
      simp
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, he]
    ring

/-- **The sum of the squares of the zeros of `Heₙ` is `n(n − 1)`**. -/
theorem sum_sq_roots_hermiteReal (n : ℕ) :
    ((hermiteReal n).roots.map (· ^ 2)).sum = (n : ℝ) * (n - 1) := by
  rcases n with _ | _ | k
  · simp [hermiteReal]
  · simp [hermiteReal]
  · have hcard := card_roots_hermiteReal (k + 2)
    have hdeg := natDegree_hermiteReal (k + 2)
    have hv := coeff_eq_esymm_roots_of_card (hcard.trans hdeg.symm) (k := k) (by omega)
    rw [hdeg, show k + 2 - k = 2 by omega] at hv
    have hlc : (hermiteReal (k + 2)).leadingCoeff = 1 := ((hermite_monic _).map _).leadingCoeff
    have hc : (hermiteReal (k + 2)).coeff k = -(((k + 2).choose k : ℕ) : ℝ) := by
      rw [hermiteReal, coeff_map, show k + 2 = 2 * 1 + k by ring, coeff_hermite_explicit]
      simp
    rw [hc, hlc] at hv
    rw [multiset_sum_map_sq, sum_roots_hermiteReal (by omega)]
    have hch : (((k + 2).choose k : ℕ) : ℝ) = (k + 2) * (k + 1) / 2 := by
      rw [show k + 2 = k + 2 by rfl, Nat.choose_symm_add, Nat.cast_choose_two]
      push_cast; ring
    rw [hch] at hv
    push_cast
    linarith

/-- **`Heₙ` has a zero with `|z| ≥ √(n − 1)`**, `n ≥ 1`: the mean of the `z²` is `n − 1`. -/
theorem exists_root_hermiteReal_le_sq {n : ℕ} (hn : 0 < n) :
    ∃ z ∈ (hermiteReal n).roots, (n - 1 : ℝ) ≤ z ^ 2 := by
  have hcard := card_roots_hermiteReal n
  have hne : (hermiteReal n).roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨z, hz, hmax⟩ := Multiset.exists_max_image (fun z : ℝ => z ^ 2) hne
  refine ⟨z, hz, ?_⟩
  have hle : ((hermiteReal n).roots.map (· ^ 2)).sum ≤ (hermiteReal n).roots.card • z ^ 2 := by
    rw [← Multiset.card_map (· ^ 2)]
    exact Multiset.sum_le_card_nsmul _ _ fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact hmax x hx
  rw [sum_sq_roots_hermiteReal, hcard, nsmul_eq_mul] at hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- The logarithmic derivative of `∏_{w ∈ T} (X − w)` at a point `z ∉ T`. -/
theorem eval_derivative_prod_X_sub_C {T : Multiset ℝ} {z : ℝ} (hz : z ∉ T) :
    eval z (derivative (T.map fun w => X - C w).prod) =
      (T.map fun w => z - w).prod * (T.map fun w => 1 / (z - w)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha : z ≠ a := fun h => hz (h ▸ Multiset.mem_cons_self _ _)
    have hT : z ∉ T := fun h => hz (Multiset.mem_cons_of_mem h)
    have hza : z - a ≠ 0 := sub_ne_zero.2 ha
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, ih hT]
    rw [eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    field_simp

/-- **Stieltjes' relation for the zeros of `Heₙ`**: at every zero `z`,
`∑_{w ≠ z} 1/(z − w) = z/2`, the sum over the other zeros, from Hermite's equation
`Heₙ″ = x Heₙ′ − n Heₙ`; the zeros are the equilibrium of unit charges with logarithmic repulsion in
the field of the potential `x²/4`. -/
theorem sum_inv_sub_roots_hermiteReal {n : ℕ} {z : ℝ} (hz : z ∈ (hermiteReal n).roots) :
    (((hermiteReal n).roots.erase z).map fun w => 1 / (z - w)).sum = z / 2 := by
  classical
  set p := hermiteReal n
  set T := p.roots.erase z
  have hmonic : p.Monic := (hermite_monic n).map _
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [card_roots_hermiteReal, natDegree_hermiteReal]
  have hp : (p.roots.map fun w => X - C w).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have hzT : z ∉ T := (nodup_roots_hermiteReal n).notMem_erase
  set q := (T.map fun w => X - C w).prod
  have hpq : p = (X - C z) * q := by
    rw [← hp, ← Multiset.cons_erase hz, Multiset.map_cons, Multiset.prod_cons]
  -- `p′(z) = q(z)` and `p″(z) = 2 q′(z)`
  have h1 : eval z (derivative p) = eval z q := by
    rw [hpq]; simp [derivative_mul]
  have h2 : eval z (derivative (derivative p)) = 2 * eval z (derivative q) := by
    rw [hpq]; simp [derivative_mul]; ring
  -- Hermite's equation at `z`
  have hode := congrArg (aeval z) (derivative_derivative_hermite_sub n)
  simp only [map_sub, map_add, map_mul, aeval_X, map_natCast, map_zero] at hode
  have hev : ∀ r : ℤ[X], aeval z r = eval z (r.map (algebraMap ℤ ℝ)) := fun r => by
    rw [eval_map, aeval_def]
  rw [hev, hev, hev, ← derivative_map, ← derivative_map] at hode
  change eval z (derivative (derivative p)) - z * eval z (derivative p) + n * eval z p = 0 at hode
  have hp0 : eval z p = 0 := (mem_roots (hermiteReal_ne_zero n)).1 hz
  rw [hp0, h1, h2, mul_zero, add_zero] at hode
  -- `q′(z) = q(z) ∑ 1/(z − w)` with `q(z) ≠ 0`
  have hq := eval_derivative_prod_X_sub_C hzT
  have hq0 : eval z q ≠ 0 := by
    rw [eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero ?_
    simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C, not_exists, not_and]
    intro w hw h
    exact hzT ((sub_eq_zero.1 h) ▸ hw)
  have hqe : eval z q = (T.map fun w => z - w).prod := by
    rw [eval_multiset_prod]; simp [Multiset.map_map]
  rw [← hqe] at hq
  change eval z (derivative q) = _ at hq
  rw [hq] at hode
  have : eval z q * (2 * (T.map fun w => 1 / (z - w)).sum - z) = 0 := by linear_combination hode
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hq0
  · linarith

/-- The second logarithmic derivative of `∏_{w ∈ T} (X − w)` at `z ∉ T`:
`P″(z) = P(z) ((∑ 1/(z − w))² − ∑ 1/(z − w)²)`. -/
theorem eval_derivative_derivative_prod_X_sub_C {T : Multiset ℝ} {z : ℝ} (hz : z ∉ T) :
    eval z (derivative (derivative (T.map fun w => X - C w).prod)) =
      (T.map fun w => z - w).prod *
        ((T.map fun w => 1 / (z - w)).sum ^ 2 - (T.map fun w => 1 / (z - w) ^ 2).sum) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha : z ≠ a := fun h => hz (h ▸ Multiset.mem_cons_self _ _)
    have hT : z ∉ T := fun h => hz (Multiset.mem_cons_of_mem h)
    have hza : z - a ≠ 0 := sub_ne_zero.2 ha
    have h1 := eval_derivative_prod_X_sub_C hT
    have hd2 : ∀ Q : ℝ[X], derivative (derivative ((X - C a) * Q)) =
        2 * derivative Q + (X - C a) * derivative (derivative Q) := fun Q => by
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, hd2]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat, ih hT, h1,
      Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    field_simp
    ring

/-- **Laguerre's inequality for the Hermite polynomials**: `Heₙ′² − Heₙ Heₙ″ > 0` on `ℝ`, `n ≥ 1`;
off the zeros it is `Heₙ² ∑_z 1/(x − z)²`, and the zeros are simple. -/
theorem sq_sub_mul_derivative_hermite_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    0 < aeval x (derivative (hermite n)) ^ 2 -
      aeval x (hermite n) * aeval x (derivative (derivative (hermite n))) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hx : aeval x (hermite (m + 1)) = 0
  · rw [hx, zero_mul, sub_zero]
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (aeval_derivative_hermite_ne_zero hx)).symm
  · set p := hermiteReal (m + 1)
    set T := p.roots
    have hmonic : p.Monic := (hermite_monic _).map _
    have hcard : Multiset.card p.roots = p.natDegree := by
      rw [card_roots_hermiteReal, natDegree_hermiteReal]
    have hp : (T.map fun w => X - C w).prod = p :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
    have hxT : x ∉ T := fun h => hx (by
      rw [← eval_hermiteReal]; exact (mem_roots (hermiteReal_ne_zero _)).1 h)
    have hev : ∀ r : ℤ[X], aeval x r = eval x (r.map (algebraMap ℤ ℝ)) := fun r => by
      rw [eval_map, aeval_def]
    rw [hev, hev, hev, ← derivative_map, ← derivative_map, derivative_map]
    rw [← derivative_map]
    change 0 < eval x (derivative p) ^ 2 - eval x p * eval x (derivative (derivative p))
    rw [← hp, eval_derivative_prod_X_sub_C hxT, eval_derivative_derivative_prod_X_sub_C hxT,
      eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    set P := (T.map fun w => x - w).prod
    have hP : P ≠ 0 := by
      refine Multiset.prod_ne_zero ?_
      simp only [Multiset.mem_map, not_exists, not_and]
      intro w hw h
      exact hxT ((sub_eq_zero.1 h) ▸ hw)
    have hT0 : T ≠ 0 := by
      intro h; have := card_roots_hermiteReal (m + 1); simp [T, p] at h; rw [h] at this; simp at this
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hT0
    have hS2 : 0 < (T.map fun w => 1 / (x - w) ^ 2).sum := by
      have hxw : x - w ≠ 0 := sub_ne_zero.2 fun h => hxT (h ▸ hw)
      refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (x - w) ^ 2)
        (Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ hw))
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hy; positivity
    have : (P * (T.map fun w => 1 / (x - w)).sum) ^ 2 -
        P * (P * ((T.map fun w => 1 / (x - w)).sum ^ 2 - (T.map fun w => 1 / (x - w) ^ 2).sum)) =
        P ^ 2 * (T.map fun w => 1 / (x - w) ^ 2).sum := by ring
    rw [this]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hP).symm) hS2

/-- `Heₙ(x) = ∏_z (x − z)` over the zeros of `Heₙ`. -/
theorem aeval_hermite_eq_prod_roots (n : ℕ) (x : ℝ) :
    aeval x (hermite n) = ((hermiteReal n).roots.map fun z => x - z).prod := by
  have hcard : Multiset.card (hermiteReal n).roots = (hermiteReal n).natDegree := by
    rw [card_roots_hermiteReal, natDegree_hermiteReal]
  have hp : ((hermiteReal n).roots.map fun a => X - C a).prod = hermiteReal n :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((hermite_monic n).map _) hcard
  rw [← eval_hermiteReal, ← hp, eval_multiset_prod, Multiset.map_map]
  simp

/-- The resultant recursion: `∏_{z : Heₙ₊₂(z) = 0} Heₙ₊₁(z) = (−(n + 1))ⁿ⁺¹ ∏_{z : Heₙ₊₁(z) = 0} Heₙ(z)`. -/
theorem prod_roots_hermite_succ (n : ℕ) :
    ((hermiteReal (n + 2)).roots.map fun z => aeval z (hermite (n + 1))).prod =
      (-((n : ℝ) + 1)) ^ (n + 1) *
        ((hermiteReal (n + 1)).roots.map fun z => aeval z (hermite n)).prod := by
  set A := (hermiteReal (n + 2)).roots
  set B := (hermiteReal (n + 1)).roots
  have hA : Multiset.card A = n + 2 := card_roots_hermiteReal _
  have hB : Multiset.card B = n + 1 := card_roots_hermiteReal _
  -- swap the double product
  have hswap : (A.map fun z => aeval z (hermite (n + 1))).prod =
      (B.map fun y => aeval y (hermite (n + 2))).prod := by
    simp_rw [aeval_hermite_eq_prod_roots]
    change (A.map fun z => (B.map fun y => z - y).prod).prod =
      (B.map fun y => (A.map fun z => y - z).prod).prod
    have e : ∀ z, (B.map fun y => z - y).prod = (-1) ^ (n + 1) * (B.map fun y => y - z).prod :=
      fun z => by
      rw [show (B.map fun y => z - y) = (B.map fun y => y - z).map Neg.neg by
          rw [Multiset.map_map]; exact Multiset.map_congr rfl fun y _ => by simp,
        Multiset.prod_map_neg, Multiset.card_map, hB]
    simp_rw [e]
    have hev : Even ((n + 1) * (n + 2)) := Nat.even_mul_succ_self (n + 1)
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hA,
      Multiset.prod_map_prod_map, ← pow_mul, hev.neg_one_pow, one_mul]
  rw [hswap]
  -- at a zero `y` of `Heₙ₊₁`, `Heₙ₊₂(y) = −(n + 1) Heₙ(y)`
  have hy : ∀ y ∈ B, aeval y (hermite (n + 2)) = -((n : ℝ) + 1) * aeval y (hermite n) := fun y h => by
    have h0 : aeval y (hermite (n + 1)) = 0 := by
      rw [← eval_hermiteReal]; exact (mem_roots (hermiteReal_ne_zero _)).1 h
    rw [aeval_hermite_succ_succ, h0]; ring
  rw [Multiset.map_congr rfl hy, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hB]

/-- `∏_{z : Heₙ₊₁(z) = 0} Heₙ(z) = ∏_{k < n} (−(k + 1))ᵏ⁺¹`. -/
theorem prod_roots_hermite (n : ℕ) :
    ((hermiteReal (n + 1)).roots.map fun z => aeval z (hermite n)).prod =
      ∏ k ∈ Finset.range n, (-((k : ℝ) + 1)) ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_roots_hermite_succ, ih, Finset.prod_range_succ]; ring

/-- **The discriminant of `Heₙ`**: `∏_z |Heₙ′(z)| = ∏_{k ≤ n} kᵏ` over the zeros, that is
`∏_{i < j} (zᵢ − zⱼ)² = 1¹ 2² ⋯ nⁿ`. -/
theorem abs_prod_roots_derivative_hermite (n : ℕ) :
    |((hermiteReal n).roots.map fun z => aeval z (derivative (hermite n))).prod| =
      ∏ k ∈ Finset.range (n + 1), (k : ℝ) ^ k := by
  rcases n with _ | n
  · simp [hermiteReal]
  · have hc : Multiset.card (hermiteReal (n + 1)).roots = n + 1 := card_roots_hermiteReal _
    simp_rw [derivative_hermite_succ, map_mul, map_natCast]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc, prod_roots_hermite, abs_mul,
      Finset.abs_prod, Finset.prod_range_succ' (fun k : ℕ => (k : ℝ) ^ k), Finset.prod_range_succ]
    simp only [abs_pow, abs_neg]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have : ∀ k : ℕ, |(k : ℝ) + 1| = k + 1 := fun k => abs_of_nonneg (by positivity)
    simp_rw [this]
    simp
    ring

/-- `Heₘ(x) > 0` to the right of all zeros. -/
theorem aeval_hermite_pos_of_forall_root_lt {m : ℕ} {x : ℝ}
    (h : ∀ z ∈ (hermiteReal m).roots, z < x) : 0 < aeval x (hermite m) := by
  rw [aeval_hermite_eq_prod_roots]
  refine Multiset.prod_pos fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
  exact sub_pos.2 (h z hz)

/-- **The largest zero of `Heₙ` increases with `n`**: above every zero of `Heₙ` lies a zero of
`Heₙ₊₁`. At the largest zero `w` of `Heₙ₊₁`, `Heₙ(w) > 0` by induction, so
`Heₙ₊₂(w) = −(n + 1) Heₙ(w) < 0`, and `Heₙ₊₂` is positive far to the right. -/
theorem exists_root_hermite_succ_gt (n : ℕ) :
    ∀ w ∈ (hermiteReal n).roots, ∃ z ∈ (hermiteReal (n + 1)).roots, w < z := by
  induction n with
  | zero => intro w hw; simp [hermiteReal] at hw
  | succ n ih =>
    intro w hw
    classical
    set F := (hermiteReal (n + 1)).roots.toFinset
    have hF : F.Nonempty := ⟨w, Multiset.mem_toFinset.2 hw⟩
    set w₀ := F.max' hF
    have hw₀ : w₀ ∈ (hermiteReal (n + 1)).roots := Multiset.mem_toFinset.1 (F.max'_mem hF)
    have hle : ∀ v ∈ (hermiteReal (n + 1)).roots, v ≤ w₀ := fun v hv =>
      F.le_max' v (Multiset.mem_toFinset.2 hv)
    -- `Heₙ(w₀) > 0`
    have hpos : 0 < aeval w₀ (hermite n) := aeval_hermite_pos_of_forall_root_lt fun v hv => by
      obtain ⟨z, hz, hvz⟩ := ih v hv
      exact hvz.trans_le (hle z hz)
    have hw0 : aeval w₀ (hermite (n + 1)) = 0 := by
      rw [← eval_hermiteReal]; exact (mem_roots (hermiteReal_ne_zero _)).1 hw₀
    have hneg : aeval w₀ (hermite (n + 2)) < 0 := by
      rw [aeval_hermite_succ_succ, hw0]
      have : (0 : ℝ) < n + 1 := by positivity
      nlinarith
    -- far to the right `Heₙ₊₂ > 0`
    set X := 2 * √((n + 2 : ℕ) : ℝ) + |w₀| + 1
    have hX : ∀ z ∈ (hermiteReal (n + 2)).roots, z < X := fun z hz => by
      have h0 : aeval z (hermite (n + 2)) = 0 := by
        rw [← eval_hermiteReal]; exact (mem_roots (hermiteReal_ne_zero _)).1 hz
      have := abs_lt_two_mul_sqrt_of_aeval_hermite_eq_zero h0
      have := le_abs_self z
      linarith [abs_nonneg w₀]
    have hXpos : 0 < aeval X (hermite (n + 2)) := aeval_hermite_pos_of_forall_root_lt hX
    have hwX : w₀ < X := by linarith [le_abs_self w₀, Real.sqrt_nonneg ((n + 2 : ℕ) : ℝ)]
    have hcont : ContinuousOn (fun x => aeval x (hermite (n + 2))) (Set.Icc w₀ X) := by
      simp_rw [← eval_hermiteReal]; exact (Polynomial.continuous _).continuousOn
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hwX.le hcont (Set.mem_Ioo.2 ⟨hneg, hXpos⟩)
    refine ⟨c, (mem_roots (hermiteReal_ne_zero _)).2 ?_, (hle w hw).trans_lt hc.1⟩
    rw [IsRoot, eval_hermiteReal]; exact hc0

end CliffordAnalysis
