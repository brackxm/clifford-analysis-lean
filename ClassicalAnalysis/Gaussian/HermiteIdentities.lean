/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteChristoffelDarboux


/-!
# Identities for the Hermite polynomials

Algebraic and integral identities for the Hermite polynomials `Heₙ`, orthogonal for `γ` with
`‖Heₙ‖² = n!`, built on the integration by parts `∫ Heₖ f dγ = ∫ f⁽ᵏ⁾ dγ` of
`ClassicalAnalysis/Gaussian/HermiteChristoffelDarboux.lean`:

* `aeval_hermite_eq_sum`, `aeval_zero_hermite_two_mul`, `aeval_zero_hermite_two_mul_add_one` —
  **the explicit formula** `Heₙ(x) = ∑_j (−1)ʲ C(n, 2j) (2j − 1)‼ xⁿ⁻²ʲ`, so `He₂ₘ(0) = (−1)ᵐ (2m − 1)‼`
  and `He₂ₘ₊₁(0) = 0`.
* `iterate_derivative_hermite`, `aeval_add_hermite`, `integral_aeval_add_hermite` — **the Appell
  addition formula** `Heₙ(x + y) = ∑_k C(n, k) Heₙ₋ₖ(x) yᵏ`, by Taylor's formula with
  `Heₙ⁽ᵏ⁾ = n(n − 1)⋯(n − k + 1) Heₙ₋ₖ`, so `∫ Heₙ(x + y) dγ(y) = xⁿ`.
* `integral_aeval_hermite_mul_mul_eq_sum`, `integral_aeval_hermite_mul_mul_eq_zero`,
  `integral_aeval_hermite_mul_mul` — **the triple product integral** `∫ Heₗ Heₘ Heₙ dγ =
  l! m! n!/((s − l)! (s − m)! (s − n)!)` for `l + m + n = 2s` with `l, m, n ≤ s`, and `0` otherwise,
  by `∫ Heₗ f dγ = ∫ f⁽ˡ⁾ dγ`, Leibniz's rule and orthogonality.
* `eval_eq_sum_hermite`, `aeval_hermite_mul_aeval_hermite` — the Hermite expansion
  `p = ∑_{l ≤ deg p} (∫ Heₗ p dγ / l!) Heₗ` of a polynomial, and so **the linearization formula**
  `Heₘ Heₙ = ∑_{k ≤ min(m, n)} C(m, k) C(n, k) k! Heₘ₊ₙ₋₂ₖ`.
* `integral_eval_sq_eq_sum`, `one_le_integral_sq_mul_christoffel`,
  `exists_integral_sq_mul_christoffel_eq_one` — **the extremal property of the Christoffel
  function**: `min {∫ p² dγ : deg p < n, p(x) = 1} = 1/Kₙ(x, x)`, `Kₙ(x, x) = ∑_{k < n} Heₖ(x)²/k!`,
  attained at `Kₙ(x, ·)/Kₙ(x, x)`.
* `eq_zero_of_integral_eval_sq_eq_zero`, `natDegree_sub_hermiteReal_lt`,
  `eq_hermiteReal_of_monic_of_orthogonal`, `factorial_le_integral_eval_sq_of_monic` — **`Heₙ` is the
  only monic polynomial of degree `n` orthogonal to the lower degrees**, and the unique minimizer of
  `∫ p² dγ` among them, with minimum `n!`.
* `integral_eval_derivative_sq_le` — **the Gaussian Markov–Bernstein inequality**
  `∫ p′² dγ ≤ n ∫ p² dγ` for polynomials of degree `≤ n`.
* `iterate_derivative_comp_affine`, `integral_aeval_hermite_affine`, `aeval_hermite_rotation` —
  **the rotation formula** `Heₙ(a x + b y) = ∑_k C(n, k) aᵏ bⁿ⁻ᵏ Heₖ(x) Heₙ₋ₖ(y)` for `0 < b ≤ 1`,
  `a = √(1 − b²)`, from the Hermite expansion in `x` and Mehler's integral.
* `integral_aeval_hermite_mul_correlated` — **correlated Gaussians**: for `0 ≤ ρ < 1`,
  `∫∫ Heₘ(x) Heₙ(ρ x + √(1 − ρ²) z) dγ dγ = δₘₙ n! ρⁿ`.


Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

section Explicit

open scoped Nat

/-- **The explicit formula**: `Heₙ(x) = ∑_j (−1)ʲ C(n, 2j) (2j − 1)‼ xⁿ⁻²ʲ`. -/
theorem aeval_hermite_eq_sum (n : ℕ) (x : ℝ) :
    aeval x (hermite n) = ∑ j ∈ Finset.range (n / 2 + 1),
      (-1 : ℝ) ^ j * (n.choose (2 * j) : ℝ) * (((2 * j - 1)‼ : ℕ) : ℝ) * x ^ (n - 2 * j) := by
  rw [aeval_def, eval₂_eq_sum_range, natDegree_hermite]
  have hinj : Set.InjOn (fun j : ℕ => n - 2 * j) (Finset.range (n / 2 + 1) : Set ℕ) :=
    fun a ha b hb h => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      simp only at h; omega
  have himg : (Finset.range (n / 2 + 1)).image (fun j => n - 2 * j) ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset himg (fun k hk hk' => ?_), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
    have hc := coeff_hermite_explicit j (n - 2 * j)
    rw [show 2 * j + (n - 2 * j) = n by omega, Nat.choose_symm hj'] at hc
    rw [hc]
    simp only [eq_intCast]
    push_cast; ring
  · have hodd : Odd (n + k) := by
      rcases Nat.even_or_odd (n + k) with ⟨j, hj⟩ | h
      · refine absurd (Finset.mem_image.2 ⟨(n - k) / 2, ?_, ?_⟩) hk'
        · rw [Finset.mem_range] at hk ⊢; omega
        · rw [Finset.mem_range] at hk; omega
      · exact h
    rw [coeff_hermite_of_odd_add hodd]; simp

/-- **The values at `0`**: `He₂ₘ(0) = (−1)ᵐ (2m − 1)‼`. -/
theorem aeval_zero_hermite_two_mul (m : ℕ) :
    aeval (0 : ℝ) (hermite (2 * m)) = (-1) ^ m * (((2 * m - 1)‼ : ℕ) : ℝ) := by
  have h := coeff_hermite_explicit m 0
  rw [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [aeval_def, eval₂_at_zero, h]
  simp

/-- `He₂ₘ₊₁(0) = 0`. -/
theorem aeval_zero_hermite_two_mul_add_one (m : ℕ) : aeval (0 : ℝ) (hermite (2 * m + 1)) = 0 := by
  rw [aeval_def, eval₂_at_zero, coeff_hermite_of_odd_add (by rw [add_zero]; exact odd_two_mul_add_one m)]
  simp

end Explicit

section Appell

open MeasureTheory ProbabilityTheory
open scoped Nat

local notation "γ" => gaussianReal 0 1

/-- `Heₙ⁽ᵏ⁾ = n(n − 1)⋯(n − k + 1) Heₙ₋ₖ`. -/
theorem iterate_derivative_hermite (k n : ℕ) :
    derivative^[k] (hermite n) = ((n.descFactorial k : ℕ) : ℤ[X]) * hermite (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases n with _ | m
    · simp
    · rw [derivative_hermite_succ, iterate_derivative_natCast_mul, ih, Nat.succ_descFactorial_succ,
        show m + 1 - (k + 1) = m - k by omega]
      push_cast; ring

/-- **The Appell addition formula**: `Heₙ(x + y) = ∑_k C(n, k) Heₙ₋ₖ(x) yᵏ`. -/
theorem aeval_add_hermite (n : ℕ) (x y : ℝ) :
    aeval (x + y) (hermite n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * aeval x (hermite (n - k)) * y ^ k := by
  set p := hermiteReal n
  have hp : ∀ z, aeval z (hermite n) = p.eval z := fun z => (eval_hermiteReal n z).symm
  rw [hp, add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor, natDegree_hermiteReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [taylor_coeff]
  congr 1
  have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : (k ! : ℝ) • hasseDeriv k p = derivative^[k] p := by
    have := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) p
    simpa [Nat.cast_smul_eq_nsmul] using this
  have h2 : derivative^[k] p = ((n.descFactorial k : ℕ) : ℝ[X]) * hermiteReal (n - k) := by
    simp only [p, hermiteReal]
    rw [iterate_derivative_map, iterate_derivative_hermite, Polynomial.map_mul,
      Polynomial.map_natCast]
  have h3 : hasseDeriv k p = (k ! : ℝ)⁻¹ • (((n.descFactorial k : ℕ) : ℝ[X]) * hermiteReal (n - k)) := by
    rw [← h2, ← h1, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [h3, eval_smul, eval_mul, eval_natCast, eval_hermiteReal, Nat.descFactorial_eq_factorial_mul_choose,
    smul_eq_mul]
  push_cast
  field_simp

/-- **`Heₙ` is the inverse heat transform of `xⁿ`**: `∫ Heₙ(x + y) dγ(y) = xⁿ`. -/
theorem integral_aeval_add_hermite (n : ℕ) (x : ℝ) : ∫ y, aeval (y + x) (hermite n) ∂γ = x ^ n := by
  have h0 : ∀ j, ∫ y, aeval y (hermite j) ∂γ = if j = 0 then 1 else 0 := fun j => by
    have := integral_aeval_hermite_mul_aeval_hermite_gaussianReal j 0
    simp only [hermite_zero, map_one, mul_one, Nat.factorial_zero, Nat.cast_one] at this
    exact this
  simp_rw [aeval_add_hermite]
  rw [integral_finsetSum _ fun k _ => ((integrable_aeval_gaussianReal (hermite (n - k))).const_mul _).mul_const _]
  simp_rw [integral_mul_const, integral_const_mul, h0]
  rw [Finset.sum_eq_single n (fun k hk hkn => by
    have := Finset.mem_range.1 hk; simp [show n - k ≠ 0 by omega]) (by simp)]
  simp

end Appell

section TripleProduct

open MeasureTheory ProbabilityTheory
open scoped Nat

local notation "γ" => gaussianReal 0 1

/-- `(Heₙ)⁽ʲ⁾` over `ℝ`. -/
theorem iterate_derivative_hermiteReal (j n : ℕ) :
    derivative^[j] (hermiteReal n) = ((n.descFactorial j : ℕ) : ℝ[X]) * hermiteReal (n - j) := by
  rw [hermiteReal, iterate_derivative_map, iterate_derivative_hermite, Polynomial.map_mul,
    Polynomial.map_natCast]
  rfl

/-- The triple product integral as a sum, by `∫ Heₗ f dγ = ∫ f⁽ˡ⁾ dγ` and Leibniz's rule. -/
theorem integral_aeval_hermite_mul_mul_eq_sum (l m n : ℕ) :
    ∫ x, aeval x (hermite l) * (aeval x (hermite m) * aeval x (hermite n)) ∂γ =
      ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * (m.descFactorial (l - k) : ℝ) *
        (n.descFactorial k : ℝ) * (if m - (l - k) = n - k then ((n - k)! : ℝ) else 0) := by
  have e : ∀ x, aeval x (hermite m) * aeval x (hermite n) = (hermiteReal m * hermiteReal n).eval x :=
    fun x => by rw [eval_mul, eval_hermiteReal, eval_hermiteReal]
  simp_rw [e]
  rw [integral_aeval_hermite_mul_eval, iterate_derivative_mul]
  simp_rw [eval_finsetSum]
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [iterate_derivative_hermiteReal, eval_smul, eval_mul, eval_natCast, eval_hermiteReal,
      nsmul_eq_mul]
    have h := integral_aeval_hermite_mul_aeval_hermite_gaussianReal (m - (l - k)) (n - k)
    have e2 : ∀ x, (l.choose k : ℝ) * ((m.descFactorial (l - k) : ℝ) * aeval x (hermite (m - (l - k))) *
        ((n.descFactorial k : ℝ) * aeval x (hermite (n - k)))) =
        ((l.choose k : ℝ) * m.descFactorial (l - k) * n.descFactorial k) *
          (aeval x (hermite (m - (l - k))) * aeval x (hermite (n - k))) := fun x => by ring
    simp_rw [e2]
    rw [integral_const_mul, h]
  · exact integrable_eval_gaussianReal _

/-- A nonzero term of the sum forces `m + n + l = 2s` with `m, n, l ≤ s`, `k = s − m`. -/
theorem hermite_triple_term_ne_zero {l m n k : ℕ} (hk : k < l + 1)
    (h : (l.choose k : ℝ) * (m.descFactorial (l - k) : ℝ) * (n.descFactorial k : ℝ) *
      (if m - (l - k) = n - k then ((n - k)! : ℝ) else 0) ≠ 0) :
    l - k ≤ m ∧ k ≤ n ∧ m + 2 * k = n + l := by
  have h1 : (m.descFactorial (l - k) : ℝ) ≠ 0 := fun h0 => h (by rw [h0]; ring)
  have h2 : (n.descFactorial k : ℝ) ≠ 0 := fun h0 => h (by rw [h0]; ring)
  have h3 : m - (l - k) = n - k := by
    by_contra hne; exact h (by simp [hne])
  have a1 : l - k ≤ m := by
    by_contra hlt; exact h1 (by rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp)
  have a2 : k ≤ n := by
    by_contra hlt; exact h2 (by rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp)
  exact ⟨a1, a2, by omega⟩

/-- **The selection rule**: `∫ Heₗ Heₘ Heₙ dγ = 0` unless `m + n + l = 2s` with `m, n, l ≤ s`. -/
theorem integral_aeval_hermite_mul_mul_eq_zero {l m n : ℕ}
    (h : ¬ ∃ s, m + n + l = 2 * s ∧ m ≤ s ∧ n ≤ s ∧ l ≤ s) :
    ∫ x, aeval x (hermite l) * (aeval x (hermite m) * aeval x (hermite n)) ∂γ = 0 := by
  rw [integral_aeval_hermite_mul_mul_eq_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_contra hne
  have hk' := Finset.mem_range.1 hk
  obtain ⟨a1, a2, a3⟩ := hermite_triple_term_ne_zero hk' hne
  exact h ⟨m + k, by omega, by omega, by omega, by omega⟩

/-- **The triple product integral of the Hermite polynomials**: for `m + n + l = 2s` with
`m, n, l ≤ s`, `∫ Heₗ Heₘ Heₙ dγ = l! m! n! / ((s − l)! (s − m)! (s − n)!)`. -/
theorem integral_aeval_hermite_mul_mul {l m n s : ℕ} (hs : m + n + l = 2 * s) (hm : m ≤ s)
    (hn : n ≤ s) (hl : l ≤ s) :
    ∫ x, aeval x (hermite l) * (aeval x (hermite m) * aeval x (hermite n)) ∂γ =
      (l ! * m ! * n ! : ℝ) / ((s - l)! * (s - m)! * (s - n)!) := by
  rw [integral_aeval_hermite_mul_mul_eq_sum, Finset.sum_eq_single (s - m)]
  · have hc : m - (l - (s - m)) = n - (s - m) := by omega
    simp only [hc, ↓reduceIte]
    rw [eq_div_iff (by positivity)]
    have c1 : l.choose (s - m) * (s - m)! * (l - (s - m))! = l ! :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have c2 : (m - (l - (s - m)))! * m.descFactorial (l - (s - m)) = m ! :=
      Nat.factorial_mul_descFactorial (by omega)
    have c3 : (n - (s - m))! * n.descFactorial (s - m) = n ! :=
      Nat.factorial_mul_descFactorial (by omega)
    rw [show l - (s - m) = s - n by omega, show m - (s - n) = s - l by omega] at *
    rw [show n - (s - m) = s - l by omega] at c3 ⊢
    rw [← c1, ← c2, ← c3]
    push_cast; ring
  · intro k hk hne
    by_contra h0
    obtain ⟨a1, a2, a3⟩ := hermite_triple_term_ne_zero (Finset.mem_range.1 hk) h0
    exact hne (by omega)
  · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))

/-- **The Hermite expansion of a polynomial**: `p = ∑_{l ≤ deg p} (∫ Heₗ p dγ / l!) Heₗ`. -/
theorem eval_eq_sum_hermite (p : ℝ[X]) (x : ℝ) :
    p.eval x = ∑ l ∈ Finset.range (p.natDegree + 1),
      (∫ y, aeval y (hermite l) * p.eval y ∂γ) / l ! * aeval x (hermite l) := by
  set d := p.natDegree
  set c : ℕ → ℝ := fun l => (∫ y, aeval y (hermite l) * p.eval y ∂γ) / (l ! : ℝ)
  set q : ℝ[X] := p - ∑ l ∈ Finset.range (d + 1), C (c l) * hermiteReal l
  have hqe : ∀ y, q.eval y = p.eval y - ∑ l ∈ Finset.range (d + 1), c l * aeval y (hermite l) :=
    fun y => by simp [q, eval_finsetSum, eval_hermiteReal]
  have hint : ∀ k l : ℕ, Integrable (fun y => aeval y (hermite k) * aeval y (hermite l)) γ :=
    fun k l => (memLp_aeval_gaussianReal _).integrable_mul (memLp_aeval_gaussianReal _)
  have hq : ∀ k, ∫ y, aeval y (hermite k) * q.eval y ∂γ = 0 := fun k => by
    simp_rw [hqe, mul_sub, Finset.mul_sum]
    have e : ∀ y l, aeval y (hermite k) * (c l * aeval y (hermite l)) =
        c l * (aeval y (hermite k) * aeval y (hermite l)) := fun y l => by ring
    simp_rw [e]
    have h1 : Integrable (fun y => aeval y (hermite k) * p.eval y) γ :=
      (memLp_aeval_gaussianReal _).integrable_mul (memLp_eval_gaussianReal p)
    rw [integral_sub h1 (integrable_finsetSum _ fun l _ => (hint k l).const_mul _),
      integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    simp_rw [integral_const_mul, integral_aeval_hermite_mul_aeval_hermite_gaussianReal,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hk : k ∈ Finset.range (d + 1)
    · simp only [hk, ↓reduceIte]
      simp only [c]
      have : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
      ring
    · simp only [hk, ↓reduceIte, sub_zero]
      exact integral_aeval_hermite_mul_eval_eq_zero (by rw [Finset.mem_range] at hk; omega)
  have hae := ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero (memLp_eval_gaussianReal q) hq
  have hae' : (fun y => q.eval y) =ᵐ[volume] fun _ => 0 :=
    hae.filter_mono (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))).ae_le
  have h0 := congrFun ((Continuous.ae_eq_iff_eq volume (Polynomial.continuous q) continuous_const).1
    hae') x
  rw [hqe] at h0
  simp only [c] at h0
  linarith

/-- **The linearization formula**: `Heₘ Heₙ = ∑_{k ≤ min(m, n)} C(m, k) C(n, k) k! Heₘ₊ₙ₋₂ₖ`. -/
theorem aeval_hermite_mul_aeval_hermite (m n : ℕ) (x : ℝ) :
    aeval x (hermite m) * aeval x (hermite n) = ∑ k ∈ Finset.range (min m n + 1),
      (m.choose k : ℝ) * n.choose k * k ! * aeval x (hermite (m + n - 2 * k)) := by
  set p := hermiteReal m * hermiteReal n
  have hpe : ∀ y, p.eval y = aeval y (hermite m) * aeval y (hermite n) := fun y => by
    simp [p, eval_hermiteReal]
  have hdeg : p.natDegree = m + n := by
    rw [natDegree_mul (hermiteReal_ne_zero m) (hermiteReal_ne_zero n), natDegree_hermiteReal,
      natDegree_hermiteReal]
  rw [← hpe, eval_eq_sum_hermite, hdeg]
  simp_rw [hpe]
  have hinj : Set.InjOn (fun k : ℕ => m + n - 2 * k) (Finset.range (min m n + 1) : Set ℕ) :=
    fun a ha b hb h => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      simp only at h; omega
  have himg : (Finset.range (min m n + 1)).image (fun k => m + n - 2 * k) ⊆
      Finset.range (m + n + 1) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset himg (fun l hl hl' => ?_), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m ∧ k ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [integral_aeval_hermite_mul_mul (s := m + n - k) (by omega) (by omega) (by omega) (by omega),
      show m + n - k - (m + n - 2 * k) = k by omega, show m + n - k - m = n - k by omega,
      show m + n - k - n = m - k by omega]
    congr 1
    have c1 := Nat.choose_mul_factorial_mul_factorial hk'.1
    have c2 := Nat.choose_mul_factorial_mul_factorial hk'.2
    have h1 : ((m + n - 2 * k) ! : ℝ) ≠ 0 := by positivity
    have h2 : (k ! : ℝ) ≠ 0 := by positivity
    have h3 : ((n - k) ! : ℝ) ≠ 0 := by positivity
    have h4 : ((m - k) ! : ℝ) ≠ 0 := by positivity
    rw [div_div, div_eq_iff (by positivity)]
    rw [← c1, ← c2]
    push_cast; ring
  · rw [integral_aeval_hermite_mul_mul_eq_zero, zero_div, zero_mul]
    rintro ⟨s, h1, h2, h3, h4⟩
    refine hl' (Finset.mem_image.2 ⟨m + n - s, ?_, by omega⟩)
    rw [Finset.mem_range]; omega

/-- The Hermite expansion over any range `N > deg p`. -/
theorem eval_eq_sum_hermite_of_lt {p : ℝ[X]} {N : ℕ} (hN : p.natDegree < N) (x : ℝ) :
    p.eval x = ∑ l ∈ Finset.range N,
      (∫ y, aeval y (hermite l) * p.eval y ∂γ) / (l ! : ℝ) * aeval x (hermite l) := by
  rw [eval_eq_sum_hermite]
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun l hl hl' => ?_
  rw [integral_aeval_hermite_mul_eval_eq_zero (by simp at hl'; omega), zero_div, zero_mul]

/-- Parseval for a polynomial: `∫ p² dγ = ∑_{l < N} l! cₗ²`, `cₗ = ∫ Heₗ p dγ / l!`. -/
theorem integral_eval_sq_eq_sum {p : ℝ[X]} {N : ℕ} (hN : p.natDegree < N) :
    ∫ y, p.eval y ^ 2 ∂γ = ∑ l ∈ Finset.range N,
      (l ! : ℝ) * ((∫ y, aeval y (hermite l) * p.eval y ∂γ) / (l ! : ℝ)) ^ 2 := by
  have e : ∀ y, p.eval y ^ 2 = ∑ l ∈ Finset.range N,
      (∫ z, aeval z (hermite l) * p.eval z ∂γ) / (l ! : ℝ) * (aeval y (hermite l) * p.eval y) :=
    fun y => by
    rw [sq]
    nth_rewrite 1 [eval_eq_sum_hermite_of_lt hN y]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  have hI : ∀ l ∈ Finset.range N, Integrable (fun y =>
      (∫ z, aeval z (hermite l) * p.eval z ∂γ) / (l ! : ℝ) * (aeval y (hermite l) * p.eval y)) γ :=
    fun l _ => ((memLp_aeval_gaussianReal _).integrable_mul (memLp_eval_gaussianReal p)).const_mul _
  rw [integral_finsetSum _ hI]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  have : (l ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The extremal property of the Christoffel function**: for `deg p < n` and `p(x) = 1`,
`∫ p² dγ ≥ 1/Kₙ(x, x)`, `Kₙ(x, x) = ∑_{k < n} Heₖ(x)²/k!`; that is,
`1 ≤ (∫ p² dγ) Kₙ(x, x)`, by Cauchy–Schwarz on the Hermite coefficients. -/
theorem one_le_integral_sq_mul_christoffel {p : ℝ[X]} {n : ℕ} (hn : p.natDegree < n) {x : ℝ}
    (hx : p.eval x = 1) :
    1 ≤ (∫ y, p.eval y ^ 2 ∂γ) * ∑ k ∈ Finset.range n, aeval x (hermite k) ^ 2 / (k ! : ℝ) := by
  set c : ℕ → ℝ := fun l => (∫ y, aeval y (hermite l) * p.eval y ∂γ) / (l ! : ℝ)
  have h1 := eval_eq_sum_hermite_of_lt hn x
  rw [hx] at h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun l => c l * √(l ! : ℝ))
    (fun l => aeval x (hermite l) / √(l ! : ℝ))
  have e1 : ∀ l : ℕ, c l * √(l ! : ℝ) * (aeval x (hermite l) / √(l ! : ℝ)) = c l * aeval x (hermite l) :=
    fun l => by
    have : 0 < √(l ! : ℝ) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have e2 : ∀ l : ℕ, (c l * √(l ! : ℝ)) ^ 2 = (l ! : ℝ) * c l ^ 2 := fun l => by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have e3 : ∀ l : ℕ, (aeval x (hermite l) / √(l ! : ℝ)) ^ 2 = aeval x (hermite l) ^ 2 / (l ! : ℝ) :=
    fun l => by rw [div_pow, Real.sq_sqrt (by positivity)]
  simp_rw [e1, e2, e3] at hcs
  rw [integral_eval_sq_eq_sum hn]
  calc (1 : ℝ) = (∑ l ∈ Finset.range n, c l * aeval x (hermite l)) ^ 2 := by rw [← h1]; ring
    _ ≤ _ := hcs

/-- **The minimizer**: `p = Kₙ(x, ·)/Kₙ(x, x)` has degree `< n`, `p(x) = 1` and
`(∫ p² dγ) Kₙ(x, x) = 1`, so the bound of `one_le_integral_sq_mul_christoffel` is attained. -/
theorem exists_integral_sq_mul_christoffel_eq_one {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∃ p : ℝ[X], p.natDegree < n ∧ p.eval x = 1 ∧
      (∫ y, p.eval y ^ 2 ∂γ) * ∑ k ∈ Finset.range n, aeval x (hermite k) ^ 2 / (k ! : ℝ) = 1 := by
  set K := ∑ k ∈ Finset.range n, aeval x (hermite k) ^ 2 / (k ! : ℝ)
  have hK : 0 < K := by
    refine lt_of_lt_of_le (by simp : (0 : ℝ) < aeval x (hermite 0) ^ 2 / (0 ! : ℝ))
      (Finset.single_le_sum (f := fun k => aeval x (hermite k) ^ 2 / (k ! : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.2 hn))
  set a : ℕ → ℝ := fun k => aeval x (hermite k) / ((k ! : ℝ) * K)
  set p : ℝ[X] := ∑ k ∈ Finset.range n, C (a k) * hermiteReal k
  have hpe : ∀ y, p.eval y = ∑ k ∈ Finset.range n, a k * aeval y (hermite k) := fun y => by
    simp [p, eval_finsetSum, eval_hermiteReal]
  have hdeg : p.natDegree < n := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun k hk => ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_hermiteReal]; rw [Finset.mem_range] at hk; omega
  have hcoef : ∀ l ∈ Finset.range n, ∫ y, aeval y (hermite l) * p.eval y ∂γ = aeval x (hermite l) / K :=
    fun l hl => by
    simp_rw [hpe, Finset.mul_sum]
    have e : ∀ y k, aeval y (hermite l) * (a k * aeval y (hermite k)) =
        a k * (aeval y (hermite l) * aeval y (hermite k)) := fun y k => by ring
    simp_rw [e]
    have hI : ∀ k ∈ Finset.range n, Integrable (fun y =>
        a k * (aeval y (hermite l) * aeval y (hermite k))) γ := fun k _ =>
      ((memLp_aeval_gaussianReal _).integrable_mul (memLp_aeval_gaussianReal _)).const_mul _
    rw [integral_finsetSum _ hI]
    simp_rw [integral_const_mul, integral_aeval_hermite_mul_aeval_hermite_gaussianReal, mul_ite,
      mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [hl, ↓reduceIte]
    simp only [a]
    have : (l ! : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨p, hdeg, ?_, ?_⟩
  · rw [hpe]
    simp only [a]
    rw [← mul_div_cancel_left₀ (1 : ℝ) hK.ne', mul_one]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (k ! : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [integral_eval_sq_eq_sum hdeg, Finset.sum_congr rfl fun l hl => by rw [hcoef l hl]]
    rw [Finset.sum_mul]
    have e : ∀ l : ℕ, (l ! : ℝ) * (aeval x (hermite l) / K / (l ! : ℝ)) ^ 2 * K =
        aeval x (hermite l) ^ 2 / (l ! : ℝ) / K := fun l => by
      have : (l ! : ℝ) ≠ 0 := by positivity
      field_simp
    simp_rw [e]
    rw [← Finset.sum_div, div_self hK.ne']

/-- A real polynomial with `∫ q² dγ = 0` is zero. -/
theorem eq_zero_of_integral_eval_sq_eq_zero {q : ℝ[X]} (h : ∫ x, q.eval x ^ 2 ∂γ = 0) : q = 0 := by
  have hint : Integrable (fun x => q.eval x ^ 2) γ :=
    (integrable_eval_gaussianReal (q ^ 2)).congr (ae_of_all _ fun x => eval_pow 2)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 h
  have hae' : (fun x => q.eval x ^ 2) =ᵐ[volume] fun _ => 0 :=
    hae.filter_mono (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))).ae_le
  have h0 := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 hae'
  refine Polynomial.funext fun x => ?_
  have := congrFun h0 x
  simpa using this

/-- `p − Heₙ` has degree `< n` for monic `p ≠ Heₙ` of degree `n`. -/
theorem natDegree_sub_hermiteReal_lt {p : ℝ[X]} {n : ℕ} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hne : p ≠ hermiteReal n) : (p - hermiteReal n).natDegree < n := by
  have hH : (hermiteReal n).Monic := (hermite_monic n).map _
  have hsub : p - hermiteReal n ≠ 0 := sub_ne_zero.2 hne
  have hdd : p.degree = (hermiteReal n).degree := by
    rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hH.ne_zero, hdeg, natDegree_hermiteReal]
  have hd : (p - hermiteReal n).degree < p.degree :=
    degree_sub_lt_left hdd hp.ne_zero (by rw [hp.leadingCoeff, hH.leadingCoeff])
  rw [degree_eq_natDegree hp.ne_zero, hdeg] at hd
  exact (natDegree_lt_iff_degree_lt hsub).2 hd

/-- **`Heₙ` is the only monic polynomial of degree `n` orthogonal to the lower degrees**. -/
theorem eq_hermiteReal_of_monic_of_orthogonal {p : ℝ[X]} {n : ℕ} (hp : p.Monic)
    (hdeg : p.natDegree = n)
    (horth : ∀ q : ℝ[X], q.natDegree < n → ∫ x, p.eval x * q.eval x ∂γ = 0) :
    p = hermiteReal n := by
  by_contra hne
  set q := p - hermiteReal n
  have hq := natDegree_sub_hermiteReal_lt hp hdeg hne
  have h1 := horth q hq
  have h2 : ∫ x, (hermiteReal n).eval x * q.eval x ∂γ = 0 := by
    simp_rw [eval_hermiteReal]; exact integral_aeval_hermite_mul_eval_eq_zero hq
  have h3 : ∫ x, q.eval x ^ 2 ∂γ = 0 := by
    have e : ∀ x, q.eval x ^ 2 = p.eval x * q.eval x - (hermiteReal n).eval x * q.eval x :=
      fun x => by simp only [q, eval_sub]; ring
    simp_rw [e]
    rw [integral_sub ((integrable_eval_gaussianReal (p * q)).congr (ae_of_all _ fun x => eval_mul))
      ((integrable_eval_gaussianReal (hermiteReal n * q)).congr (ae_of_all _ fun x => eval_mul)),
      h1, h2, sub_zero]
  exact sub_ne_zero.2 hne (eq_zero_of_integral_eval_sq_eq_zero h3)

/-- **The extremal property of `Heₙ`**: every monic `p` of degree `n` has `∫ p² dγ ≥ n!`, with
equality only for `p = Heₙ`. -/
theorem factorial_le_integral_eval_sq_of_monic {p : ℝ[X]} {n : ℕ} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    (n ! : ℝ) ≤ ∫ x, p.eval x ^ 2 ∂γ ∧ ((n ! : ℝ) = ∫ x, p.eval x ^ 2 ∂γ → p = hermiteReal n) := by
  set q := p - hermiteReal n
  have hH : ∫ x, (hermiteReal n).eval x ^ 2 ∂γ = n ! := by
    simp_rw [eval_hermiteReal, sq]
    rw [integral_aeval_hermite_mul_aeval_hermite_gaussianReal]; simp
  have hcross : ∫ x, (hermiteReal n).eval x * q.eval x ∂γ = 0 := by
    by_cases hne : p = hermiteReal n
    · simp [q, hne]
    · simp_rw [eval_hermiteReal]
      exact integral_aeval_hermite_mul_eval_eq_zero (natDegree_sub_hermiteReal_lt hp hdeg hne)
  have hsplit : ∫ x, p.eval x ^ 2 ∂γ = n ! + ∫ x, q.eval x ^ 2 ∂γ := by
    have e : ∀ x, p.eval x ^ 2 = (hermiteReal n).eval x ^ 2 +
        (2 * ((hermiteReal n).eval x * q.eval x) + q.eval x ^ 2) := fun x => by
      simp only [q, eval_sub]; ring
    have i1 : Integrable (fun x => (hermiteReal n).eval x ^ 2) γ :=
      (integrable_eval_gaussianReal (hermiteReal n ^ 2)).congr (ae_of_all _ fun x => eval_pow 2)
    have i2 : Integrable (fun x => 2 * ((hermiteReal n).eval x * q.eval x)) γ :=
      ((integrable_eval_gaussianReal (hermiteReal n * q)).congr
        (ae_of_all _ fun x => eval_mul)).const_mul 2
    have i3 : Integrable (fun x => q.eval x ^ 2) γ :=
      (integrable_eval_gaussianReal (q ^ 2)).congr (ae_of_all _ fun x => eval_pow 2)
    simp_rw [e]
    have i23 : Integrable (fun x => 2 * ((hermiteReal n).eval x * q.eval x) + q.eval x ^ 2) γ :=
      i2.add i3
    rw [integral_add i1 i23, integral_add i2 i3, integral_const_mul, hcross, hH]
    ring
  have hq0 : 0 ≤ ∫ x, q.eval x ^ 2 ∂γ := integral_nonneg fun x => sq_nonneg _
  refine ⟨by rw [hsplit]; linarith, fun heq => ?_⟩
  have : ∫ x, q.eval x ^ 2 ∂γ = 0 := by linarith
  exact sub_eq_zero.1 (eq_zero_of_integral_eval_sq_eq_zero this)

/-- **The Gaussian Markov–Bernstein inequality**: `∫ p′² dγ ≤ n ∫ p² dγ` for real polynomials of
degree `≤ n`; in Hermite coefficients `aₖ = ∫ Heₖ p dγ`, `∫ p² dγ = ∑ aₖ²/k!` and
`∫ p′² dγ = ∑ k aₖ²/k!`. -/
theorem integral_eval_derivative_sq_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    ∫ x, (derivative p).eval x ^ 2 ∂γ ≤ n * ∫ x, p.eval x ^ 2 ∂γ := by
  have hdeg' : (derivative p).natDegree < n + 1 :=
    lt_of_le_of_lt (natDegree_derivative_le p) (by omega)
  rw [integral_eval_sq_eq_sum hdeg', integral_eval_sq_eq_sum (N := n + 1) (by omega),
    Finset.mul_sum]
  -- `∫ Heₖ p′ dγ = ∫ Heₖ₊₁ p dγ`
  have hc : ∀ k, ∫ x, aeval x (hermite k) * (derivative p).eval x ∂γ =
      ∫ x, aeval x (hermite (k + 1)) * p.eval x ∂γ := fun k => by
    rw [integral_aeval_hermite_mul_eval, integral_aeval_hermite_mul_eval,
      Function.iterate_succ_apply]
  simp_rw [hc]
  -- shift the right-hand sum and compare termwise
  rw [Finset.sum_range_succ' (fun l => (n : ℝ) * ((l ! : ℝ) *
    ((∫ x, aeval x (hermite l) * p.eval x ∂γ) / (l ! : ℝ)) ^ 2))]
  have hlast : (∫ x, aeval x (hermite (n + 1)) * p.eval x ∂γ) = 0 :=
    integral_aeval_hermite_mul_eval_eq_zero (by omega)
  rw [Finset.sum_range_succ, hlast]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk => ?_) (by positivity)
  rw [Finset.mem_range] at hk
  have hk1 : (k ! : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 1) ! : ℝ) = (k + 1) * k ! := by rw [Nat.factorial_succ]; push_cast; ring
  rw [hk2]
  have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
  have hsq := sq_nonneg (∫ x, aeval x (hermite (k + 1)) * p.eval x ∂γ)
  field_simp
  exact mul_le_mul_of_nonneg_left hkn hsq

end TripleProduct

section Rotation

open MeasureTheory ProbabilityTheory Real
open scoped Nat

local notation "γ" => gaussianReal 0 1

/-- The chain rule for an affine substitution: `(p(a x + c))⁽ᵏ⁾ = aᵏ p⁽ᵏ⁾(a x + c)`. -/
theorem iterate_derivative_comp_affine (p : ℝ[X]) (a c : ℝ) (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C c)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C c) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    have hq : derivative (C a * X + C c) = C a := by simp
    rw [hq, iterate_derivative_C_mul, ih, ← mul_assoc, ← C_mul, pow_succ, mul_comm (a ^ k) a]

/-- Mehler's integral in the other variable: `∫ Heⱼ(a x + b y) dγ(x) = bʲ Heⱼ(y)` for
`0 < b ≤ 1`, `a = √(1 − b²)`. -/
theorem integral_aeval_hermite_affine {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (y : ℝ) (j : ℕ) :
    ∫ x, aeval (√(1 - b ^ 2) * x + b * y) (hermite j) ∂γ = b ^ j * aeval y (hermite j) := by
  set t := -Real.log b
  have ht : 0 ≤ t := by simp only [t]; linarith [Real.log_nonpos hb0.le hb1]
  have he : rexp (-t) = b := by simp only [t, neg_neg]; exact Real.exp_log hb0
  have hp : ∀ m : ℕ, rexp (-(m * t)) = b ^ m := fun m => by
    rw [← he, ← Real.exp_nat_mul]; congr 1; ring
  have h := integral_aeval_hermite_mehler ht y j
  rw [he, show rexp (-(2 * t)) = b ^ 2 by exact_mod_cast hp 2, hp j] at h
  rw [← h]
  congr 1; funext x; rw [add_comm]

/-- **The rotation formula for the Hermite polynomials**: for `0 < b ≤ 1` and `a = √(1 − b²)`,
`Heₙ(a x + b y) = ∑_k C(n, k) aᵏ bⁿ⁻ᵏ Heₖ(x) Heₙ₋ₖ(y)`, from the Hermite expansion in `x`. -/
theorem aeval_hermite_rotation {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (n : ℕ) (x y : ℝ) :
    aeval (√(1 - b ^ 2) * x + b * y) (hermite n) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * √(1 - b ^ 2) ^ k * b ^ (n - k) * aeval x (hermite k) *
        aeval y (hermite (n - k)) := by
  set a := √(1 - b ^ 2)
  set f : ℝ[X] := (hermiteReal n).comp (C a * X + C (b * y))
  have hf : ∀ z, f.eval z = aeval (a * z + b * y) (hermite n) := fun z => by
    simp [f, eval_hermiteReal]
  have hdeg : f.natDegree < n + 1 := by
    refine lt_of_le_of_lt (natDegree_comp_le) ?_
    rw [natDegree_hermiteReal]
    have : (C a * X + C (b * y)).natDegree ≤ 1 := natDegree_linear_le
    nlinarith
  rw [← hf, eval_eq_sum_hermite_of_lt hdeg]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
  rw [integral_aeval_hermite_mul_eval, iterate_derivative_comp_affine,
    iterate_derivative_hermiteReal]
  have e : ∀ z, ((C (a ^ k)) * ((((n.descFactorial k : ℕ) : ℝ[X]) * hermiteReal (n - k)).comp
      (C a * X + C (b * y)))).eval z =
      a ^ k * (n.descFactorial k : ℝ) * aeval (a * z + b * y) (hermite (n - k)) := fun z => by
    simp [eval_hermiteReal]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_aeval_hermite_affine hb0 hb1, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The Hermite polynomials of correlated Gaussians**: for `0 ≤ ρ < 1`,
`∫∫ Heₘ(x) Heₙ(ρ x + √(1 − ρ²) z) dγ(z) dγ(x) = δₘₙ n! ρⁿ`, by the rotation formula. -/
theorem integral_aeval_hermite_mul_correlated {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (m n : ℕ) :
    ∫ x, aeval x (hermite m) * ∫ z, aeval (ρ * x + √(1 - ρ ^ 2) * z) (hermite n) ∂γ ∂γ =
      if m = n then (n ! : ℝ) * ρ ^ n else 0 := by
  set b := √(1 - ρ ^ 2)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by nlinarith)
  have hb1 : b ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hρ : √(1 - b ^ 2) = ρ := by
    rw [Real.sq_sqrt (by nlinarith), show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring, Real.sqrt_sq h0]
  -- the inner integral: `∫ Heₙ(ρ x + b z) dγ(z) = ρⁿ Heₙ(x)`
  have hin : ∀ x, ∫ z, aeval (ρ * x + b * z) (hermite n) ∂γ = ρ ^ n * aeval x (hermite n) := fun x => by
    have hrot : ∀ z, aeval (ρ * x + b * z) (hermite n) = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ρ ^ k * b ^ (n - k) * aeval x (hermite k) * aeval z (hermite (n - k)) :=
      fun z => by rw [← hρ]; exact aeval_hermite_rotation hb0 hb1 n x z
    simp_rw [hrot]
    rw [integral_finsetSum _ fun k _ => (integrable_aeval_gaussianReal _).const_mul _]
    have h0' : ∀ j, ∫ z, aeval z (hermite j) ∂γ = if j = 0 then 1 else 0 := fun j => by
      have := integral_aeval_hermite_mul_aeval_hermite_gaussianReal j 0
      simp only [hermite_zero, map_one, mul_one, Nat.factorial_zero, Nat.cast_one] at this
      exact this
    simp_rw [integral_const_mul, h0']
    rw [Finset.sum_eq_single n (fun k hk hkn => by
      have := Finset.mem_range.1 hk; simp [show n - k ≠ 0 by omega]) (by simp)]
    simp
  simp_rw [hin]
  have e : ∀ x, aeval x (hermite m) * (ρ ^ n * aeval x (hermite n)) =
      ρ ^ n * (aeval x (hermite m) * aeval x (hermite n)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_aeval_hermite_mul_aeval_hermite_gaussianReal]
  split_ifs with h
  · subst h; ring
  · simp

end Rotation

end ClassicalAnalysis
