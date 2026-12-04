/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomial
public import ClassicalAnalysis.Gegenbauer.WeightedIntegral

/-!
# The Jacobi polynomials on the real line

Clifford-free.  [BDeSS06d, §3] (preprint, p. 14) recalls the classical Jacobi polynomials
`P_n^{(a,b)}`, `a, b > −1`, on `(−1, 1)`; this file proves each of its statements for the explicit
sum `jacobiP` of `JacobiPolynomial.lean`.

* `jacobiP_eq_rodrigues` — **Rodrigues' formula**
  `P_n^{(a,b)}(x) = (−1)ⁿ/(n! 2ⁿ) (1 − x)^{−a}(1 + x)^{−b} dⁿ/dxⁿ[(1 − x)^{a+n}(1 + x)^{b+n}]`,
  from the Leibniz rule for `(1 − x)^A (1 + x)^B`.
* `integral_jacobiP_mul_jacobiP_eq` — **the orthogonality relation** in the printed form
  `∫_{−1}^{1} P_n P_m (1 − x)^a (1 + x)^b dx = Γ(a + n + 1)Γ(b + n + 1)/(n! Γ(a + b + n + 1)) ·
  2^{a+b+1}/(a + b + 2n + 1) δ_{nm}`, for `a + b + 2n + 1 ≠ 0`; `integral_jacobiP_mul_jacobiP` is
  the form without that hypothesis.  The proof computes the moments
  `∫ (1 − x)^a (1 + x)^b ((1 + x)/2)^k P_n` (`integral_jacobiWeight_mul_pow_mul_jacobiP`) from the
  Beta integral on `[−1, 1]` and an `n`-th forward difference of `(b + i + 1)_k`.
* `jacobiHilbertBasis` — **the orthogonal basis**: the normalized `P_n^{(a,b)}/√h_n` form a Hilbert
  basis of `L²((−1, 1), (1 − x)^a (1 + x)^b dx)` (`jacobiMeasure`), by Weierstrass
  (`span_jacobiLp_closure_eq_top`).
* `jacobiP_recurrence` — **the recurrence relation**
  `2n(a + b + n)(a + b + 2n − 2) P_n = [(a + b + 2n − 2)₃ x + (a² − b²)(a + b + 2n − 1)] P_{n−1}
  − 2(a + n − 1)(b + n − 1)(a + b + 2n) P_{n−2}`, `n ≥ 2`, coefficientwise in the homogeneous form
  `∑_{i+j=n} C(n + a, i) C(n + b, j) uⁱ vʲ`, `u = (x + 1)/2`, `v = (x − 1)/2`
  (`add_mul_sum_jacobiHomogeneous`).
* `jacobiP_eval_neg` — **the symmetry** `P_n^{(a,b)}(−x) = (−1)ⁿ P_n^{(b,a)}(x)`.
* **The special cases**: Gegenbauer `C_n^μ = (2μ)_n/(μ + 1/2)_n P_n^{(μ−1/2, μ−1/2)}`
  (`gegenbauerPolynomial_eq_jacobiP`), Legendre `P_n^{(0,0)} = C_n^{1/2}` (`jacobiP_zero_zero`),
  Chebyshev `T_n = n!/(1/2)_n P_n^{(−1/2,−1/2)}` (`chebyshev_T_eq_jacobiP`).

## Conventions

The paper's "Gegenbauer polynomials (`a = b = α`)" is a loose reading: `C_n^μ` is a constant
multiple of `P_n^{(μ−1/2, μ−1/2)}`; the constants are proved here.  The printed norm has the
quotient `Γ(a + b + n + 1)(a + b + 2n + 1)` in the denominator, which vanishes only at `n = 0`,
`a + b = −1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Set Filter Topology MeasureTheory
open scoped fwdDiff ENNReal NNReal InnerProductSpace

namespace ClassicalAnalysis

/-! ### The coefficients -/

/-- The product `(X + 1)^i (X − 1)^j` is monic of degree `i + j`. -/
theorem monic_X_add_one_pow_mul_X_sub_one_pow (i j : ℕ) :
    ((X + C 1 : ℝ[X]) ^ i * (X - C 1) ^ j).Monic :=
  ((monic_X_add_C 1).pow i).mul ((monic_X_sub_C 1).pow j)

theorem natDegree_X_add_one_pow_mul_X_sub_one_pow (i j : ℕ) :
    ((X + C 1 : ℝ[X]) ^ i * (X - C 1) ^ j).natDegree = i + j := by
  rw [((monic_X_add_C 1).pow i).natDegree_mul ((monic_X_sub_C 1).pow j), natDegree_pow,
    natDegree_pow, natDegree_X_add_C, natDegree_X_sub_C, mul_one, mul_one]

/-- The summands of `P_n^{(a,b)}` as constant multiples of `(X + 1)^i (X − 1)^j`. -/
theorem jacobiP_eq_sum (n : ℕ) (a b : ℝ) :
    jacobiP n a b = ∑ q ∈ antidiagonal n,
      C (Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 / 2 ^ n) *
        ((X + C 1) ^ q.1 * (X - C 1) ^ q.2) := by
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨i, j⟩ := q
  rw [← mem_antidiagonal.mp hq, C_1, mul_pow, mul_pow, pow_add]
  have hc : C (Ring.choose (((i + j : ℕ) : ℝ) + a) i * Ring.choose (((i + j : ℕ) : ℝ) + b) j /
      (2 ^ i * 2 ^ j)) = C (Ring.choose (((i + j : ℕ) : ℝ) + a) i *
        Ring.choose (((i + j : ℕ) : ℝ) + b) j) * C (1 / 2) ^ i * C (1 / 2) ^ j := by
    rw [← C_pow, ← C_pow, ← C_mul, ← C_mul]
    congr 1
    rw [one_div, inv_pow, inv_pow]
    field_simp
  rw [hc]
  ring

/-- `P_n^{(a,b)}` has degree at most `n`. -/
theorem natDegree_jacobiP_le (n : ℕ) (a b : ℝ) : (jacobiP n a b).natDegree ≤ n := by
  rw [jacobiP_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun q hq => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_add_one_pow_mul_X_sub_one_pow, mem_antidiagonal.mp hq]

/-- **The top coefficient** `(2n + a + b choose n)/2^n` of `P_n^{(a,b)}`, by Chu–Vandermonde. -/
theorem coeff_jacobiP_self (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).coeff n = Ring.choose (2 * n + a + b) n / 2 ^ n := by
  rw [jacobiP_eq_sum, finsetSum_coeff]
  have h : ∀ q ∈ antidiagonal n, (C (Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 / 2 ^ n) *
      ((X + C 1) ^ q.1 * (X - C 1) ^ q.2)).coeff n =
        Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 / 2 ^ n := fun q hq => by
    rw [coeff_C_mul, ← mem_antidiagonal.mp hq, ← natDegree_X_add_one_pow_mul_X_sub_one_pow,
      (monic_X_add_one_pow_mul_X_sub_one_pow _ _).coeff_natDegree, mul_one]
  rw [sum_congr rfl h, ← sum_div]
  congr 1
  rw [show 2 * (n : ℝ) + a + b = (n + a) + (n + b) by ring,
    Ring.add_choose_eq _ (Commute.all _ _)]

/-- **The top coefficient in the paper's form** `(a + b + n + 1)_n/(2^n n!)`. -/
theorem coeff_jacobiP_self_eq_ascPochhammer (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).coeff n =
      (ascPochhammer ℝ n).eval (a + b + n + 1) / (2 ^ n * n.factorial) := by
  have h := descPochhammer_eval_eq_ascPochhammer ℝ (2 * (n : ℝ) + a + b) n
  rw [show 2 * (n : ℝ) + a + b - n + 1 = a + b + n + 1 by ring, ← ringChoose_mul_factorial] at h
  rw [coeff_jacobiP_self, ← h]
  field_simp

/-- `P_n^{(a,b)}(1) = (n + a choose n)`. -/
theorem jacobiP_eval_one (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).eval 1 = Ring.choose (n + a) n := by
  rw [jacobiP_eval, sum_eq_single (n, 0)]
  · norm_num
  · rintro ⟨i, j⟩ hq hne
    have hj : j ≠ 0 := by
      rintro rfl
      have h := mem_antidiagonal.mp hq
      simp only [add_zero] at h
      exact hne (by rw [h])
    simp [zero_pow hj]
  · intro h
    exact absurd (by simp) h

/-- `P_n^{(a,b)}(−1) = (−1)^n (n + b choose n)`. -/
theorem jacobiP_eval_neg_one (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).eval (-1) = (-1) ^ n * Ring.choose (n + b) n := by
  rw [jacobiP_eval, sum_eq_single (0, n)]
  · norm_num [mul_comm]
  · rintro ⟨i, j⟩ hq hne
    have hi : i ≠ 0 := by
      rintro rfl
      have h := mem_antidiagonal.mp hq
      simp only [zero_add] at h
      exact hne (by rw [h])
    simp [zero_pow hi]
  · intro h
    exact absurd (by simp) h

/-! ### The symmetry -/

/-- **The symmetry** [BDeSS06d, §3] (preprint, p. 14): `P_n^{(a,b)}(−x) = (−1)^n P_n^{(b,a)}(x)`,
for every real `a`, `b`. -/
theorem jacobiP_eval_neg (n : ℕ) (a b x : ℝ) :
    (jacobiP n a b).eval (-x) = (-1) ^ n * (jacobiP n b a).eval x := by
  rw [jacobiP_eval, jacobiP_eval, mul_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨i, j⟩ := q
  rw [← mem_antidiagonal.mp hq]
  simp only [Prod.swap_prod_mk]
  rw [show (-x + 1) / 2 = -1 * ((x - 1) / 2) by ring,
    show (-x - 1) / 2 = -1 * ((x + 1) / 2) by ring, mul_pow, mul_pow, pow_add, add_comm i j]
  ring

/-- The symmetry as a polynomial identity: `P_n^{(a,b)}(−X) = (−1)^n P_n^{(b,a)}`. -/
theorem jacobiP_comp_neg_X (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).comp (-X) = C ((-1) ^ n) * jacobiP n b a := by
  refine Polynomial.funext fun x => ?_
  rw [eval_comp, eval_neg, eval_X, jacobiP_eval_neg, eval_mul, eval_C]

/-! ### Rodrigues' formula -/

/-- **The derivatives of `(1 − x)^A (1 + x)^B`** on `(−1, 1)`, for every real `A`, `B` (Leibniz):
`d^k/dx^k [(1 − x)^A (1 + x)^B] = k! ∑_{i+j=k} (−1)^i (A choose i)(B choose j)
(1 − x)^{A−i} (1 + x)^{B−j}`. -/
theorem iteratedDeriv_one_sub_rpow_mul_one_add_rpow (A B : ℝ) (k : ℕ) :
    EqOn (iteratedDeriv k fun x : ℝ => (1 - x) ^ A * (1 + x) ^ B)
      (fun x => k.factorial * ∑ p ∈ antidiagonal k, (-1) ^ p.1 * Ring.choose A p.1 *
        Ring.choose B p.2 * ((1 - x) ^ (A - p.1) * (1 + x) ^ (B - p.2))) (Ioo (-1) 1) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have hev : (iteratedDeriv k fun x : ℝ => (1 - x) ^ A * (1 + x) ^ B) =ᶠ[𝓝 x] _ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) ih
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hterm : ∀ p : ℕ × ℕ, HasDerivAt
          (fun y : ℝ => (1 - y) ^ (A - p.1) * (1 + y) ^ (B - p.2))
          (-(A - p.1) * ((1 - x) ^ (A - p.1 - 1) * (1 + x) ^ (B - p.2)) +
            (B - p.2) * ((1 - x) ^ (A - p.1) * (1 + x) ^ (B - p.2 - 1))) x := by
        intro p
        have e1 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := A - p.1) (Or.inl h1.ne')
        have e2 := ((hasDerivAt_id x).const_add 1).rpow_const (p := B - p.2) (Or.inl h2.ne')
        have e := e1.fun_mul e2
        simp only [id] at e
        convert e using 1
        ring

      have hsum := (HasDerivAt.fun_sum (u := antidiagonal k) fun p _ =>
        (hterm p).const_mul ((-1) ^ p.1 * Ring.choose A p.1 * Ring.choose B p.2)).const_mul
          (k.factorial : ℝ)
      rw [hsum.deriv]
      set W : ℕ × ℕ → ℝ := fun p => (-1) ^ p.1 * Ring.choose A p.1 * Ring.choose B p.2 *
        ((1 - x) ^ (A - p.1) * (1 + x) ^ (B - p.2)) with hW
      have key : ∀ q ∈ antidiagonal k, (-1) ^ q.1 * Ring.choose A q.1 * Ring.choose B q.2 *
          (-(A - q.1) * ((1 - x) ^ (A - q.1 - 1) * (1 + x) ^ (B - q.2)) +
            (B - q.2) * ((1 - x) ^ (A - q.1) * (1 + x) ^ (B - q.2 - 1))) =
          ((q.1 + 1 : ℕ) : ℝ) * W (q.1 + 1, q.2) + ((q.2 + 1 : ℕ) : ℝ) * W (q.1, q.2 + 1) := by
        rintro ⟨i, j⟩ _
        simp only [hW]
        have hi := succ_mul_ringChoose_succ A i
        have hj := succ_mul_ringChoose_succ B j
        have ei : A - ((i + 1 : ℕ) : ℝ) = A - i - 1 := by push_cast; ring
        have ej : B - ((j + 1 : ℕ) : ℝ) = B - j - 1 := by push_cast; ring
        rw [ei, ej]
        push_cast
        linear_combination (-1) ^ i * Ring.choose B j * ((1 - x) ^ (A - i - 1) * (1 + x) ^ (B - j)) *
            hi - (-1) ^ i * Ring.choose A i * ((1 - x) ^ (A - i) * (1 + x) ^ (B - j - 1)) * hj
      have hA := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => (p.1 : ℝ) * W p) (n := k)
      have hB := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => (p.2 : ℝ) * W p) (n := k)
      simp only [CharP.cast_eq_zero, zero_mul, zero_add] at hA hB
      have hsplit : ∑ p ∈ antidiagonal (k + 1), (p.1 : ℝ) * W p +
          ∑ p ∈ antidiagonal (k + 1), (p.2 : ℝ) * W p =
            ((k : ℝ) + 1) * ∑ p ∈ antidiagonal (k + 1), W p := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have h := congrArg (fun m : ℕ => (m : ℝ)) (mem_antidiagonal.mp hp)
        push_cast at h
        rw [← add_mul, h]
      rw [sum_congr rfl key, sum_add_distrib, ← hA, ← hB, hsplit, Nat.factorial_succ]
      push_cast
      ring


/-- **Rodrigues' formula** [BDeSS06d, §3] (preprint, p. 14): on `(−1, 1)`, for every real `a`,
`b`, `P_n^{(a,b)}(x) = (−1)^n/(n! 2^n) (1 − x)^{−a}(1 + x)^{−b} dⁿ/dxⁿ[(1 − x)^{a+n}(1 + x)^{b+n}]`.
-/
theorem jacobiP_eq_rodrigues (n : ℕ) (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (jacobiP n a b).eval x =
      (-1) ^ n / (n.factorial * 2 ^ n) * ((1 - x) ^ a * (1 + x) ^ b)⁻¹ *
        iteratedDeriv n (fun y : ℝ => (1 - y) ^ (a + n) * (1 + y) ^ (b + n)) x := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  rw [iteratedDeriv_one_sub_rpow_mul_one_add_rpow _ _ n hx, jacobiP_eval]
  beta_reduce
  rw [show ∀ u v w s : ℝ, u * v * (w * s) = u * v * w * s from fun _ _ _ _ => by ring, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨i, j⟩ := q
  have hij : i + j = n := mem_antidiagonal.mp hq
  subst hij
  have e1 : a + ((i + j : ℕ) : ℝ) - i = a + (j : ℕ) := by push_cast; ring
  have e2 : b + ((i + j : ℕ) : ℝ) - j = b + (i : ℕ) := by push_cast; ring
  rw [e1, e2, Real.rpow_add h1, Real.rpow_add h2, Real.rpow_natCast, Real.rpow_natCast,
    add_comm a ((i + j : ℕ) : ℝ), add_comm b ((i + j : ℕ) : ℝ)]
  have hA := (Real.rpow_pos_of_pos h1 a).ne'
  have hB := (Real.rpow_pos_of_pos h2 b).ne'
  have hs : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show (x + 1) / 2 = (1 + x) / 2 by ring, show (x - 1) / 2 = -1 * ((1 - x) / 2) by ring,
    mul_pow, div_pow, div_pow, pow_add (-1 : ℝ) i j, pow_add (2 : ℝ) i j]
  field_simp
  rw [hs, mul_one]



/-! ### The Gegenbauer, Chebyshev and Legendre polynomials -/

/-- `(1 − y)^c (1 + y)^c = (1 − y²)^c` on `(−1, 1)`. -/
theorem one_sub_rpow_mul_one_add_rpow {c y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    (1 - y) ^ c * (1 + y) ^ c = (1 - y ^ 2) ^ c := by
  rw [← Real.mul_rpow (by linarith [hy.2]) (by linarith [hy.1])]
  ring_nf

/-- **The Gegenbauer polynomials are Jacobi polynomials** [BDeSS06d, §3] (preprint, p. 14):
whenever `(μ + 1/2)_n ≠ 0` (e.g. `μ > −1/2`),
`C_n^μ = (2μ)_n/(μ + 1/2)_n P_n^{(μ−1/2, μ−1/2)}`, from the two Rodrigues formulas.  The paper's
"`a = b = α`" for the Gegenbauer case is loose: `C_n^μ` is a multiple of `P_n^{(a,a)}` with
`a = μ − 1/2`, not `a = μ`, and the factor `(2μ)_n/(μ + 1/2)_n` is not `1`. -/
theorem gegenbauerPolynomial_eq_jacobiP {μ : ℝ} {n : ℕ}
    (hμ : (ascPochhammer ℝ n).eval (μ + 1 / 2) ≠ 0) :
    gegenbauerPolynomial μ n =
      C ((ascPochhammer ℝ n).eval (2 * μ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) *
        jacobiP n (μ - 1 / 2) (μ - 1 / 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => ?_)
  have hD : iteratedDeriv n (fun s : ℝ => (1 - s ^ 2) ^ ((n : ℝ) + μ - 1 / 2)) t =
      iteratedDeriv n (fun y : ℝ => (1 - y) ^ (μ - 1 / 2 + n) * (1 + y) ^ (μ - 1 / 2 + n)) t :=
    (Set.EqOn.iteratedDeriv_of_isOpen (fun y hy => by
      rw [one_sub_rpow_mul_one_add_rpow hy]
      ring_nf) isOpen_Ioo n) ht
  have hW : ((1 - t) ^ (μ - 1 / 2) * (1 + t) ^ (μ - 1 / 2))⁻¹ = (1 - t ^ 2) ^ (1 / 2 - μ) := by
    rw [one_sub_rpow_mul_one_add_rpow ht, ← Real.rpow_neg (by nlinarith [ht.1, ht.2])]
    ring_nf
  show _ = _
  rw [eval_mul, eval_C, gegenbauerPolynomial_eq_rodrigues hμ ht,
    jacobiP_eq_rodrigues _ _ _ ht, hW, hD]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The Gegenbauer case for `μ > −1/2`, where `(μ + 1/2)_n > 0`. -/
theorem gegenbauerPolynomial_eq_jacobiP_of_lt {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    gegenbauerPolynomial μ n =
      C ((ascPochhammer ℝ n).eval (2 * μ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) *
        jacobiP n (μ - 1 / 2) (μ - 1 / 2) :=
  gegenbauerPolynomial_eq_jacobiP (ascPochhammer_pos n _ (by linarith)).ne'

/-- **The Legendre polynomials** [BDeSS06d, §3] (preprint, p. 14): `P_n^{(0,0)} = C_n^{1/2}`, the
Legendre polynomial `P_n` (identified with mathlib's shifted Legendre polynomial in
`jacobiP_zero_zero_eval`). -/
theorem jacobiP_zero_zero (n : ℕ) :
    jacobiP n 0 0 = gegenbauerPolynomial (1 / 2) n := by
  rw [gegenbauerPolynomial_eq_jacobiP_of_lt (by norm_num : (-1 / 2 : ℝ) < 1 / 2) n,
    show (1 / 2 : ℝ) + 1 / 2 = 2 * (1 / 2) by norm_num,
    div_self (ascPochhammer_pos n _ (by norm_num)).ne', C_1, one_mul]
  norm_num

/-- `P_n^{(0,0)}(t) = P̃_n((1 − t)/2)` with mathlib's shifted Legendre polynomial `P̃_n`. -/
theorem jacobiP_zero_zero_eval (n : ℕ) (t : ℝ) :
    (jacobiP n 0 0).eval t = aeval ((1 - t) / 2) (shiftedLegendre n) := by
  rw [jacobiP_zero_zero, gegenbauerPolynomial_half_eval]

/-- **The Chebyshev polynomials** [BDeSS06d, §3] (preprint, p. 14):
`T_n = n!/(1/2)_n P_n^{(−1/2,−1/2)}`, from the two Rodrigues formulas. -/
theorem chebyshev_T_eq_jacobiP (n : ℕ) :
    Chebyshev.T ℝ n = C (n.factorial / (ascPochhammer ℝ n).eval (1 / 2)) *
      jacobiP n (-1 / 2) (-1 / 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => ?_)
  have hD : iteratedDeriv n (fun s : ℝ => (1 - s ^ 2) ^ ((n : ℝ) - 1 / 2)) t =
      iteratedDeriv n (fun y : ℝ => (1 - y) ^ ((-1 / 2 : ℝ) + n) * (1 + y) ^ ((-1 / 2 : ℝ) + n)) t :=
    (Set.EqOn.iteratedDeriv_of_isOpen (fun y hy => by
      rw [one_sub_rpow_mul_one_add_rpow hy]
      ring_nf) isOpen_Ioo n) ht
  have hW : ((1 - t) ^ (-1 / 2 : ℝ) * (1 + t) ^ (-1 / 2 : ℝ))⁻¹ = (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
    rw [one_sub_rpow_mul_one_add_rpow ht, ← Real.rpow_neg (by nlinarith [ht.1, ht.2])]
    norm_num
  show _ = _
  rw [eval_mul, eval_C, chebyshev_T_eq_rodrigues n ht, jacobiP_eq_rodrigues _ _ _ ht, hW,
    hD, show (n : ℝ) + 1 / 2 = 1 / 2 + n by ring,
    Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2)]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hA : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

/-! ### Integrals against the weight `(1 − x)^a (1 + x)^b` -/

/-- **The weight is integrable** against any function continuous on `[−1, 1]`, for `a, b > −1`. -/
theorem intervalIntegrable_jacobiWeight_mul {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun x => (1 - x) ^ a * (1 + x) ^ b * F x) volume (-1) 1 := by
  have hB : IntervalIntegrable (fun x : ℝ => (1 + x) ^ b) volume (-1) 0 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb).comp_add_right 1
    simpa [add_comm] using this
  have hL : IntervalIntegrable (fun x => (1 + x) ^ b * ((1 - x) ^ a * F x)) volume (-1) 0 := by
    refine hB.mul_continuousOn (ContinuousOn.mul ?_ (hF.mono ?_))
    · rw [Set.uIcc_of_le (by norm_num)]
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
        Or.inl (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne'
    · rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hR : IntervalIntegrable (fun x => (1 - x) ^ a * ((1 + x) ^ b * F x)) volume 0 1 := by
    refine (intervalIntegrable_one_sub_rpow ha).mul_continuousOn (ContinuousOn.mul ?_ (hF.mono ?_))
    · rw [Set.uIcc_of_le (by norm_num)]
      exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
        Or.inl (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
    · rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have e1 : (fun x => (1 + x) ^ b * ((1 - x) ^ a * F x)) =
      fun x => (1 - x) ^ a * (1 + x) ^ b * F x := by
    funext x; ring
  have e2 : (fun x => (1 - x) ^ a * ((1 + x) ^ b * F x)) =
      fun x => (1 - x) ^ a * (1 + x) ^ b * F x := by
    funext x; ring
  rw [e1] at hL
  rw [e2] at hR
  exact hL.trans hR

/-- **The Beta integral on `[−1, 1]`**: `∫_{−1}^{1} (1 − x)^p (1 + x)^q dx =
2^{p+q+1} Γ(p + 1) Γ(q + 1)/Γ(p + q + 2)` for `p, q > −1`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ p * (1 + x) ^ q =
      2 ^ (p + q + 1) * (Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2)) := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun t : ℝ => (1 - t) ^ p * (1 + t) ^ q) (two_ne_zero' ℝ) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have hcongr : (∫ s in (0 : ℝ)..1, (1 - (2 * s - 1)) ^ p * (1 + (2 * s - 1)) ^ q) =
      ∫ s in (0 : ℝ)..1, (2 : ℝ) ^ p * 2 ^ q * (s ^ q * (1 - s) ^ p) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [show 1 - (2 * s - 1) = 2 * (1 - s) by ring, show 1 + (2 * s - 1) = 2 * s by ring,
      Real.mul_rpow (by norm_num) (by linarith [hs.2]), Real.mul_rpow (by norm_num) hs.1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_mul_one_sub_rpow hq hp] at hsub
  have h2 : (2 : ℝ) ^ (p + q + 1) = 2 ^ p * 2 ^ q * 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2, show q + p + 2 = p + q + 2 by ring] at *
  linear_combination -2 * hsub

/-- `(x choose r) Γ(x − r + 1) r! = Γ(x + 1)` for `x − r + 1 > 0`. -/
theorem ringChoose_mul_Gamma (x : ℝ) (r : ℕ) (h : 0 < x - r + 1) :
    Ring.choose x r * Real.Gamma (x - r + 1) * r.factorial =
      Real.Gamma (x + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h' : 0 < x - r := by push_cast at h; linarith
      rw [← ih (by linarith), ringChoose_succ_real, Nat.factorial_succ,
        show x - ((r + 1 : ℕ) : ℝ) + 1 = x - r by push_cast; ring,
        show x - (r : ℝ) + 1 = (x - r) + 1 by ring, Real.Gamma_add_one h'.ne']
      push_cast
      field_simp

/-- The alternating sum `n! ∑_{i+j=n} (−1)^j f(i)/(i! j!)` is the `n`-th forward difference
`Δⁿ f(0)` of `f(y) = (b + 1 + y)_k`. -/
theorem factorial_mul_sum_antidiagonal_ascPochhammer (b : ℝ) (n k : ℕ) :
    n.factorial * ∑ p ∈ antidiagonal n, (-1) ^ p.2 * (ascPochhammer ℝ k).eval (b + p.1 + 1) /
      (p.1.factorial * p.2.factorial) =
        Δ_[1]^[n] ((ascPochhammer ℝ k).comp (X + C (b + 1))).eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  dsimp only
  rw [eval_comp, eval_add, eval_X, eval_C, zsmul_eq_mul]
  simp only [nsmul_eq_mul, mul_one, zero_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  rw [Nat.cast_choose ℝ hin, show (i : ℝ) + (b + 1) = b + i + 1 by ring]
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `(b + 1 + X)_k` is monic of degree `k`. -/
theorem monic_ascPochhammer_comp (b : ℝ) (k : ℕ) :
    ((ascPochhammer ℝ k).comp (X + C (b + 1))).Monic :=
  (monic_ascPochhammer ℝ k).comp_X_add_C _

theorem natDegree_ascPochhammer_comp (b : ℝ) (k : ℕ) :
    ((ascPochhammer ℝ k).comp (X + C (b + 1))).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]

/-- `∑_{i+j=n} (−1)^j (b + i + 1)_k/(i! j!) = 0` for `k < n`: an `n`-th difference of a polynomial
of degree `k`. -/
theorem sum_antidiagonal_ascPochhammer_eq_zero (b : ℝ) {n k : ℕ} (hk : k < n) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.2 * (ascPochhammer ℝ k).eval (b + p.1 + 1) /
      (p.1.factorial * p.2.factorial) = 0 := by
  have h := factorial_mul_sum_antidiagonal_ascPochhammer b n k
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by rw [natDegree_ascPochhammer_comp]; exact hk)]
    at h
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h).resolve_left hf

/-- `∑_{i+j=n} (−1)^j (b + i + 1)_n/(i! j!) = 1`: the `n`-th difference of a monic polynomial of
degree `n` is `n!`. -/
theorem sum_antidiagonal_ascPochhammer_self (b : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.2 * (ascPochhammer ℝ n).eval (b + p.1 + 1) /
      (p.1.factorial * p.2.factorial) = 1 := by
  have h := factorial_mul_sum_antidiagonal_ascPochhammer b n n
  have hd := Polynomial.fwdDiff_iter_degree_eq_factorial ((ascPochhammer ℝ n).comp (X + C (b + 1)))
  rw [natDegree_ascPochhammer_comp, (monic_ascPochhammer_comp b n).leadingCoeff, one_smul] at hd
  rw [hd] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h' : (n.factorial : ℝ) * _ = n.factorial * 1 := h.trans (by simp)
  exact mul_left_cancel₀ hf h'

/-- The summands of `w(x) ((1 + x)/2)^k P_n^{(a,b)}(x)` as Beta integrands, on `[−1, 1]`. -/
theorem jacobiWeight_mul_pow_mul_jacobiP_eval {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x) ^ a * (1 + x) ^ b * (((1 + x) / 2) ^ k * (jacobiP n a b).eval x) =
      ∑ q ∈ antidiagonal n, Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 * (-1) ^ q.2 /
        2 ^ (n + k) * ((1 - x) ^ (a + (q.2 : ℕ)) * (1 + x) ^ (b + ((q.1 + k : ℕ) : ℝ))) := by
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 1 + x := by linarith [hx.1]
  rw [jacobiP_eval, mul_sum, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← rpow_mul_pow_eq_rpow_add_of_nonneg h1 ha, ← rpow_mul_pow_eq_rpow_add_of_nonneg h2 hb,
    ← mem_antidiagonal.mp hq, show (x - 1) / 2 = -1 * ((1 - x) / 2) by ring,
    show (x + 1) / 2 = (1 + x) / 2 by ring, mul_pow, div_pow, div_pow, div_pow]
  field_simp
  ring

/-- **The moments of `P_n^{(a,b)}`**: for `a, b > −1` and `k ≤ n`,
`∫_{−1}^{1} (1 − x)^a (1 + x)^b ((1 + x)/2)^k P_n^{(a,b)}(x) dx` is `0` for `k < n` and
`2^{a+b+1} Γ(n + a + 1) Γ(n + b + 1)/Γ(a + b + 2n + 2)` for `k = n`. -/
theorem integral_jacobiWeight_mul_pow_mul_jacobiP {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n k : ℕ} (hk : k ≤ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b * (((1 + x) / 2) ^ k * (jacobiP n a b).eval x) =
      if k = n then 2 ^ (a + b + 1) *
        (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) / Real.Gamma (a + b + 2 * n + 2))
      else 0 := by
  rw [intervalIntegral.integral_congr (g := fun x => ∑ q ∈ antidiagonal n,
      Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 * (-1) ^ q.2 / 2 ^ (n + k) *
        ((1 - x) ^ (a + (q.2 : ℕ)) * (1 + x) ^ (b + ((q.1 + k : ℕ) : ℝ)))) fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact jacobiWeight_mul_pow_mul_jacobiP_eval ha hb n k hx]
  have hp : ∀ q : ℕ × ℕ, -1 < a + (q.2 : ℕ) := fun q => by
    have := (Nat.cast_nonneg q.2 : (0 : ℝ) ≤ q.2); linarith
  have hq : ∀ q : ℕ × ℕ, -1 < b + ((q.1 + k : ℕ) : ℝ) := fun q => by
    have := (Nat.cast_nonneg (q.1 + k) : (0 : ℝ) ≤ (q.1 + k : ℕ)); linarith
  rw [intervalIntegral.integral_finsetSum fun q _ => by
    have := intervalIntegrable_jacobiWeight_mul (hp q) (hq q) (F := fun _ => (1 : ℝ))
      continuousOn_const
    simp only [mul_one] at this
    exact this.const_mul _]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [sum_congr rfl fun q _ => by rw [integral_one_sub_rpow_mul_one_add_rpow (hp q) (hq q)]]
  have hterm : ∀ q ∈ antidiagonal n,
      Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 * (-1) ^ q.2 / 2 ^ (n + k) *
        (2 ^ (a + (q.2 : ℕ) + (b + ((q.1 + k : ℕ) : ℝ)) + 1) *
          (Real.Gamma (a + (q.2 : ℕ) + 1) * Real.Gamma (b + ((q.1 + k : ℕ) : ℝ) + 1) /
            Real.Gamma (a + (q.2 : ℕ) + (b + ((q.1 + k : ℕ) : ℝ)) + 2))) =
      2 ^ (a + b + 1) * (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) /
          Real.Gamma (a + b + n + k + 2)) *
        ((-1) ^ q.2 * (ascPochhammer ℝ k).eval (b + q.1 + 1) / (q.1.factorial * q.2.factorial)) := by
    rintro ⟨i, j⟩ hij
    have hij' : i + j = n := mem_antidiagonal.mp hij
    subst hij'
    simp only
    have hA := ringChoose_mul_Gamma (((i + j : ℕ) : ℝ) + a) i (by push_cast; linarith [hp (i, j)])
    have hB := ringChoose_mul_Gamma (((i + j : ℕ) : ℝ) + b) j (by
      push_cast; have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
    have hG := Gamma_add_nat_eq_ascPochhammer_mul
      (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith : (0 : ℝ) < b + i + 1) k
    rw [show ((i + j : ℕ) : ℝ) + a - i + 1 = a + (j : ℕ) + 1 by push_cast; ring] at hA
    rw [show ((i + j : ℕ) : ℝ) + b - j + 1 = b + i + 1 by push_cast; ring] at hB
    rw [show b + ((i + k : ℕ) : ℝ) + 1 = b + i + 1 + k by push_cast; ring, hG,
      show a + (j : ℕ) + (b + ((i + k : ℕ) : ℝ)) + 2 = a + b + ((i + j : ℕ) : ℝ) + k + 2 by
        push_cast; ring,
      show a + (j : ℕ) + (b + ((i + k : ℕ) : ℝ)) + 1 = (a + b + 1) + ((i + j + k : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add (by norm_num), Real.rpow_natCast, ← hA, ← hB]
    have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hfj : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (i + j + k) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  split_ifs with h
  · subst h
    rw [sum_antidiagonal_ascPochhammer_self, mul_one,
      show a + b + (k : ℝ) + k + 2 = a + b + 2 * k + 2 by ring]
  · rw [sum_antidiagonal_ascPochhammer_eq_zero b (lt_of_le_of_ne hk h), mul_zero]

/-! ### Orthogonality and the norms -/

/-- `P_n^{(a,b)}(2y − 1) = ∑_{i+j=n} C(n + a, i) C(n + b, j) y^i (y − 1)^j`. -/
theorem jacobiP_comp_two_mul_X_sub_one (n : ℕ) (a b : ℝ) :
    (jacobiP n a b).comp (C 2 * X - C 1) = ∑ q ∈ antidiagonal n,
      C (Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2) * (X ^ q.1 * (X - C 1) ^ q.2) := by
  simp only [jacobiP, Polynomial.sum_comp, mul_comp, pow_comp, C_comp, add_comp, sub_comp, X_comp,
    one_comp]
  have h1 : C (1 / 2 : ℝ) * (C 2 * X - C 1 + 1) = X :=
    Polynomial.funext fun y => by
      simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_one]; ring
  have h2 : C (1 / 2 : ℝ) * (C 2 * X - C 1 - 1) = X - C 1 :=
    Polynomial.funext fun y => by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]; ring
  refine sum_congr rfl fun q _ => ?_
  rw [h1, h2, mul_assoc]

/-- The coefficient of `y^n` in `P_n^{(a,b)}(2y − 1)` is `C(2n + a + b, n)`. -/
theorem coeff_jacobiP_comp_self (n : ℕ) (a b : ℝ) :
    ((jacobiP n a b).comp (C 2 * X - C 1)).coeff n = Ring.choose (2 * n + a + b) n := by
  rw [jacobiP_comp_two_mul_X_sub_one, finsetSum_coeff]
  have hm : ∀ i j : ℕ, ((X : ℝ[X]) ^ i * (X - C 1) ^ j).Monic := fun i j =>
    (monic_X_pow i).mul ((monic_X_sub_C 1).pow j)
  have hd : ∀ i j : ℕ, ((X : ℝ[X]) ^ i * (X - C 1) ^ j).natDegree = i + j := fun i j => by
    rw [(monic_X_pow i).natDegree_mul ((monic_X_sub_C 1).pow j), natDegree_X_pow, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hterm : ∀ q ∈ antidiagonal n, (C (Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2) *
      (X ^ q.1 * (X - C 1) ^ q.2)).coeff n = Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 :=
    fun q hq => by
      have h' := hd q.1 q.2
      rw [mem_antidiagonal.mp hq] at h'
      rw [coeff_C_mul, show (X ^ q.1 * (X - C 1) ^ q.2 : ℝ[X]).coeff n = 1 by
        rw [← h']; exact (hm _ _).coeff_natDegree, mul_one]
  rw [sum_congr rfl hterm,
    show 2 * (n : ℝ) + a + b = (n + a) + (n + b) by ring, Ring.add_choose_eq _ (Commute.all _ _)]

/-- `P_m^{(a,b)}(2y − 1)` has degree at most `m`. -/
theorem natDegree_jacobiP_comp_le (m : ℕ) (a b : ℝ) :
    ((jacobiP m a b).comp (C 2 * X - C 1)).natDegree ≤ m := by
  refine natDegree_comp_le.trans ?_
  have : (C 2 * X - C 1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  nlinarith [natDegree_jacobiP_le m a b]

/-- `x ↦ ((1 + x)/2)^k P_n^{(a,b)}(x)` is continuous. -/
theorem continuous_one_add_div_two_pow_mul_jacobiP_eval (n k : ℕ) (a b : ℝ) :
    Continuous fun x : ℝ => ((1 + x) / 2) ^ k * (jacobiP n a b).eval x :=
  (((continuous_const.add continuous_id).div_const 2).pow k).mul (jacobiP n a b).continuous

/-- The orthogonality for `m ≤ n`, with `P_m` expanded in powers of `(1 + x)/2`. -/
theorem integral_jacobiWeight_mul_jacobiP_mul_jacobiP_of_le {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) {m n : ℕ} (hmn : m ≤ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b * ((jacobiP n a b).eval x * (jacobiP m a b).eval x) =
      if m = n then Ring.choose (2 * n + a + b) n * (2 ^ (a + b + 1) *
        (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) / Real.Gamma (a + b + 2 * n + 2)))
      else 0 := by
  set Q := (jacobiP m a b).comp (C 2 * X - C 1) with hQ
  have hev : ∀ x : ℝ, (jacobiP m a b).eval x =
      ∑ k ∈ range (m + 1), Q.coeff k * ((1 + x) / 2) ^ k := fun x => by
    have h := eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_jacobiP_comp_le m a b))
      ((1 + x) / 2)
    rw [eval_comp] at h
    simp only [eval_sub, eval_mul, eval_C, eval_X] at h
    rw [show 2 * ((1 + x) / 2) - 1 = x by ring] at h
    exact h
  simp_rw [hev, mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    have := (intervalIntegrable_jacobiWeight_mul ha hb
      (continuous_one_add_div_two_pow_mul_jacobiP_eval n k a b).continuousOn).const_mul (Q.coeff k)
    refine this.congr fun x _ => ?_
    ring]
  rw [sum_congr rfl fun k hk => by
    rw [show (fun x : ℝ => (1 - x) ^ a * (1 + x) ^ b * ((jacobiP n a b).eval x *
        (Q.coeff k * ((1 + x) / 2) ^ k))) = fun x => Q.coeff k * ((1 - x) ^ a * (1 + x) ^ b *
          (((1 + x) / 2) ^ k * (jacobiP n a b).eval x)) from funext fun x => by ring,
      intervalIntegral.integral_const_mul,
      integral_jacobiWeight_mul_pow_mul_jacobiP ha hb ((Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hmn)]]
  split_ifs with h
  · subst h
    rw [sum_eq_single_of_mem m (self_mem_range_succ m) fun k hk hkm => by
      simp only [hkm, ↓reduceIte, mul_zero]]
    simp only [↓reduceIte]
    rw [hQ, coeff_jacobiP_comp_self]
  · exact sum_eq_zero fun k hk => by
      have : k ≠ n := by have := Nat.lt_succ_iff.1 (mem_range.1 hk); omega
      simp only [this, ↓reduceIte, mul_zero]

/-- `Γ(s) ≠ 0` for `s > −1`, `s ≠ 0`. -/
theorem Gamma_ne_zero_of_neg_one_lt {s : ℝ} (h1 : -1 < s) (h0 : s ≠ 0) : Real.Gamma s ≠ 0 :=
  Real.Gamma_ne_zero fun k hk => by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp at hk; exact h0 hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith

/-- **The orthogonality relation** of the Jacobi polynomials, `a, b > −1`:
`∫_{−1}^{1} P_n^{(a,b)} P_m^{(a,b)} (1 − x)^a (1 + x)^b dx =
C(2n + a + b, n) 2^{a+b+1} Γ(n + a + 1) Γ(n + b + 1)/Γ(a + b + 2n + 2) δ_{nm}`. -/
theorem integral_jacobiP_mul_jacobiP {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (jacobiP n a b).eval x * (jacobiP m a b).eval x * ((1 - x) ^ a * (1 + x) ^ b) =
      if n = m then Ring.choose (2 * n + a + b) n * (2 ^ (a + b + 1) *
        (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) / Real.Gamma (a + b + 2 * n + 2)))
      else 0 := by
  have hw : ∀ n m : ℕ, (fun x : ℝ => (jacobiP n a b).eval x * (jacobiP m a b).eval x *
      ((1 - x) ^ a * (1 + x) ^ b)) =
        fun x => (1 - x) ^ a * (1 + x) ^ b * ((jacobiP m a b).eval x * (jacobiP n a b).eval x) :=
    fun n m => funext fun x => by ring
  rcases le_total m n with h | h
  · rw [show (fun x : ℝ => (jacobiP n a b).eval x * (jacobiP m a b).eval x *
        ((1 - x) ^ a * (1 + x) ^ b)) =
          fun x => (1 - x) ^ a * (1 + x) ^ b * ((jacobiP n a b).eval x * (jacobiP m a b).eval x)
        from funext fun x => by ring, integral_jacobiWeight_mul_jacobiP_mul_jacobiP_of_le ha hb h]
    by_cases hnm : n = m
    · subst hnm; rfl
    · simp only [hnm, Ne.symm hnm, ↓reduceIte]
  · rw [hw, integral_jacobiWeight_mul_jacobiP_mul_jacobiP_of_le ha hb h]
    by_cases hnm : n = m
    · subst hnm; rfl
    · simp only [hnm, ↓reduceIte]

/-- **The orthogonality relation in the paper's form** [BDeSS06d, §3] (preprint, p. 14):
for `a, b > −1` and `a + b + 2n + 1 ≠ 0`,
`∫_{−1}^{1} P_n^{(a,b)} P_m^{(a,b)} (1 − x)^a (1 + x)^b dx =
Γ(a + n + 1) Γ(b + n + 1)/(n! Γ(a + b + n + 1)) · 2^{a+b+1}/(a + b + 2n + 1) δ_{n,m}`.
The hypothesis excludes only `n = 0`, `a + b = −1`, where the printed quotient is `0/0`
(`integral_jacobiP_mul_jacobiP` holds without it). -/
theorem integral_jacobiP_mul_jacobiP_eq {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ}
    (h : a + b + 2 * n + 1 ≠ 0) (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (jacobiP n a b).eval x * (jacobiP m a b).eval x * ((1 - x) ^ a * (1 + x) ^ b) =
      if n = m then Real.Gamma (a + n + 1) * Real.Gamma (b + n + 1) /
        (n.factorial * Real.Gamma (a + b + n + 1)) * (2 ^ (a + b + 1) / (a + b + 2 * n + 1))
      else 0 := by
  rw [integral_jacobiP_mul_jacobiP ha hb]
  split_ifs with hnm
  swap; · rfl
  have hs : a + b + n + 1 ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have hn0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hG : Real.Gamma (a + b + n + 1) ≠ 0 := Gamma_ne_zero_of_neg_one_lt (by linarith) hs
  have hG2 : Real.Gamma (a + b + 2 * n + 1) ≠ 0 := Gamma_ne_zero_of_neg_one_lt (by linarith) h
  have hC : Ring.choose (2 * n + a + b) n * n.factorial * Real.Gamma (a + b + n + 1) =
      Real.Gamma (a + b + 2 * n + 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have := ringChoose_mul_Gamma (2 * n + a + b) n (by linarith)
      rw [show 2 * (n : ℝ) + a + b - n + 1 = a + b + n + 1 by ring,
        show 2 * (n : ℝ) + a + b + 1 = a + b + 2 * n + 1 by ring] at this
      rw [← this]; ring
  have h2 : Real.Gamma (a + b + 2 * n + 2) = (a + b + 2 * n + 1) * Real.Gamma (a + b + 2 * n + 1) := by
    rw [show a + b + 2 * (n : ℝ) + 2 = (a + b + 2 * n + 1) + 1 by ring, Real.Gamma_add_one h]
  have hc0 : Ring.choose (2 * n + a + b) n ≠ 0 := fun h0 => hG2 (by rw [← hC, h0]; ring)
  rw [h2, ← hC, show (n : ℝ) + a + 1 = a + n + 1 by ring, show (n : ℝ) + b + 1 = b + n + 1 by ring]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Completeness: the Hilbert basis of `L²((−1, 1), (1 − x)^a (1 + x)^b dx)` -/

/-- The top coefficient `C(2n + a + b, n)/2^n` of `P_n^{(a,b)}` is positive for `a, b > −1`. -/
theorem coeff_jacobiP_self_pos {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    0 < (jacobiP n a b).coeff n := by
  rw [coeff_jacobiP_self]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    exact div_pos (ringChoose_pos (by linarith)) (by positivity)

/-- **The `P_n^{(a,b)}` span `ℝ[X]`** for `a, b > −1`: `P_n^{(a,b)}` has degree exactly `n`. -/
theorem span_jacobiP_eq_top {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Submodule.span ℝ (Set.range fun n => jacobiP n a b) = ⊤ := by
  set V := Submodule.span ℝ (Set.range fun n => jacobiP n a b)
  have hmem : ∀ n, jacobiP n a b ∈ V := fun n => Submodule.subset_span ⟨n, rfl⟩
  have key : ∀ k (p : ℝ[X]), p.natDegree ≤ k → p ∈ V := by
    intro k
    induction k with
    | zero =>
        intro p hp
        have hc := (coeff_jacobiP_self_pos ha hb 0).ne'
        set d := (jacobiP 0 a b).coeff 0
        have h0 : jacobiP 0 a b = C d := eq_C_of_natDegree_le_zero (natDegree_jacobiP_le 0 a b)
        have hp' : p = (p.coeff 0 / d) • jacobiP 0 a b := by
          rw [h0, smul_eq_C_mul, ← C_mul, div_mul_cancel₀ _ hc]
          exact eq_C_of_natDegree_le_zero hp
        rw [hp']
        exact V.smul_mem _ (hmem 0)
    | succ k ih =>
        intro p hp
        have hlc := (coeff_jacobiP_self_pos ha hb (k + 1)).ne'
        set c := p.coeff (k + 1) / (jacobiP (k + 1) a b).coeff (k + 1)
        have hq : (p - c • jacobiP (k + 1) a b).natDegree ≤ k := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
          · subst h
            rw [div_mul_cancel₀ _ hlc, sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_jacobiP_le _ a b).trans_lt h),
              (natDegree_le_iff_coeff_eq_zero.mp hp) N h]
            ring
        have := V.add_mem (ih _ hq) (V.smul_mem c (hmem (k + 1)))
        rwa [sub_add_cancel] at this
  exact eq_top_iff.mpr fun p _ => key _ p le_rfl

/-- The Jacobi weight `(1 − x)^a (1 + x)^b` as a density on `[−1, 1]`. -/
def jacobiDensity (a b : ℝ) (t : Icc (-1 : ℝ) 1) : ℝ≥0 :=
  Real.toNNReal ((1 - (t : ℝ)) ^ a * (1 + (t : ℝ)) ^ b)

theorem coe_jacobiDensity (a b : ℝ) (t : Icc (-1 : ℝ) 1) :
    (jacobiDensity a b t : ℝ) = (1 - (t : ℝ)) ^ a * (1 + (t : ℝ)) ^ b :=
  Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (by linarith [t.2.2]) _)
    (Real.rpow_nonneg (by linarith [t.2.1]) _))

theorem measurable_jacobiDensity (a b : ℝ) : Measurable (jacobiDensity a b) := by
  unfold jacobiDensity
  fun_prop

/-- **The Jacobi measure** `(1 − x)^a (1 + x)^b dx` on `[−1, 1]`. -/
def jacobiMeasure (a b : ℝ) : Measure (Icc (-1 : ℝ) 1) :=
  ((volume : Measure ℝ).comap Subtype.val).withDensity fun t => (jacobiDensity a b t : ℝ≥0∞)

/-- Integrals for `jacobiMeasure a b` are weighted interval integrals on `[−1, 1]`. -/
theorem integral_jacobiMeasure (a b : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂jacobiMeasure a b = ∫ t in (-1 : ℝ)..1, (1 - t) ^ a * (1 + t) ^ b * g t := by
  rw [jacobiMeasure, integral_withDensity_eq_integral_smul (measurable_jacobiDensity a b)]
  simp only [NNReal.smul_def, smul_eq_mul, coe_jacobiDensity]
  rw [integral_subtype_comap measurableSet_Icc (fun t : ℝ => (1 - t) ^ a * (1 + t) ^ b * g t),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

/-- `jacobiMeasure a b` is finite for `a, b > −1`. -/
theorem isFiniteMeasure_jacobiMeasure {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IsFiniteMeasure (jacobiMeasure a b) := by
  have hint : IntegrableOn (fun t : ℝ => (1 - t) ^ a * (1 + t) ^ b) (Icc (-1) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    simpa using intervalIntegrable_jacobiWeight_mul ha hb (F := fun _ => (1 : ℝ))
      continuousOn_const
  have hsub := (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hint
  have hfi : HasFiniteIntegral (fun t : Icc (-1 : ℝ) 1 => (jacobiDensity a b t : ℝ))
      ((volume : Measure ℝ).comap Subtype.val) := by
    have := hsub.2
    simp only [Function.comp_def] at this
    simpa only [coe_jacobiDensity] using this
  have := isFiniteMeasure_withDensity_ofReal hfi
  simpa only [jacobiMeasure, ENNReal.ofReal_coe_nnreal] using this

/-- `P_n^{(a,b)}` as an element of `L²([−1, 1], (1 − x)^a (1 + x)^b dx)`. -/
def jacobiLp {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) : Lp ℝ 2 (jacobiMeasure a b) :=
  have := isFiniteMeasure_jacobiMeasure ha hb
  ContinuousMap.toLp 2 (jacobiMeasure a b) ℝ ((jacobiP n a b).toContinuousMapOn (Icc (-1 : ℝ) 1))

/-- The squared norm `h_n = C(2n + a + b, n) 2^{a+b+1} Γ(n + a + 1) Γ(n + b + 1)/Γ(a + b + 2n + 2)`. -/
def jacobiNormSq (a b : ℝ) (n : ℕ) : ℝ :=
  Ring.choose (2 * n + a + b) n * (2 ^ (a + b + 1) *
    (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) / Real.Gamma (a + b + 2 * n + 2)))

theorem jacobiNormSq_pos {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) : 0 < jacobiNormSq a b n := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hc : 0 < Ring.choose (2 * n + a + b) n := by
    have := coeff_jacobiP_self_pos ha hb n
    rw [coeff_jacobiP_self] at this
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have h1 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + a + 1)
  have h2 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + b + 1)
  have h3 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < a + b + 2 * n + 2)
  unfold jacobiNormSq
  positivity

/-- The `L²` pairing of `P_n^{(a,b)}` and `P_m^{(a,b)}` is `h_n δ_{nm}`. -/
theorem inner_jacobiLp {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n m : ℕ) :
    ⟪jacobiLp ha hb n, jacobiLp ha hb m⟫_ℝ = if n = m then jacobiNormSq a b n else 0 := by
  have := isFiniteMeasure_jacobiMeasure ha hb
  rw [jacobiLp, jacobiLp, ContinuousMap.inner_toLp]
  simp only [toContinuousMapOn_apply, toContinuousMap_apply, conj_trivial]
  rw [integral_jacobiMeasure a b (fun t => (jacobiP m a b).eval t * (jacobiP n a b).eval t),
    jacobiNormSq, ← integral_jacobiP_mul_jacobiP ha hb n m]
  congr 1
  funext t
  ring

/-- **Completeness of the Jacobi polynomials** [BDeSS06d, §3] (preprint, p. 14): for `a, b > −1`
the span of the `P_n^{(a,b)}` is dense in `L²((−1, 1), (1 − x)^a (1 + x)^b dx)`. -/
theorem span_jacobiLp_closure_eq_top {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (Submodule.span ℝ (Set.range (jacobiLp ha hb))).topologicalClosure = ⊤ := by
  have := isFiniteMeasure_jacobiMeasure ha hb
  set T := (toContinuousMapOnAlgHom (Icc (-1 : ℝ) 1)).toLinearMap
  set S := Submodule.span ℝ (Set.range fun n => (jacobiP n a b).toContinuousMapOn (Icc (-1 : ℝ) 1))
  have hS : S.topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    have hpoly : Dense ((polynomialFunctions (Icc (-1 : ℝ) 1) : Set C(Icc (-1 : ℝ) 1, ℝ))) := by
      rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
        polynomialFunctions_closure_eq_top]
      rfl
    refine hpoly.mono ?_
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ Submodule.span ℝ (Set.range fun n => jacobiP n a b) := by
      rw [span_jacobiP_eq_top ha hb]
      trivial
    have := Submodule.mem_map_of_mem (f := T) hp
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have h := (ContinuousMap.toLp_denseRange ℝ (jacobiMeasure a b) ℝ
    (p := 2) ENNReal.ofNat_ne_top).topologicalClosure_map_submodule hS
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-- The normalized Jacobi polynomial `P_n^{(a,b)}/√h_n` in `L²`. -/
def jacobiLpNormalized {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) : Lp ℝ 2 (jacobiMeasure a b) :=
  (Real.sqrt (jacobiNormSq a b n))⁻¹ • jacobiLp ha hb n

theorem orthonormal_jacobiLpNormalized {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Orthonormal ℝ (jacobiLpNormalized ha hb) := by
  rw [orthonormal_iff_ite]
  intro n m
  simp only [jacobiLpNormalized, real_inner_smul_left, real_inner_smul_right, inner_jacobiLp]
  split_ifs with h
  · subst h
    have hpos := jacobiNormSq_pos ha hb n
    have hs : Real.sqrt (jacobiNormSq a b n) ^ 2 = jacobiNormSq a b n := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt (jacobiNormSq a b n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    exact hs.symm
  · ring

/-- **The Jacobi Hilbert basis** [BDeSS06d, §3] (preprint, p. 14): for `a, b > −1` the normalized
`P_n^{(a,b)}/√h_n` form a Hilbert basis of `L²((−1, 1), (1 − x)^a (1 + x)^b dx)`. -/
def jacobiHilbertBasis {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (jacobiMeasure a b)) :=
  HilbertBasis.mk (orthonormal_jacobiLpNormalized ha hb) (by
    rw [← span_jacobiLp_closure_eq_top ha hb]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    have hs0 := (Real.sqrt_pos.mpr (jacobiNormSq_pos ha hb n)).ne'
    have : jacobiLp ha hb n = Real.sqrt (jacobiNormSq a b n) • jacobiLpNormalized ha hb n := by
      rw [jacobiLpNormalized, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

@[simp]
theorem coe_jacobiHilbertBasis {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ⇑(jacobiHilbertBasis ha hb) = jacobiLpNormalized ha hb :=
  HilbertBasis.coe_mk _ _

/-! ### The three-term recurrence -/

/-- `(x + 1 − j) C(x + 1, j) = (x + 1) C(x, j)`. -/
theorem sub_mul_ringChoose_add_one (x : ℝ) (j : ℕ) :
    (x + 1 - j) * Ring.choose (x + 1) j = (x + 1) * Ring.choose x j := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod]
  have h : (x + 1 - j) * ∏ l ∈ range j, (x + 1 - l) = (x + 1) * ∏ l ∈ range j, (x - l) := by
    rw [mul_comm, ← prod_range_succ (fun l : ℕ => x + 1 - l), prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, sub_zero]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun l _ => by ring
  rw [← mul_div_assoc, h, mul_div_assoc]

/-- **The shift of the homogeneous Jacobi sums**: multiplying
`∑_{i+j=N} g(i, j) C(N + a, i) C(N + b, j) uⁱ vʲ` by `u + s v` gives a sum of the same kind at level
`N + 1`, with the coefficients
`(i (N + 1 + b − j) g(i − 1, j) + s (N + 1 + a − i) j g(i, j − 1))/((N + 1 + a)(N + 1 + b))`. -/
theorem add_mul_sum_jacobiHomogeneous (a b s u v : ℝ) (N : ℕ) (g : ℕ → ℕ → ℝ)
    (ha : (N : ℝ) + 1 + a ≠ 0) (hb : (N : ℝ) + 1 + b ≠ 0) :
    (u + s * v) * ∑ p ∈ antidiagonal N, g p.1 p.2 *
        (Ring.choose (N + a) p.1 * Ring.choose (N + b) p.2 * u ^ p.1 * v ^ p.2) =
      ∑ p ∈ antidiagonal (N + 1), (p.1 * ((N : ℝ) + 1 + b - p.2) * g (p.1 - 1) p.2 +
          s * (((N : ℝ) + 1 + a - p.1) * p.2) * g p.1 (p.2 - 1)) / (((N : ℝ) + 1 + a) * ((N : ℝ) + 1 + b)) *
        (Ring.choose (((N + 1 : ℕ) : ℝ) + a) p.1 * Ring.choose (((N + 1 : ℕ) : ℝ) + b) p.2 *
          u ^ p.1 * v ^ p.2) := by
  set D := ((N : ℝ) + 1 + a) * ((N : ℝ) + 1 + b) with hD
  have hD0 : D ≠ 0 := mul_ne_zero ha hb
  simp_rw [add_div, add_mul]
  rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [zero_mul, zero_div, CharP.cast_eq_zero, mul_zero, zero_add, add_tsub_cancel_right]
  rw [mul_sum, mul_sum]
  have eA : ((N + 1 : ℕ) : ℝ) + a = ((N : ℝ) + a) + 1 := by push_cast; ring
  have eB : ((N + 1 : ℕ) : ℝ) + b = ((N : ℝ) + b) + 1 := by push_cast; ring
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    have e1 := ringChoose_succ_succ_mul ((N : ℝ) + a) p.1
    have e2 := sub_mul_ringChoose_add_one ((N : ℝ) + b) p.2
    rw [eA, eB]
    rw [show (N : ℝ) + b + 1 - p.2 = (N : ℝ) + 1 + b - p.2 by ring] at e2
    rw [show (((p.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1 + b - p.2) * g p.1 p.2) / D *
        (Ring.choose ((N : ℝ) + a + 1) (p.1 + 1) * Ring.choose ((N : ℝ) + b + 1) p.2 *
          u ^ (p.1 + 1) * v ^ p.2) = g p.1 p.2 / D *
        ((((p.1 : ℝ) + 1) * Ring.choose ((N : ℝ) + a + 1) (p.1 + 1)) *
          (((N : ℝ) + 1 + b - p.2) * Ring.choose ((N : ℝ) + b + 1) p.2)) * u ^ (p.1 + 1) * v ^ p.2
        by push_cast; ring, e1, e2, hD]
    field_simp
    ring
  · refine sum_congr rfl fun p hp => ?_
    have e1 := sub_mul_ringChoose_add_one ((N : ℝ) + a) p.1
    have e2 := ringChoose_succ_succ_mul ((N : ℝ) + b) p.2
    rw [eA, eB]
    rw [show (N : ℝ) + a + 1 - p.1 = (N : ℝ) + 1 + a - p.1 by ring] at e1
    rw [show s * (((N : ℝ) + 1 + a - p.1) * ((p.2 + 1 : ℕ) : ℝ)) * g p.1 p.2 / D *
        (Ring.choose ((N : ℝ) + a + 1) p.1 * Ring.choose ((N : ℝ) + b + 1) (p.2 + 1) *
          u ^ p.1 * v ^ (p.2 + 1)) = s * g p.1 p.2 / D *
        ((((N : ℝ) + 1 + a - p.1) * Ring.choose ((N : ℝ) + a + 1) p.1) *
          (((p.2 : ℝ) + 1) * Ring.choose ((N : ℝ) + b + 1) (p.2 + 1))) * u ^ p.1 * v ^ (p.2 + 1)
        by push_cast; ring, e1, e2, hD]
    field_simp
    ring

/-- The Jacobi sum at level `M`, with the coefficient `1`. -/
theorem jacobiP_eval_eq_sum_one (M : ℕ) (a b x : ℝ) :
    (jacobiP M a b).eval x = ∑ p ∈ antidiagonal M, (fun _ _ => (1 : ℝ)) p.1 p.2 *
      (Ring.choose (M + a) p.1 * Ring.choose (M + b) p.2 * ((x + 1) / 2) ^ p.1 *
        ((x - 1) / 2) ^ p.2) := by
  rw [jacobiP_eval]
  exact sum_congr rfl fun p _ => by ring

/-- **The three-term recurrence** at `n = N + 2`, for `a, b > −1`. -/
theorem jacobiP_recurrence_add_two {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) (x : ℝ) :
    2 * ((N + 2 : ℕ) : ℝ) * (a + b + (N + 2 : ℕ)) * (a + b + 2 * (N + 2 : ℕ) - 2) *
        (jacobiP (N + 2) a b).eval x =
      ((ascPochhammer ℝ 3).eval (a + b + 2 * (N + 2 : ℕ) - 2) * x +
          (a ^ 2 - b ^ 2) * (a + b + 2 * (N + 2 : ℕ) - 1)) * (jacobiP (N + 1) a b).eval x -
        2 * (a + (N + 2 : ℕ) - 1) * (b + (N + 2 : ℕ) - 1) * (a + b + 2 * (N + 2 : ℕ)) *
          (jacobiP N a b).eval x := by
  have hn := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hA1 : (N : ℝ) + 1 + a ≠ 0 := by linarith
  have hB1 : (N : ℝ) + 1 + b ≠ 0 := by linarith
  have hA2 : ((N + 1 : ℕ) : ℝ) + 1 + a ≠ 0 := by push_cast; linarith
  have hB2 : ((N + 1 : ℕ) : ℝ) + 1 + b ≠ 0 := by push_cast; linarith
  have hone : (x + 1) / 2 + -1 * ((x - 1) / 2) = 1 := by ring
  have E0 := jacobiP_eval_eq_sum_one (N + 2) a b x
  have E1 := add_mul_sum_jacobiHomogeneous a b 1 ((x + 1) / 2) ((x - 1) / 2) (N + 1)
    (fun _ _ => 1) hA2 hB2
  rw [show (x + 1) / 2 + 1 * ((x - 1) / 2) = x by ring, ← jacobiP_eval_eq_sum_one] at E1
  have E2 := add_mul_sum_jacobiHomogeneous a b (-1) ((x + 1) / 2) ((x - 1) / 2) (N + 1)
    (fun _ _ => 1) hA2 hB2
  rw [hone, one_mul, ← jacobiP_eval_eq_sum_one] at E2
  have e3a := add_mul_sum_jacobiHomogeneous a b (-1) ((x + 1) / 2) ((x - 1) / 2) N
    (fun _ _ => 1) hA1 hB1
  rw [hone, one_mul, ← jacobiP_eval_eq_sum_one] at e3a
  have e3b := add_mul_sum_jacobiHomogeneous a b (-1) ((x + 1) / 2) ((x - 1) / 2) (N + 1)
    (fun i j => (i * ((N : ℝ) + 1 + b - j) * (fun _ _ => (1 : ℝ)) (i - 1) j +
      -1 * (((N : ℝ) + 1 + a - i) * j) * (fun _ _ => (1 : ℝ)) i (j - 1)) /
        (((N : ℝ) + 1 + a) * ((N : ℝ) + 1 + b))) hA2 hB2
  rw [hone, one_mul] at e3b
  have E3 := e3a.trans e3b
  rw [show ∀ c₁ c₂ P : ℝ, (c₁ * x + c₂) * P = c₁ * (x * P) + c₂ * P from fun _ _ _ => by ring,
    E1, E2, E3, E0]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, show N + 1 + 1 = N + 2 from rfl]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hij : i + j = N + 2 := mem_antidiagonal.mp hp
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
  rcases i with _ | i
  · obtain rfl : j = N + 2 := by omega
    push_cast at hA1 hB1 hA2 hB2 ⊢
    field_simp
    ring
  rcases j with _ | j
  · obtain rfl : i = N + 1 := by omega
    push_cast at hA1 hB1 hA2 hB2 ⊢
    field_simp
    ring
  obtain rfl : N = i + j := by omega
  simp only [Nat.add_sub_cancel]
  push_cast at hA1 hB1 hA2 hB2 ⊢
  field_simp
  ring

/-- **The recurrence relation** [BDeSS06d, §3] (preprint, p. 14): for `a, b > −1` and `n ≥ 2`,
`2n(a + b + n)(a + b + 2n − 2) P_n^{(a,b)}(x) = [(a + b + 2n − 2)₃ x + (a² − b²)(a + b + 2n − 1)]
P_{n−1}^{(a,b)}(x) − 2(a + n − 1)(b + n − 1)(a + b + 2n) P_{n−2}^{(a,b)}(x)`, with `(c)₃` the
Pochhammer symbol `c(c + 1)(c + 2)`. -/
theorem jacobiP_recurrence {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    2 * n * (a + b + n) * (a + b + 2 * n - 2) * (jacobiP n a b).eval x =
      ((ascPochhammer ℝ 3).eval (a + b + 2 * n - 2) * x + (a ^ 2 - b ^ 2) * (a + b + 2 * n - 1)) *
          (jacobiP (n - 1) a b).eval x -
        2 * (a + n - 1) * (b + n - 1) * (a + b + 2 * n) * (jacobiP (n - 2) a b).eval x := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel, show N + 2 - 1 = N + 1 by omega] using
    jacobiP_recurrence_add_two ha hb N x

end ClassicalAnalysis
