/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.SeparatelyMonogenic

/-!
# Lemma 4.4 for every codegree: the Jacobi factors `S_{s,k,ℓ}`

For a splitting `ℝ^m = ℝ^{m₁} × ℝ^{m₂}` with vector variables `x₁`, `x₂`, Theorem 4.5 of
[DSS92, II.4, p. 262] builds the basis of `M⁺(m; s; C)` out of the products
`M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ}(x₁, x₂) P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`, whose factor
`S_{s,k,ℓ}` Lemma 4.4 ([DSS92, II.4, Lemma 4.4, p. 260]) writes with Jacobi polynomials in
`t = (r₁² − r₂²)/(r₁² + r₂²)`. `Polynomial/SeparatelyMonogenic.lean` proves the members of
codegree `s − k − ℓ ≤ 3`; this file proves Lemma 4.4 for every codegree, and with it the
membership `M^{(i,j)}_{k,ℓ} ∈ M⁺(m; s)` claimed in the proof of Theorem 4.5 (p. 263).

* **Jacobi polynomials** (`jacobiPolynomial`), by the classical explicit sum
  `P_N^{(a,b)}(t) = ∑_{i+j=N} (N + a choose i)(N + b choose j) ((t + 1)/2)^i ((t − 1)/2)^j` with
  binomial coefficients of real upper argument (`realChoose`, which agrees with `Nat.choose` on
  naturals, `realChoose_natCast`); `P₀ = 1`, `P₁^{(a,b)}(t) = (a + 1) + (a + b + 2)(t − 1)/2`.
  Their homogeneous form is `(u + v)^N P_N^{(a,b)}((u − v)/(u + v)) =
  ∑_{i+j=N} (N + a choose i)(N + b choose j)(−1)^j u^i v^j`
  (`add_pow_mul_jacobiPolynomial_eval`), so that with `u = r₁²`, `v = r₂²` the factors of
  Lemma 4.4 are polynomials (`jacobiHomogeneousMul`).
* **Lemma 4.4 (i)** (`jacobiFactorEven_mem`): for `s = k + ℓ + 2n`, `n ≥ 1`, and
  `f ∈ M⁺_{(k,ℓ)}`, `(r₁² + r₂²)^{n−1}[(r₁² + r₂²) P_n^{(ℓ+m₂/2−1, k+m₁/2−1)}(t)
  − x₁x₂ P_{n−1}^{(ℓ+m₂/2, k+m₁/2)}(t)] f ∈ M⁺(m; s)`, with the parameters as printed.
* **Lemma 4.4 (ii), corrected** (`jacobiFactorOdd_mem`): for `s = k + ℓ + 2n + 1`,
  `(r₁² + r₂²)^n [(ℓ − k − m₁ + 1 − s) x₂ P_n^{(ℓ+m₂/2, k+m₁/2−1)}(t)
  − (k − ℓ − m₂ + 1 − s) x₁ P_n^{(ℓ+m₂/2−1, k+m₁/2)}(t)] f ∈ M⁺(m; s)`. The source prints the two
  parameter pairs interchanged, in the lemma and in `c(t)`, `b(t)` of its proof (pp. 261–262);
  `Polynomial/SeparatelyMonogenic.lean` shows that the printed form fails already for `n = 1`
  (`polynomialDirac_codegreeThree_printed`).
* **Theorem 4.5, membership** (`jacobiFactor_mem`): for every `k + ℓ ≤ s` the factor
  `S_{s,k,ℓ}` (`jacobiFactor`: `1`, the even or the odd form according to `s − k − ℓ`) maps
  `M⁺_{(k,ℓ)}` into `M⁺(m; s)`.

The proof is algebraic: with `r_S² = −x_S²` (`blockRadiusSqMap`), the Dirac operator sends
`r₁^{2i} r₂^{2j} f`, `x₁ r₁^{2i} r₂^{2j} f`, `x₂ r₁^{2i} r₂^{2j} f`, `x₁x₂ r₁^{2i} r₂^{2j} f` to
combinations of the same kind (`blockDirac_add_radialMonomial` and its neighbours), and the
coefficients of the Jacobi factors cancel through `(r + 1)(x choose r + 1) = (x − r)(x choose r)`,
`(r + 1)(x choose r + 1) = x (x − 1 choose r)` and `(x − r)(x choose r) = x (x − 1 choose r)`
(`succ_mul_realChoose_succ`, `succ_mul_realChoose_succ_eq_mul`, `sub_mul_realChoose`),
in place of the source's reduction to the Jacobi differential equation through polar coordinates.

## Conventions and deviations

As in `Polynomial/SeparatelyMonogenic.lean`, the blocks are complementary coordinate sets `S`,
`T`, the source's `x₁², x₂²` in Lemma 4.4 are `r₁², r₂²`, `S_{s,k,ℓ}` multiplies on the left, and
the statements are for every `f ∈ M⁺_{(k,ℓ)}` rather than for the products `P_k^{(i)} P_ℓ^{(j)}`
(which lie in `M⁺_{(k,ℓ)}`, p. 263). The Jacobi polynomials enter only through their
homogeneous form; the source gives no formula for them, and the explicit sum is the classical
one. The orthogonality in `L₂(S^{m−1})` and the basis property of Theorem 4.5 for different `(k, ℓ)`,
and Lemma 4.3, are `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`; the `Γ(0, m)`-valuedness is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

/-! ### Binomial coefficients with real upper argument and the Jacobi polynomials -/

/-- The binomial coefficient `(x choose r) = x (x − 1) ⋯ (x − r + 1) / r!` with real upper
argument `x`, by the recursion `(x choose r + 1) = (x choose r) (x − r) / (r + 1)`. -/
def realChoose (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => realChoose x r * (x - r) / (r + 1)

@[simp]
theorem realChoose_zero (x : ℝ) : realChoose x 0 = 1 := rfl

theorem realChoose_succ (x : ℝ) (r : ℕ) :
    realChoose x (r + 1) = realChoose x r * (x - r) / (r + 1) := rfl

/-- `(r + 1) (x choose r + 1) = (x − r) (x choose r)`. -/
theorem succ_mul_realChoose_succ (x : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * realChoose x (r + 1) = (x - r) * realChoose x r := by
  rw [realChoose_succ]
  field_simp

/-- `(r + 1) (x choose r + 1) = x (x − 1 choose r)`. -/
theorem succ_mul_realChoose_succ_eq_mul (x : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * realChoose x (r + 1) = x * realChoose (x - 1) r := by
  induction r with
  | zero => simp [realChoose_succ]
  | succ r ih =>
      have h1 := succ_mul_realChoose_succ x (r + 1)
      have h2 := succ_mul_realChoose_succ (x - 1) r
      have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
      refine mul_left_cancel₀ hr ?_
      push_cast at h1 h2 ⊢
      linear_combination ((r : ℝ) + 1) * h1 + (x - r - 1) * ih - x * h2

/-- `(x − r) (x choose r) = x (x − 1 choose r)`. -/
theorem sub_mul_realChoose (x : ℝ) (r : ℕ) :
    (x - r) * realChoose x r = x * realChoose (x - 1) r := by
  rw [← succ_mul_realChoose_succ, succ_mul_realChoose_succ_eq_mul]

/-- `(n choose r)` for a natural upper argument is the usual binomial coefficient. -/
theorem realChoose_natCast (m r : ℕ) : realChoose m r = m.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [realChoose_succ, ih]
      rcases le_or_gt r m with h | h
      · have h' : ((m.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((m.choose r * (m - r) : ℕ) : ℝ) :=
          congrArg _ (Nat.choose_succ_right_eq m r)
        push_cast [Nat.cast_sub h] at h'
        rw [← h']
        field_simp
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
        simp

/-- **The Jacobi polynomial** `P_N^{(a,b)}(t) = ∑_{i+j=N} (N + a choose i) (N + b choose j)
((t + 1)/2)^i ((t − 1)/2)^j`, the classical explicit sum; [DSS92, II.4, Lemma 4.4, p. 260] uses
the Jacobi polynomials without writing them out. -/
def jacobiPolynomial (N : ℕ) (a b : ℝ) : Polynomial ℝ :=
  ∑ q ∈ antidiagonal N, Polynomial.C (realChoose (N + a) q.1 * realChoose (N + b) q.2) *
    (Polynomial.C (1 / 2) * (Polynomial.X + 1)) ^ q.1 *
      (Polynomial.C (1 / 2) * (Polynomial.X - 1)) ^ q.2

/-- The values of `P_N^{(a,b)}`. -/
theorem jacobiPolynomial_eval (N : ℕ) (a b t : ℝ) :
    (jacobiPolynomial N a b).eval t = ∑ q ∈ antidiagonal N,
      realChoose (N + a) q.1 * realChoose (N + b) q.2 * ((t + 1) / 2) ^ q.1 *
        ((t - 1) / 2) ^ q.2 := by
  simp only [jacobiPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  refine sum_congr rfl fun q _ => ?_
  ring

/-- `P₀^{(a,b)} = 1`. -/
theorem jacobiPolynomial_zero_eval (a b t : ℝ) : (jacobiPolynomial 0 a b).eval t = 1 := by
  simp [jacobiPolynomial_eval]

/-- `P₁^{(a,b)}(t) = (a + 1) + (a + b + 2)(t − 1)/2`, the form used in
`Polynomial/SeparatelyMonogenic.lean`. -/
theorem jacobiPolynomial_one_eval (a b t : ℝ) :
    (jacobiPolynomial 1 a b).eval t = (a + 1) + (a + b + 2) * (t - 1) / 2 := by
  rw [jacobiPolynomial_eval, Nat.sum_antidiagonal_succ]
  simp [realChoose_succ]
  ring

/-- **The homogeneous form of `P_N^{(a,b)}`**: for `u + v ≠ 0`,
`(u + v)^N P_N^{(a,b)}((u − v)/(u + v))
= ∑_{i+j=N} (N + a choose i) (N + b choose j) (−1)^j u^i v^j`,
a polynomial in `u = r₁²`, `v = r₂²` ([DSS92, II.4, Lemma 4.4, p. 260], where
`t = (r₁² − r₂²)/(r₁² + r₂²)`). -/
theorem add_pow_mul_jacobiPolynomial_eval (N : ℕ) (a b u v : ℝ) (huv : u + v ≠ 0) :
    (u + v) ^ N * (jacobiPolynomial N a b).eval ((u - v) / (u + v)) =
      ∑ q ∈ antidiagonal N,
        realChoose (N + a) q.1 * realChoose (N + b) q.2 * (-1) ^ q.2 * u ^ q.1 * v ^ q.2 := by
  have h1 : ((u - v) / (u + v) + 1) / 2 = u / (u + v) := by field_simp; ring
  have h2 : ((u - v) / (u + v) - 1) / 2 = -v / (u + v) := by field_simp; ring
  rw [jacobiPolynomial_eval, h1, h2, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← mem_antidiagonal.mp hq, div_pow, div_pow, neg_pow, pow_add]
  field_simp

/-! ### The operators `r_S²` and their powers -/

/-- Multiplication by `r_S² = −x_S²` as a real-linear map; it agrees with `blockRadiusSqMul`
(`blockRadiusSqMap_eq`). -/
def blockRadiusSqMap {n : ℕ} (S : Finset (Fin n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  -((blockPosition S).comp (blockPosition S))

theorem blockRadiusSqMap_apply {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockRadiusSqMap S f = -blockPosition S (blockPosition S f) := rfl

/-- `blockRadiusSqMap S f = ∑_{i ∈ S} xᵢ² f`. -/
theorem blockRadiusSqMap_eq {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockRadiusSqMap S f = blockRadiusSqMul S f := by
  rw [blockRadiusSqMap_apply, blockRadiusSq_eq]

/-- `r_S²` commutes with `x_S`. -/
theorem commute_blockPosition_blockRadiusSqMap_self {n : ℕ} (S : Finset (Fin n)) :
    Commute (blockPosition S) (blockRadiusSqMap S) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, blockRadiusSqMap_apply, map_neg]

/-- `r_S²` commutes with `x_T` for disjoint blocks. -/
theorem commute_blockPosition_blockRadiusSqMap {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) : Commute (blockPosition T) (blockRadiusSqMap S) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, blockRadiusSqMap_apply, map_neg,
    blockPosition_blockPosition_of_disjoint h, neg_neg]

/-- `r_S²` commutes with `∂_{x_T}` for disjoint blocks. -/
theorem commute_blockDirac_blockRadiusSqMap {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) : Commute (blockDirac T) (blockRadiusSqMap S) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, blockRadiusSqMap_apply, map_neg,
    blockDirac_blockPosition_of_disjoint h.symm, neg_neg]

/-- `r_S²` commutes with `E_T` for disjoint blocks. -/
theorem commute_blockEuler_blockRadiusSqMap {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) : Commute (blockEuler T) (blockRadiusSqMap S) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, blockRadiusSqMap_apply, map_neg,
    blockEuler_blockPosition_comm h.symm]

/-- `r_S²` and `r_T²` commute. -/
theorem commute_blockRadiusSqMap {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    Commute (blockRadiusSqMap S) (blockRadiusSqMap T) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, blockRadiusSqMap_apply, map_neg, neg_neg,
    blockPosition_blockPosition_of_disjoint h]

/-- `E_S r_S^{2i} g = r_S^{2i} E_S g + 2i r_S^{2i} g`. -/
theorem blockEuler_blockRadiusSqMap_pow {n : ℕ} (S : Finset (Fin n)) (i : ℕ)
    (g : CliffordPolynomial n) :
    blockEuler S ((blockRadiusSqMap S ^ i) g) =
      (blockRadiusSqMap S ^ i) (blockEuler S g) + (2 * i : ℝ) • (blockRadiusSqMap S ^ i) g := by
  induction i with
  | zero => simp
  | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, blockRadiusSqMap_apply, map_neg,
        blockEuler_blockPosition_self, map_add, ih, map_smul]
      push_cast
      module

section Block

variable {n : ℕ} {S : Finset (Fin n)} {g : CliffordPolynomial n} {κ : ℝ}

/-- For `E_S g = κ g`, `E_S r_S^{2i} g = (2i + κ) r_S^{2i} g`. -/
theorem blockEuler_blockRadiusSqMap_pow_of (hE : blockEuler S g = κ • g) (i : ℕ) :
    blockEuler S ((blockRadiusSqMap S ^ i) g) = (2 * i + κ) • (blockRadiusSqMap S ^ i) g := by
  rw [blockEuler_blockRadiusSqMap_pow, hE, map_smul, add_smul, add_comm]

/-- One step of the recursion: `∂_{x_S} r_S^{2i+2} g = (2i + 2) x_S r_S^{2i} g` from the value of
`∂_{x_S} x_S r_S^{2i} g`. -/
private theorem blockDirac_blockRadiusSqMap_pow_succ_of (hE : blockEuler S g = κ • g) (i : ℕ)
    (h : blockDirac S (blockPosition S ((blockRadiusSqMap S ^ i) g)) =
      -((2 * i + 2 * κ + S.card : ℝ) • (blockRadiusSqMap S ^ i) g)) :
    blockDirac S ((blockRadiusSqMap S ^ (i + 1)) g) =
      (2 * (i + 1 : ℕ) : ℝ) • blockPosition S ((blockRadiusSqMap S ^ i) g) := by
  rw [pow_succ', Module.End.mul_apply, blockRadiusSqMap_apply, map_neg,
    blockDirac_blockPosition_self, h, blockEuler_blockPosition_self,
    blockEuler_blockRadiusSqMap_pow_of hE]
  simp only [map_neg, map_smul]
  push_cast
  module

/-- **`∂_{x_S} x_S r_S^{2i} g = −(2i + 2κ + m) r_S^{2i} g`** for `∂_{x_S} g = 0`, `E_S g = κ g`,
`m = #S`. -/
theorem blockDirac_blockPosition_blockRadiusSqMap_pow (hD : blockDirac S g = 0)
    (hE : blockEuler S g = κ • g) (i : ℕ) :
    blockDirac S (blockPosition S ((blockRadiusSqMap S ^ i) g)) =
      -((2 * i + 2 * κ + S.card : ℝ) • (blockRadiusSqMap S ^ i) g) := by
  induction i with
  | zero =>
      rw [pow_zero, Module.End.one_apply, blockDirac_blockPosition_self, hD, hE, map_zero]
      push_cast
      module
  | succ i ih =>
      have hXX : blockPosition S (blockPosition S ((blockRadiusSqMap S ^ i) g)) =
          -(blockRadiusSqMap S ^ (i + 1)) g := by
        rw [pow_succ', Module.End.mul_apply, blockRadiusSqMap_apply, neg_neg]
      rw [blockDirac_blockPosition_self, blockDirac_blockRadiusSqMap_pow_succ_of hE i ih,
        blockEuler_blockRadiusSqMap_pow_of hE, map_smul, hXX]
      push_cast
      module

/-- **`∂_{x_S} r_S^{2i} g = 2i x_S r_S^{2i−2} g`** for `∂_{x_S} g = 0`, `E_S g = κ g`. -/
theorem blockDirac_blockRadiusSqMap_pow (hD : blockDirac S g = 0)
    (hE : blockEuler S g = κ • g) (i : ℕ) :
    blockDirac S ((blockRadiusSqMap S ^ i) g) =
      (2 * i : ℝ) • blockPosition S ((blockRadiusSqMap S ^ (i - 1)) g) := by
  cases i with
  | zero => simp [hD]
  | succ i =>
      rw [blockDirac_blockRadiusSqMap_pow_succ_of hE i
        (blockDirac_blockPosition_blockRadiusSqMap_pow hD hE i), Nat.add_sub_cancel]

end Block

/-! ### The building blocks `x_1^{ε₁} x_2^{ε₂} r_1^{2i} r_2^{2j} f` -/

/-- The polynomial `r_S^{2i} r_T^{2j} f`. -/
def radialMonomial {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  (blockRadiusSqMap S ^ i) ((blockRadiusSqMap T ^ j) f)

/-- **The homogeneous Jacobi operator** `f ↦ (r_S² + r_T²)^N P_N^{(a,b)}(t) f`,
`t = (r_S² − r_T²)/(r_S² + r_T²)`, written as
`∑_{i+j=N} (N + a choose i) (N + b choose j) (−1)^j r_S^{2i} r_T^{2j} f`
(`add_pow_mul_jacobiPolynomial_eval`; [DSS92, II.4, Lemma 4.4, p. 260]). -/
def jacobiHomogeneousMul {n : ℕ} (S T : Finset (Fin n)) (N : ℕ) (a b : ℝ)
    (f : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ q ∈ antidiagonal N, (realChoose (N + a) q.1 * realChoose (N + b) q.2 * (-1) ^ q.2) •
    radialMonomial S T q.1 q.2 f

section Members

variable {n : ℕ} {S T : Finset (Fin n)} {k l : ℕ} {f : CliffordPolynomial n}

/-- `x_T r_S^{2i} = r_S^{2i} x_T` for disjoint blocks. -/
theorem blockPosition_blockRadiusSqMap_pow (h : Disjoint S T) (i : ℕ)
    (g : CliffordPolynomial n) :
    blockPosition T ((blockRadiusSqMap S ^ i) g) = (blockRadiusSqMap S ^ i) (blockPosition T g) :=
  LinearMap.congr_fun ((commute_blockPosition_blockRadiusSqMap h).pow_right i).eq g

/-- `∂_{x_T} r_S^{2i} = r_S^{2i} ∂_{x_T}` for disjoint blocks. -/
theorem blockDirac_blockRadiusSqMap_pow_of_disjoint (h : Disjoint S T) (i : ℕ)
    (g : CliffordPolynomial n) :
    blockDirac T ((blockRadiusSqMap S ^ i) g) = (blockRadiusSqMap S ^ i) (blockDirac T g) :=
  LinearMap.congr_fun ((commute_blockDirac_blockRadiusSqMap h).pow_right i).eq g

/-- `E_T r_S^{2i} = r_S^{2i} E_T` for disjoint blocks. -/
theorem blockEuler_blockRadiusSqMap_pow_of_disjoint (h : Disjoint S T) (i : ℕ)
    (g : CliffordPolynomial n) :
    blockEuler T ((blockRadiusSqMap S ^ i) g) = (blockRadiusSqMap S ^ i) (blockEuler T g) :=
  LinearMap.congr_fun ((commute_blockEuler_blockRadiusSqMap h).pow_right i).eq g

/-- `E_S x_S w + E_T x_S w = x_S (E_S w + E_T w) + x_S w` for disjoint blocks. -/
theorem blockEuler_add_blockPosition_left (h : Disjoint S T) (w : CliffordPolynomial n) :
    blockEuler S (blockPosition S w) + blockEuler T (blockPosition S w) =
      blockPosition S (blockEuler S w + blockEuler T w) + blockPosition S w := by
  rw [blockEuler_blockPosition_self, blockEuler_blockPosition_comm h.symm, map_add]
  abel

/-- `E_S x_T w + E_T x_T w = x_T (E_S w + E_T w) + x_T w` for disjoint blocks. -/
theorem blockEuler_add_blockPosition_right (h : Disjoint S T) (w : CliffordPolynomial n) :
    blockEuler S (blockPosition T w) + blockEuler T (blockPosition T w) =
      blockPosition T (blockEuler S w + blockEuler T w) + blockPosition T w := by
  rw [add_comm, blockEuler_add_blockPosition_left h.symm, add_comm (blockEuler T w)]

/-- For `f ∈ M⁺_{(k,ℓ)}`, `r_T^{2j} f` is killed by `∂_{x_S}`. -/
theorem blockDirac_blockRadiusSqMap_pow_right (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (j : ℕ) :
    blockDirac S ((blockRadiusSqMap T ^ j) f) = 0 := by
  rw [blockDirac_blockRadiusSqMap_pow_of_disjoint hST.symm,
    (mem_separatelyMonogenicSubmodule.mp hf).1, map_zero]

/-- For `f ∈ M⁺_{(k,ℓ)}`, `E_S r_T^{2j} f = k r_T^{2j} f`. -/
theorem blockEuler_blockRadiusSqMap_pow_right (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (j : ℕ) :
    blockEuler S ((blockRadiusSqMap T ^ j) f) = (k : ℝ) • (blockRadiusSqMap T ^ j) f := by
  rw [blockEuler_blockRadiusSqMap_pow_of_disjoint hST.symm,
    (mem_separatelyMonogenicSubmodule.mp hf).2.2.1, map_smul]

/-- `∂ₓ (r_S^{2i} r_T^{2j} f) = 2i x_S r_S^{2i−2} r_T^{2j} f + 2j x_T r_S^{2i} r_T^{2j−2} f` for
`f ∈ M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_radialMonomial (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (i j : ℕ) :
    blockDirac S (radialMonomial S T i j f) + blockDirac T (radialMonomial S T i j f) =
      (2 * i : ℝ) • blockPosition S (radialMonomial S T (i - 1) j f) +
        (2 * j : ℝ) • blockPosition T (radialMonomial S T i (j - 1) f) := by
  obtain ⟨-, hDT, -, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  simp only [radialMonomial]
  rw [blockDirac_blockRadiusSqMap_pow (blockDirac_blockRadiusSqMap_pow_right hST hf j)
    (blockEuler_blockRadiusSqMap_pow_right hST hf j),
    blockDirac_blockRadiusSqMap_pow_of_disjoint hST,
    blockDirac_blockRadiusSqMap_pow hDT hET, map_smul, ← blockPosition_blockRadiusSqMap_pow hST]

/-- `∂ₓ (x_S x_T r_S^{2i} r_T^{2j} f) = (2j + 2ℓ + m₂) x_S r_S^{2i} r_T^{2j} f
− (2i + 2k + m₁) x_T r_S^{2i} r_T^{2j} f` for `f ∈ M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_blockPosition_blockPosition (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (i j : ℕ) :
    blockDirac S (blockPosition S (blockPosition T (radialMonomial S T i j f))) +
        blockDirac T (blockPosition S (blockPosition T (radialMonomial S T i j f))) =
      (2 * j + 2 * l + T.card : ℝ) • blockPosition S (radialMonomial S T i j f) -
        (2 * i + 2 * k + S.card : ℝ) • blockPosition T (radialMonomial S T i j f) := by
  obtain ⟨-, hDT, -, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  have hD : blockDirac S (blockPosition T ((blockRadiusSqMap T ^ j) f)) = 0 := by
    rw [blockDirac_blockPosition_of_disjoint hST, blockDirac_blockRadiusSqMap_pow_right hST hf,
      map_zero, neg_zero]
  have hE : blockEuler S (blockPosition T ((blockRadiusSqMap T ^ j) f)) =
      (k : ℝ) • blockPosition T ((blockRadiusSqMap T ^ j) f) := by
    rw [blockEuler_blockPosition_comm hST, blockEuler_blockRadiusSqMap_pow_right hST hf, map_smul]
  simp only [radialMonomial]
  rw [blockPosition_blockRadiusSqMap_pow hST,
    blockDirac_blockPosition_blockRadiusSqMap_pow hD hE,
    blockDirac_blockPosition_of_disjoint hST.symm, blockDirac_blockRadiusSqMap_pow_of_disjoint hST,
    blockDirac_blockPosition_blockRadiusSqMap_pow hDT hET]
  simp only [map_neg, map_smul]
  module

/-- `∂ₓ (x_S r_S^{2i} r_T^{2j} f) = −(2i + 2k + m₁) r_S^{2i} r_T^{2j} f
− 2j x_S x_T r_S^{2i} r_T^{2j−2} f` for `f ∈ M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_blockPosition_left (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (i j : ℕ) :
    blockDirac S (blockPosition S (radialMonomial S T i j f)) +
        blockDirac T (blockPosition S (radialMonomial S T i j f)) =
      -((2 * i + 2 * k + S.card : ℝ) • radialMonomial S T i j f) -
        (2 * j : ℝ) • blockPosition S (blockPosition T (radialMonomial S T i (j - 1) f)) := by
  obtain ⟨-, hDT, -, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  simp only [radialMonomial]
  rw [blockDirac_blockPosition_blockRadiusSqMap_pow
    (blockDirac_blockRadiusSqMap_pow_right hST hf j)
    (blockEuler_blockRadiusSqMap_pow_right hST hf j),
    blockDirac_blockPosition_of_disjoint hST.symm, blockDirac_blockRadiusSqMap_pow_of_disjoint hST,
    blockDirac_blockRadiusSqMap_pow hDT hET, map_smul, map_smul,
    ← blockPosition_blockRadiusSqMap_pow hST]
  module

/-- `∂ₓ (x_T r_S^{2i} r_T^{2j} f) = 2i x_S x_T r_S^{2i−2} r_T^{2j} f
− (2j + 2ℓ + m₂) r_S^{2i} r_T^{2j} f` for `f ∈ M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_blockPosition_right (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (i j : ℕ) :
    blockDirac S (blockPosition T (radialMonomial S T i j f)) +
        blockDirac T (blockPosition T (radialMonomial S T i j f)) =
      (2 * i : ℝ) • blockPosition S (blockPosition T (radialMonomial S T (i - 1) j f)) -
        (2 * j + 2 * l + T.card : ℝ) • radialMonomial S T i j f := by
  obtain ⟨-, hDT, -, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  simp only [radialMonomial]
  rw [blockDirac_blockPosition_of_disjoint hST,
    blockDirac_blockRadiusSqMap_pow (blockDirac_blockRadiusSqMap_pow_right hST hf j)
      (blockEuler_blockRadiusSqMap_pow_right hST hf j),
    blockPosition_blockRadiusSqMap_pow hST, blockDirac_blockRadiusSqMap_pow_of_disjoint hST,
    blockDirac_blockPosition_blockRadiusSqMap_pow hDT hET, map_smul,
    blockPosition_blockPosition_of_disjoint hST]
  simp only [map_neg, map_smul]
  module

/-- `(E_S + E_T)(r_S^{2i} r_T^{2j} f) = (2i + 2j + k + ℓ) r_S^{2i} r_T^{2j} f` for
`f ∈ M⁺_{(k,ℓ)}`. -/
theorem blockEuler_add_radialMonomial (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (i j : ℕ) :
    blockEuler S (radialMonomial S T i j f) + blockEuler T (radialMonomial S T i j f) =
      (2 * i + 2 * j + k + l : ℝ) • radialMonomial S T i j f := by
  obtain ⟨-, -, -, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  simp only [radialMonomial]
  rw [blockEuler_blockRadiusSqMap_pow_of
    (blockEuler_blockRadiusSqMap_pow_right hST hf j),
    blockEuler_blockRadiusSqMap_pow_of_disjoint hST,
    blockEuler_blockRadiusSqMap_pow_of hET, map_smul]
  module

/-- The total Dirac operator `∂ₓ = ∂_{x_S} + ∂_{x_T}` on the even combinations
`∑_{i+j=N+1} A_{ij} r_S^{2i} r_T^{2j} f − x_S x_T ∑_{i+j=N} D_{ij} r_S^{2i} r_T^{2j} f`. -/
theorem blockDirac_add_even (hST : Disjoint S T) (hf : f ∈ separatelyMonogenicSubmodule S T k l)
    (N : ℕ) (A D : ℕ × ℕ → ℝ) :
    (blockDirac S + blockDirac T)
        (∑ q ∈ antidiagonal (N + 1), A q • radialMonomial S T q.1 q.2 f -
          blockPosition S (blockPosition T
            (∑ q ∈ antidiagonal N, D q • radialMonomial S T q.1 q.2 f))) =
      ∑ q ∈ antidiagonal N,
        ((2 * (q.1 + 1) * A (q.1 + 1, q.2) - (2 * q.2 + 2 * l + T.card) * D q) •
            blockPosition S (radialMonomial S T q.1 q.2 f) +
          (2 * (q.2 + 1) * A (q.1, q.2 + 1) + (2 * q.1 + 2 * k + S.card) * D q) •
            blockPosition T (radialMonomial S T q.1 q.2 f)) := by
  have hA : ∑ q ∈ antidiagonal (N + 1), A q • (blockDirac S + blockDirac T)
        (radialMonomial S T q.1 q.2 f) =
      ∑ q ∈ antidiagonal N, ((2 * (q.1 + 1) * A (q.1 + 1, q.2)) •
          blockPosition S (radialMonomial S T q.1 q.2 f) +
        (2 * (q.2 + 1) * A (q.1, q.2 + 1)) • blockPosition T (radialMonomial S T q.1 q.2 f)) := by
    simp only [LinearMap.add_apply, blockDirac_add_radialMonomial hST hf, smul_add,
      sum_add_distrib]
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, mul_zero, zero_smul, smul_zero, zero_add, Nat.add_sub_cancel]
    congr 1 <;> refine sum_congr rfl fun q _ => ?_ <;> push_cast <;> module
  simp only [map_sub, map_sum, map_smul]
  rw [hA, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [LinearMap.add_apply, blockDirac_add_blockPosition_blockPosition hST hf]
  module

/-- The total Dirac operator on the odd combinations
`b x_T ∑_{i+j=N} B_{ij} r_S^{2i} r_T^{2j} f − c x_S ∑_{i+j=N} C_{ij} r_S^{2i} r_T^{2j} f`. -/
theorem blockDirac_add_odd (hST : Disjoint S T) (hf : f ∈ separatelyMonogenicSubmodule S T k l)
    (N : ℕ) (b c : ℝ) (B C : ℕ × ℕ → ℝ) :
    (blockDirac S + blockDirac T)
        (b • blockPosition T (∑ q ∈ antidiagonal N, B q • radialMonomial S T q.1 q.2 f) -
          c • blockPosition S (∑ q ∈ antidiagonal N, C q • radialMonomial S T q.1 q.2 f)) =
      ∑ q ∈ antidiagonal N,
        ((c * (2 * q.1 + 2 * k + S.card) * C q - b * (2 * q.2 + 2 * l + T.card) * B q) •
            radialMonomial S T q.1 q.2 f +
          (b * (2 * q.1) * B q) •
            blockPosition S (blockPosition T (radialMonomial S T (q.1 - 1) q.2 f)) +
          (c * (2 * q.2) * C q) •
            blockPosition S (blockPosition T (radialMonomial S T q.1 (q.2 - 1) f))) := by
  simp only [map_sub, map_sum, map_smul, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, blockDirac_add_blockPosition_left hST hf,
    blockDirac_add_blockPosition_right hST hf]
  module

/-- The total Euler operator `E = E_S + E_T` on `∑_{i+j=N} A_{ij} r_S^{2i} r_T^{2j} f`. -/
theorem blockEuler_add_sum (hST : Disjoint S T) (hf : f ∈ separatelyMonogenicSubmodule S T k l)
    (N : ℕ) (A : ℕ × ℕ → ℝ) :
    (blockEuler S + blockEuler T) (∑ q ∈ antidiagonal N, A q • radialMonomial S T q.1 q.2 f) =
      (2 * N + k + l : ℝ) • ∑ q ∈ antidiagonal N, A q • radialMonomial S T q.1 q.2 f := by
  simp only [map_sum, map_smul, smul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [LinearMap.add_apply, blockEuler_add_radialMonomial hST hf, ← mem_antidiagonal.mp hq]
  push_cast
  module

/-- `E (x_S w) = x_S (E w) + x_S w` for `E = E_S + E_T`. -/
theorem blockEuler_add_apply_blockPosition_left (hST : Disjoint S T) (w : CliffordPolynomial n) :
    (blockEuler S + blockEuler T) (blockPosition S w) =
      blockPosition S ((blockEuler S + blockEuler T) w) + blockPosition S w := by
  simp only [LinearMap.add_apply, blockEuler_add_blockPosition_left hST]

/-- `E (x_T w) = x_T (E w) + x_T w` for `E = E_S + E_T`. -/
theorem blockEuler_add_apply_blockPosition_right (hST : Disjoint S T) (w : CliffordPolynomial n) :
    (blockEuler S + blockEuler T) (blockPosition T w) =
      blockPosition T ((blockEuler S + blockEuler T) w) + blockPosition T w := by
  simp only [LinearMap.add_apply, blockEuler_add_blockPosition_right hST]

/-- `c₁ = 0 → c₂ = 0 → c₁ v + c₂ w = 0`. -/
private theorem smul_add_smul_eq_zero {c₁ c₂ : ℝ} (v w : CliffordPolynomial n) (h₁ : c₁ = 0)
    (h₂ : c₂ = 0) : c₁ • v + c₂ • w = 0 := by
  rw [h₁, h₂, zero_smul, zero_smul, add_zero]

/-- `(x − r) (x choose r) = x (y choose r)` for `y = x − 1`. -/
private theorem sub_mul_realChoose_of_eq {x y : ℝ} (r : ℕ) (h : y = x - 1) :
    (x - r) * realChoose x r = x * realChoose y r := by
  rw [h, sub_mul_realChoose]

/-- `(r + 1) (x choose r + 1) = x (y choose r)` for `y = x − 1`. -/
private theorem succ_mul_realChoose_succ_eq_mul_of_eq {x y : ℝ} (r : ℕ) (h : y = x - 1) :
    ((r : ℝ) + 1) * realChoose x (r + 1) = x * realChoose y r := by
  rw [h, succ_mul_realChoose_succ_eq_mul]

/-- `(r + 1) (x choose r + 1) = (x − r) (y choose r)` for `y = x`. -/
private theorem succ_mul_realChoose_succ_of_eq {x y : ℝ} (r : ℕ) (h : y = x) :
    ((r : ℝ) + 1) * realChoose x (r + 1) = (x - r) * realChoose y r := by
  rw [h, succ_mul_realChoose_succ]

/-- **Lemma 4.4 (i)** ([DSS92, II.4, Lemma 4.4 (i), p. 260]): for `s = k + ℓ + 2n`, `n ≥ 1`,
`S_{s,k,ℓ} = (r₁² + r₂²)^{n−1}[(r₁² + r₂²) P_n^{(ℓ+m₂/2−1, k+m₁/2−1)}(t)
− x₁x₂ P_{n−1}^{(ℓ+m₂/2, k+m₁/2)}(t)]`, `t = (r₁² − r₂²)/(r₁² + r₂²)`, applied to `f`; here
`n = N + 1`. -/
def jacobiFactorEven {n : ℕ} (S T : Finset (Fin n)) (k l N : ℕ) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  jacobiHomogeneousMul S T (N + 1) ((l : ℝ) + T.card / 2 - 1) ((k : ℝ) + S.card / 2 - 1) f -
    blockPosition S (blockPosition T
      (jacobiHomogeneousMul S T N ((l : ℝ) + T.card / 2) ((k : ℝ) + S.card / 2) f))

/-- **Lemma 4.4 (i)** ([DSS92, II.4, Lemma 4.4 (i), p. 260]): for `s = k + ℓ + 2n`, `n = N + 1`,
and `f ∈ M⁺_{(k,ℓ)}`, `S_{s,k,ℓ} f ∈ M⁺(m; s)`. -/
theorem jacobiFactorEven_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (N : ℕ) {s : ℕ}
    (hs : s = k + l + 2 * (N + 1)) :
    jacobiFactorEven S T k l N f ∈ homogeneousMonogenicSubmodule n s := by
  rw [jacobiFactorEven, jacobiHomogeneousMul, jacobiHomogeneousMul]
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · rw [← LinearMap.add_apply, blockDirac_add_even hST hf]
    refine sum_eq_zero fun q hq => ?_
    obtain ⟨i, j⟩ := q
    rw [mem_antidiagonal] at hq
    subst hq
    refine smul_add_smul_eq_zero _ _ ?_ ?_
    · have h1 := succ_mul_realChoose_succ_of_eq (x := (i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2 - 1))
        (y := (i : ℝ) + j + ((l : ℝ) + T.card / 2)) i (by ring)
      have hy : realChoose ((i : ℝ) + j + ((k : ℝ) + S.card / 2)) j =
          realChoose ((i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2 - 1)) j := by congr 1; ring
      push_cast
      linear_combination
        2 * realChoose ((i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2 - 1)) j * (-1) ^ j * h1 -
          (2 * j + 2 * l + T.card) * realChoose ((i : ℝ) + j + ((l : ℝ) + T.card / 2)) i *
            (-1) ^ j * hy
    · have h2 := succ_mul_realChoose_succ_of_eq (x := (i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2 - 1))
        (y := (i : ℝ) + j + ((k : ℝ) + S.card / 2)) j (by ring)
      have hx : realChoose ((i : ℝ) + j + ((l : ℝ) + T.card / 2)) i =
          realChoose ((i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2 - 1)) i := by congr 1; ring
      push_cast
      linear_combination
        2 * realChoose ((i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2 - 1)) i * (-1) ^ (j + 1) * h2 +
          (2 * i + 2 * k + S.card) * realChoose ((i : ℝ) + j + ((k : ℝ) + S.card / 2)) j *
            (-1) ^ j * hx
  · rw [← LinearMap.add_apply, map_sub, blockEuler_add_sum hST hf,
      blockEuler_add_apply_blockPosition_left hST, blockEuler_add_apply_blockPosition_right hST,
      blockEuler_add_sum hST hf, hs]
    simp only [map_add, map_smul]
    push_cast
    module

/-- The odd combinations are monogenic once their coefficients satisfy the two recurrences. -/
theorem blockDirac_add_odd_eq_zero (hST : Disjoint S T)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (N : ℕ) (b c : ℝ) (B C : ℕ × ℕ → ℝ)
    (h₁ : ∀ q ∈ antidiagonal N,
      c * (2 * q.1 + 2 * k + S.card) * C q - b * (2 * q.2 + 2 * l + T.card) * B q = 0)
    (h₂ : ∀ i j : ℕ, i + j + 1 = N →
      b * (2 * ((i + 1 : ℕ) : ℝ)) * B (i + 1, j) + c * (2 * ((j + 1 : ℕ) : ℝ)) * C (i, j + 1) = 0) :
    (blockDirac S + blockDirac T)
        (b • blockPosition T (∑ q ∈ antidiagonal N, B q • radialMonomial S T q.1 q.2 f) -
          c • blockPosition S (∑ q ∈ antidiagonal N, C q • radialMonomial S T q.1 q.2 f)) = 0 := by
  rw [blockDirac_add_odd hST hf, sum_add_distrib, sum_add_distrib,
    sum_eq_zero fun q hq => by rw [h₁ q hq, zero_smul], zero_add]
  cases N with
  | zero => simp
  | succ N =>
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, zero_add, Nat.add_sub_cancel]
      rw [← sum_add_distrib]
      refine sum_eq_zero fun q hq => ?_
      rw [← add_smul, h₂ q.1 q.2 (by rw [mem_antidiagonal.mp hq]), zero_smul]

/-- **Lemma 4.4 (ii), corrected** ([DSS92, II.4, Lemma 4.4 (ii), p. 260]): for
`s = k + ℓ + 2n + 1`,
`S_{s,k,ℓ} = (r₁² + r₂²)^n [(ℓ − k − m₁ + 1 − s) x₂ P_n^{(ℓ+m₂/2, k+m₁/2−1)}(t)
− (k − ℓ − m₂ + 1 − s) x₁ P_n^{(ℓ+m₂/2−1, k+m₁/2)}(t)]`, `t = (r₁² − r₂²)/(r₁² + r₂²)`, applied
to `f`; the source prints the two Jacobi parameter pairs interchanged (see
`polynomialDirac_codegreeThree_printed` for `n = 1`). -/
def jacobiFactorOdd {n : ℕ} (S T : Finset (Fin n)) (k l N : ℕ) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  ((l : ℝ) - k - S.card + 1 - (k + l + 2 * N + 1 : ℕ)) • blockPosition T
      (jacobiHomogeneousMul S T N ((l : ℝ) + T.card / 2) ((k : ℝ) + S.card / 2 - 1) f) -
    ((k : ℝ) - l - T.card + 1 - (k + l + 2 * N + 1 : ℕ)) • blockPosition S
      (jacobiHomogeneousMul S T N ((l : ℝ) + T.card / 2 - 1) ((k : ℝ) + S.card / 2) f)

/-- **Lemma 4.4 (ii), corrected** ([DSS92, II.4, Lemma 4.4 (ii), p. 260]): for
`s = k + ℓ + 2n + 1` and `f ∈ M⁺_{(k,ℓ)}`, `S_{s,k,ℓ} f ∈ M⁺(m; s)`. -/
theorem jacobiFactorOdd_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (N : ℕ) {s : ℕ}
    (hs : s = k + l + 2 * N + 1) :
    jacobiFactorOdd S T k l N f ∈ homogeneousMonogenicSubmodule n s := by
  rw [jacobiFactorOdd, jacobiHomogeneousMul, jacobiHomogeneousMul]
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · rw [← LinearMap.add_apply]
    refine blockDirac_add_odd_eq_zero hST hf N _ _ _ _ ?_ ?_
    · rintro ⟨i, j⟩ hq
      rw [mem_antidiagonal] at hq
      subst hq
      have hE := sub_mul_realChoose_of_eq (x := (i : ℝ) + j + ((l : ℝ) + T.card / 2))
        (y := (i : ℝ) + j + ((l : ℝ) + T.card / 2 - 1)) i (by ring)
      have hF := sub_mul_realChoose_of_eq (x := (i : ℝ) + j + ((k : ℝ) + S.card / 2))
        (y := (i : ℝ) + j + ((k : ℝ) + S.card / 2 - 1)) j (by ring)
      push_cast
      linear_combination
        (-4 * ((i : ℝ) + j + ((l : ℝ) + T.card / 2)) *
            realChoose ((i : ℝ) + j + ((l : ℝ) + T.card / 2 - 1)) i * (-1) ^ j) * hF +
          (4 * ((i : ℝ) + j + ((k : ℝ) + S.card / 2)) *
            realChoose ((i : ℝ) + j + ((k : ℝ) + S.card / 2 - 1)) j * (-1) ^ j) * hE
    · rintro i j rfl
      have hE := succ_mul_realChoose_succ_eq_mul_of_eq
        (x := (i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2))
        (y := (i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2 - 1)) i (by ring)
      have hF := succ_mul_realChoose_succ_eq_mul_of_eq
        (x := (i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2))
        (y := (i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2 - 1)) j (by ring)
      push_cast
      linear_combination
        (2 * ((l : ℝ) - k - S.card + 1 - (k + l + 2 * (i + j + 1) + 1)) *
            realChoose ((i : ℝ) + j + 1 + ((k : ℝ) + S.card / 2 - 1)) j * (-1) ^ j) * hE +
          (2 * ((k : ℝ) - l - T.card + 1 - (k + l + 2 * (i + j + 1) + 1)) *
            realChoose ((i : ℝ) + j + 1 + ((l : ℝ) + T.card / 2 - 1)) i * (-1) ^ (j + 1)) * hF
  · rw [← LinearMap.add_apply, map_sub, map_smul, map_smul,
      blockEuler_add_apply_blockPosition_right hST, blockEuler_add_apply_blockPosition_left hST,
      blockEuler_add_sum hST hf, blockEuler_add_sum hST hf, hs]
    simp only [map_smul]
    push_cast
    module

/-- **The factor `S_{s,k,ℓ}` of Theorem 4.5** ([DSS92, II.4, Lemma 4.4, p. 260; Theorem 4.5,
p. 262]) applied to `f`: `f` itself for `s = k + ℓ`, `jacobiFactorEven` for even `s − k − ℓ ≥ 2`
and `jacobiFactorOdd` (corrected) for odd `s − k − ℓ`. -/
def jacobiFactor {n : ℕ} (S T : Finset (Fin n)) (s k l : ℕ) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  if s = k + l then f
  else if Even (s - (k + l)) then jacobiFactorEven S T k l ((s - (k + l)) / 2 - 1) f
  else jacobiFactorOdd S T k l ((s - (k + l)) / 2) f

/-- **Each `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ} P_k^{(i)} P_ℓ^{(j)}` lies in `M⁺(m; s)`**
([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263], with Lemma 4.4 corrected): for
`k + ℓ ≤ s` and every `f ∈ M⁺_{(k,ℓ)}`, `S_{s,k,ℓ} f ∈ M⁺(m; s)`. -/
theorem jacobiFactor_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) {s : ℕ} (hkl : k + l ≤ s) :
    jacobiFactor S T s k l f ∈ homogeneousMonogenicSubmodule n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rcases Nat.even_or_odd' d with ⟨N, rfl | rfl⟩
  · cases N with
    | zero => simpa [jacobiFactor] using separatelyMonogenicSubmodule_le hST hcov k l hf
    | succ N =>
        have hd : k + l + 2 * (N + 1) ≠ k + l := by omega
        have he : Even (2 * (N + 1)) := even_two_mul _
        simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, he]
        rw [show 2 * (N + 1) / 2 - 1 = N by omega]
        exact jacobiFactorEven_mem hST hcov hf N rfl
  · have hd : k + l + (2 * N + 1) ≠ k + l := by omega
    have ho : ¬Even (2 * N + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N)
    simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, ho]
    rw [show (2 * N + 1) / 2 = N by omega]
    exact jacobiFactorOdd_mem hST hcov hf N (by omega)

end Members

end CliffordAnalysis
