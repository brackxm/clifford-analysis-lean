/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CauchyKernelFueterExpansion

/-!
# The Fueter expansions summed over combinations

[BDS82, 11.2.2, p. 68] attaches a Fueter polynomial `V_{l₁…l_k}` to every *combination*
`(l₁, …, l_k)` of `k` elements out of `{1, …, m}`, repetitions allowed, and the expansions
[BDS82, 11.2.5, p. 69], [BDS82, 11.3.4, (11.4), p. 73], [BDS82, 11.3.8, p. 76] and
[BDS82, 11.4.2, (11.10)–(11.11), p. 78] sum over these combinations:

`P_k(x) = ∑_{(l₁,…,l_k)} V_{l₁…l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P_k`   (11.2.5)
`f(x) = ∑ₖ ∑_{(l₁,…,l_k)} V_{l₁…l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`   (11.4)
`E(y − x) = ∑ₖ ∑_{(l₁,…,l_k)} V_{l₁…l_k}(x) W_{l₁…l_k}(y)`   (11.10)
`        = ∑ₖ ∑_{(l₁,…,l_k)} W_{l₁…l_k}(y) V_{l₁…l_k}(x)`   (11.11)

A combination is a multi-index `α` with `|α| = k`, and `V_α = CK(x^α/α!)` is `ckBookFueterPolynomial
α`. The neighbouring modules (`CKSmooth/TaylorSpatial.lean`,
`FunctionTheory/CauchyKernelFueterExpansion.lean`) state these expansions as `(1/k!) ∑_l` over all
ordered sequences `l ∈ {1,…,n}^k` with `V_l = CK(x^{α(l)})`, `α!` times the source's `V_α`. This
file proves the regrouping and restates the expansions in the source's form.

## Main results

* `sum_ckWordExponent_eq_sum_ckWordExponents` — **the regrouping**: for any function `h` of
  multi-indices, `∑_{l ∈ {1,…,n}^k} h(α(l)) = ∑_{|α| = k} (k; α) h(α)`, `(k; α) = k!/α!` the
  multinomial coefficient, the number of sequences with exponent `α`
  (`card_filter_ckWordExponent_eq_multinomial`).
* `ckSpatialPartialWord_eq_ckSpatialPartialMulti` — at a point of analyticity,
  `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F = ∂^{α(l)} F`.
* `sum_ckFueterSymmetrized_mul_ckSpatialPartialWord` — at a point of analyticity,
  `∑_l V_l(x) ∂_l F(p) = k! ∑_{|α| = k} V_α(x) ∂^α F(p)`, the source's `V_α`.
* `inv_factorial_smul_ckTaylorTerm_eq_sum_ckBookFueterPolynomial` — [BDS82, 11.3.4, (11.4);
  11.3.8]: the `k`-th term `P_k f^{(a)}(a + q)` of the Taylor series about `a` is
  `∑_{|α| = k} V_α(q) ∂^α f(a)`.
* `eventually_hasSum_sum_ckBookFueterPolynomial` — [BDS82, 11.3.4, (11.4); 11.3.8]: near `a`,
  `f(a + q) = ∑ₖ ∑_{|α| = k} V_α(q) ∂^α f(a)`.
* `eq_sum_ckBookFueterPolynomial_of_homogeneous` — [BDS82, 11.2.5]: a monogenic function on
  `ℝ^{n+1}`, homogeneous of degree `k`, is `∑_{|α| = k} V_α ∂^α P(0)`.
* `eqOn_zero_iff_exists_ckSpatialPartialMulti` — [BDS82, 11.3.9] with combinations: on a connected
  open set, `f ≡ 0` iff at some point all `∂^α f`, `α` any multi-index, vanish.
* `hasSum_ckCauchyKernel_sub_ckBookFueterPolynomial`,
  `hasSum_ckCauchyKernel_sub_ckBookFueterPolynomial_right` — **(11.10)–(11.11)**: for
  `|x| < |y|`, `E(y − x) = ∑ₖ ∑_{|α| = k} V_α(x) W_α(y) = ∑ₖ ∑_{|α| = k} W_α(y) V_α(x)`, with
  `W_α(y) = (−1)^{|α|} ∂^α E(y)` (`ckCauchyKernelMultiDeriv_eq`).

## Relation to the source

The model is `ℝ × ℝⁿ` with `∂₀ + D` (the source's `m = n`), `n ≥ 1`, as in
`CKSmooth/TaylorSpatial.lean`. The combinations of the source are the multi-indices `α` of degree
`k`, the finite set `ckWordExponents n k` (`mem_ckWordExponents`), and the source's
`∂_{x_{l₁}} ⋯ ∂_{x_{l_k}}` for a combination is `∂^α`, the derivative along the word of `α`
(`ckSpatialPartialMulti`); `ckSpatialPartialWord_eq_ckSpatialPartialMulti` shows that every ordering
of the combination gives the same derivative. The source's 11.3.8 writes `V^{(a)}(x) = V(x − a)`;
here the point is `a + q` and the polynomial is evaluated at `q`. In 11.2.5 the source's `P_k` is
a homogeneous polynomial; here it is any function monogenic on `ℝ^{n+1}` with `P(t q) = tᵏ P(q)`,
as in `CKSmooth/TaylorSpatial.lean`. The series (11.4) and (11.10)–(11.11) are stated pointwise in
coordinates near `a` (resp. for `|x| < |y|`, Euclidean norm of `ℝ^{n+1}`), without the source's
normal convergence; `E` is `ckCauchyKernel n`, without the factor `1/ω_{m+1}`. The source states
11.3.9 for all sequences `(l₁, …, l_k) ∈ {1, …, m}^k`; that form is
`eqOn_zero_iff_exists_ckSpatialPartialWord`, and the form here quantifies over combinations.

The source passes between sequences and combinations without comment: its proof of 11.2.5 (p. 70)
sums `z_i z_{l₁} ⋯ z_{l_k}` over all `(i, l₁, …, l_k)` with the factor `1/(k + 1)!` and reads the
result as the sum over combinations. Here the regrouping is `Finset.sum_comp` together with the
count `k!/α!` of sequences with exponent `α` (`card_filter_ckWordExponent_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Regrouping sums over sequences by their exponents -/

/-- The multinomial coefficient `(k; α) = k!/α!` for `|α| = k`. -/
theorem multinomial_cast_eq_div {k : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = k) :
    (Nat.multinomial Finset.univ α : ℝ) = (k.factorial : ℝ) / ckExponentFactorial α := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) α
  rw [← Finsupp.degree_eq_sum, hα] at h
  rw [eq_div_iff (ckExponentFactorial_cast_ne_zero α), ckExponentFactorial]
  exact_mod_cast (mul_comm _ _).trans h

/-- **The number of sequences with a given exponent** is the multinomial coefficient: for
`|α| = k`, exactly `(k; α) = k!/α!` sequences `l ∈ {1,…,n}^k` have exponent `α`. -/
theorem card_filter_ckWordExponent_eq_multinomial {k : ℕ} {α : Fin n →₀ ℕ}
    (hα : α.degree = k) :
    (Finset.univ.filter fun l : Fin k → Fin n => ckWordExponent (List.ofFn l) = α).card =
      Nat.multinomial Finset.univ α := by
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (mem_ckWordExponents.2 hα)
  have h := card_filter_ckWordExponent_mul l
  rw [← eq_div_iff (ckExponentFactorial_cast_ne_zero _), ← multinomial_cast_eq_div
    (by rw [degree_ckWordExponent, List.length_ofFn])] at h
  exact_mod_cast h

/-- **Sums over sequences regrouped over combinations**: for a function `h` of multi-indices,
`∑_{l ∈ {1,…,n}^k} h(α(l)) = ∑_{|α| = k} (k; α) h(α)`, `α(l)` the exponent of `l` and
`(k; α)` the multinomial coefficient; the passage between the sums over sequences and over
combinations in [BDS82, 11.2.5, p. 70]. -/
theorem sum_ckWordExponent_eq_sum_ckWordExponents {M : Type*} [AddCommMonoid M] (k : ℕ)
    (h : (Fin n →₀ ℕ) → M) :
    ∑ l : Fin k → Fin n, h (ckWordExponent (List.ofFn l)) =
      ∑ α ∈ ckWordExponents n k, Nat.multinomial Finset.univ α • h α := by
  rw [Finset.sum_comp]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [card_filter_ckWordExponent_eq_multinomial (mem_ckWordExponents.1 hα)]

/-- **The regrouping with real weights**: `∑_{l ∈ {1,…,n}^k} h(α(l)) = ∑_{|α| = k} (k!/α!) h(α)`
in a real vector space. -/
theorem sum_ckWordExponent_eq_sum_ckWordExponents_smul {M : Type*} [AddCommGroup M]
    [Module ℝ M] (k : ℕ) (h : (Fin n →₀ ℕ) → M) :
    ∑ l : Fin k → Fin n, h (ckWordExponent (List.ofFn l)) =
      ∑ α ∈ ckWordExponents n k, ((k.factorial : ℝ) / ckExponentFactorial α) • h α := by
  rw [sum_ckWordExponent_eq_sum_ckWordExponents]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← multinomial_cast_eq_div (mem_ckWordExponents.1 hα), Nat.cast_smul_eq_nsmul]

/-! ## Spatial derivatives along combinations -/

/-- Reindexing a sequence along `Fin.cast` does not change its spatial derivative. -/
theorem ckSpatialPartialWord_comp_cast
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    {k k' : ℕ} (hk : k = k') (l : Fin k' → Fin n) :
    ckSpatialPartialWord F p (fun j => l (Fin.cast hk j)) = ckSpatialPartialWord F p l := by
  subst hk
  rfl

@[deprecated (since := "2026-11-18")]
alias ckSpatialIteratedDeriv_comp_cast := ckSpatialPartialWord_comp_cast

/-- **The derivative along a sequence is the derivative along its combination**: at a point
where `F` is analytic, `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(p) = ∂^α F(p)`, `α` the exponent of `l`. -/
theorem ckSpatialPartialWord_eq_ckSpatialPartialMulti
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : AnalyticAt ℝ (ckCoordinates F) p) {k : ℕ} (l : Fin k → Fin n) :
    ckSpatialPartialWord F p l = ckSpatialPartialMulti F p (ckWordExponent (List.ofFn l)) := by
  set α := ckWordExponent (List.ofFn l) with hα
  have hlen : (ckFueterExponentWord α).length = k := by
    rw [length_ckFueterExponentWord, hα, degree_ckWordExponent, List.length_ofFn]
  rw [ckSpatialPartialMulti,
    ← ckSpatialPartialWord_comp_cast hlen.symm (ckFueterExponentWord α).get]
  apply ckSpatialPartialWord_eq_of_ckWordExponent_eq hF
  have h : List.ofFn (fun j => (ckFueterExponentWord α).get (Fin.cast hlen.symm j)) =
      ckFueterExponentWord α := by
    apply List.ext_get <;> simp [hlen]
  rw [h, ckWordExponent_ckFueterExponentWord]

@[deprecated (since := "2026-11-18")]
alias ckSpatialIteratedDeriv_eq_ckSpatialMultiDeriv := ckSpatialPartialWord_eq_ckSpatialPartialMulti

/-- **A Fueter sum over sequences is `k!` times the sum over combinations**: at a point `p` where
`F` is analytic, `∑_{l ∈ {1,…,n}^k} V_l(x) ∂_l F(p) = k! ∑_{|α| = k} V_α(x) ∂^α F(p)`, with
`V_l = CK(x^{α(l)})` on the left (`ckFueterSymmetrized`) and the source's `V_α = CK(x^α/α!)` on
the right (`ckBookFueterPolynomial`). -/
theorem sum_ckFueterSymmetrized_mul_ckSpatialPartialWord
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : AnalyticAt ℝ (ckCoordinates F) p) (k : ℕ) (x : ℝ × EuclideanPoint n) :
    ∑ l : Fin k → Fin n,
        ckRealize n (ckFueterSymmetrized (List.ofFn l)) x * ckSpatialPartialWord F p l =
      (k.factorial : ℝ) • ∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) x * ckSpatialPartialMulti F p α := by
  simp_rw [ckFueterSymmetrized_eq_ckFueterMonomial,
    ckSpatialPartialWord_eq_ckSpatialPartialMulti hF]
  have hreg := sum_ckWordExponent_eq_sum_ckWordExponents_smul (n := n)
    (M := EuclideanCliffordAlgebra n) k
    fun α => ckRealize n (ckFueterMonomial 1 α) x * ckSpatialPartialMulti F p α
  beta_reduce at hreg
  rw [hreg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ckBookFueterPolynomial, map_smul, Pi.smul_apply, smul_mul_assoc, smul_smul,
    div_eq_mul_inv]

@[deprecated (since := "2026-11-18")]
alias sum_ckFueterSymmetrized_mul_ckSpatialIteratedDeriv :=
  sum_ckFueterSymmetrized_mul_ckSpatialPartialWord

/-- The same with the derivatives on the left:
`∑_{l ∈ {1,…,n}^k} ∂_l F(p) V_l(x) = k! ∑_{|α| = k} ∂^α F(p) V_α(x)`. -/
theorem sum_ckSpatialPartialWord_mul_ckFueterSymmetrized
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : AnalyticAt ℝ (ckCoordinates F) p) (k : ℕ) (x : ℝ × EuclideanPoint n) :
    ∑ l : Fin k → Fin n,
        ckSpatialPartialWord F p l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x =
      (k.factorial : ℝ) • ∑ α ∈ ckWordExponents n k,
        ckSpatialPartialMulti F p α * ckRealize n (ckBookFueterPolynomial α) x := by
  simp_rw [ckFueterSymmetrized_eq_ckFueterMonomial,
    ckSpatialPartialWord_eq_ckSpatialPartialMulti hF]
  have hreg := sum_ckWordExponent_eq_sum_ckWordExponents_smul (n := n)
    (M := EuclideanCliffordAlgebra n) k
    fun α => ckSpatialPartialMulti F p α * ckRealize n (ckFueterMonomial 1 α) x
  beta_reduce at hreg
  rw [hreg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ckBookFueterPolynomial, map_smul, Pi.smul_apply, mul_smul_comm, smul_smul,
    div_eq_mul_inv]

@[deprecated (since := "2026-11-18")]
alias sum_ckSpatialIteratedDeriv_mul_ckFueterSymmetrized :=
  sum_ckSpatialPartialWord_mul_ckFueterSymmetrized

/-! ## The Taylor expansion (11.4) over combinations -/

/-- **The Taylor terms over combinations** [BDS82, 11.3.4, (11.4), p. 73; 11.3.8, p. 76],
`n ≥ 1`: for `F` monogenic on an open `Ω ∋ a`, the `k`-th term of the Taylor series about `a`,
`D^k F(a)(q, …, q)/k!`, is `∑_{|α| = k} V_α(q) ∂^α F(a)`, with the source's
`V_α = CK(x^α/α!)` (`ckBookFueterPolynomial`) and `∂^α` the spatial derivative along `α`. -/
theorem inv_factorial_smul_ckTaylorTerm_eq_sum_ckBookFueterPolynomial (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (k : ℕ) (q : ℝ × EuclideanPoint n) :
    ((k.factorial : ℝ))⁻¹ • ckTaylorTerm F a k q =
      ∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) q * ckSpatialPartialMulti F a α := by
  have hA := analyticOnNhd_ckCoordinates hn hΩ hF a ha
  rw [ckTaylorTerm_eq_sum_ckSpatialPartialWord hn hΩ hF ha k, map_sum, Finset.sum_apply]
  simp_rw [ckRealize_ckRightMul]
  rw [sum_ckFueterSymmetrized_mul_ckSpatialPartialWord hA, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]

/-- **The Taylor expansion (11.4) over combinations** [BDS82, 11.3.4, Theorem, (11.4), p. 73;
11.3.8, Remark, p. 76], `n ≥ 1`: for `F` monogenic on an open `Ω ∋ a`, near `q = 0`,
`F(a + q) = ∑ₖ ∑_{|α| = k} V_α(q) ∂^α F(a)`, in coordinates, with the source's
`V_α = CK(x^α/α!)` (`ckBookFueterPolynomial`). -/
theorem eventually_hasSum_sum_ckBookFueterPolynomial (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω) :
    ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanPoint n), HasSum (fun k => 𝔈 (∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) q * ckSpatialPartialMulti F a α))
      (𝔈 (F (a + q))) := by
  filter_upwards [eventually_hasSum_ckTaylorTerm hn hΩ hF ha] with q hq
  refine hq.congr_fun fun k => ?_
  rw [← inv_factorial_smul_ckTaylorTerm_eq_sum_ckBookFueterPolynomial hn hΩ hF ha k q,
    map_smul]
  rfl

/-- **A homogeneous monogenic function over combinations** [BDS82, 11.2.5, Proposition,
pp. 69–70], `n ≥ 1`: if `P` is monogenic on `ℝ^{n+1}` and homogeneous of degree `k`, then
`P(q) = ∑_{|α| = k} V_α(q) ∂^α P(0)`, the sum running over all combinations of `k` elements out
of `{1, …, n}` with repetitions, with the source's `V_α = CK(x^α/α!)`. -/
theorem eq_sum_ckBookFueterPolynomial_of_homogeneous (hn : 1 ≤ n)
    {P : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hP : SmoothCKMonogenicOnNhd P Set.univ) {k : ℕ}
    (hhom : ∀ (t : ℝ) (q : ℝ × EuclideanPoint n), P (t • q) = t ^ k • P q)
    (q : ℝ × EuclideanPoint n) :
    P q = ∑ α ∈ ckWordExponents n k,
      ckRealize n (ckBookFueterPolynomial α) q * ckSpatialPartialMulti P 0 α := by
  have h := eq_smul_ckRealize_sum_ckSpatialPartialWord hn hP hhom
  rw [← ckTaylorTerm_eq_sum_ckSpatialPartialWord hn isOpen_univ hP (Set.mem_univ 0) k] at h
  rw [congrFun h q, Pi.smul_apply]
  exact inv_factorial_smul_ckTaylorTerm_eq_sum_ckBookFueterPolynomial hn isOpen_univ hP
    (Set.mem_univ 0) k q

/-- **The identity theorem over combinations** [BDS82, 11.3.9, Theorem, pp. 76–77], `n ≥ 1`: a
monogenic function on a connected open set vanishes identically if and only if, at some point `a`
of the set, `∂^α F(a) = 0` for every multi-index `α`. -/
theorem eqOn_zero_iff_exists_ckSpatialPartialMulti (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    Set.EqOn F (fun _ => 0) Ω ↔ ∃ a ∈ Ω, ∀ α : Fin n →₀ ℕ, ckSpatialPartialMulti F a α = 0 := by
  rw [eqOn_zero_iff_exists_ckSpatialPartialWord hn hΩ hΩc hF]
  refine exists_congr fun a => and_congr_right fun ha => ?_
  refine ⟨fun h α => h _ _, fun h k l => ?_⟩
  rw [ckSpatialPartialWord_eq_ckSpatialPartialMulti (analyticOnNhd_ckCoordinates hn hΩ hF a ha)]
  exact h _

@[deprecated (since := "2026-11-18")]
alias eqOn_zero_iff_exists_ckSpatialMultiDeriv := eqOn_zero_iff_exists_ckSpatialPartialMulti

/-! ## The expansions (11.10) and (11.11) over combinations -/

/-- **The derivatives of the Cauchy kernel along combinations** [BDS82, 11.4.2, p. 79]:
`W_α(y) = [∂^α_u E(y − u)]_{u=0}`, the source's `W_{l₁…l_k}` for the combination `α`. -/
def ckCauchyKernelMultiDeriv (y : ℝ × EuclideanPoint n) (α : Fin n →₀ ℕ) :
    EuclideanCliffordAlgebra n :=
  ckCauchyKernelDeriv y (ckFueterExponentWord α).get

/-- **`W_α(y) = (−1)^{|α|} ∂^α E(y)`** [BDS82, 11.4.2, p. 79]. -/
theorem ckCauchyKernelMultiDeriv_eq (y : ℝ × EuclideanPoint n) (α : Fin n →₀ ℕ) :
    ckCauchyKernelMultiDeriv y α =
      (-1 : ℝ) ^ α.degree • ckSpatialPartialMulti (ckCauchyKernel n) y α := by
  rw [ckCauchyKernelMultiDeriv, ckCauchyKernelDeriv_eq, ← length_ckFueterExponentWord]
  rfl

/-- `u ↦ E(y − u)` is analytic at `0` for `y ≠ 0`, `n ≥ 1`. -/
theorem analyticAt_ckCoordinates_ckCauchyKernel_sub (hn : 1 ≤ n) {y : ℝ × EuclideanPoint n}
    (hy : y ≠ 0) : AnalyticAt ℝ (ckCoordinates fun u => ckCauchyKernel n (y - u)) 0 := by
  exact analyticOnNhd_ckCoordinates hn (isOpen_ckCauchyKernelSubDomain y)
    (smoothCKMonogenicOnNhd_ckCauchyKernel_sub y) 0 (by simpa using mem_ckKernelDomain hy)

/-- **The expansion (11.10) over combinations** [BDS82, 11.4.2, (11.10), p. 78], `n ≥ 1`: for
`|x| < |y|`, `E(y − x) = ∑ₖ ∑_{|α| = k} V_α(x) W_α(y)`, with the source's `V_α = CK(x^α/α!)`
(`ckBookFueterPolynomial`) and `W_α(y) = (−1)^{|α|} ∂^α E(y)` (`ckCauchyKernelMultiDeriv_eq`), in
coordinates; `|·|` is the Euclidean norm of `ℝ^{n+1}`. -/
theorem hasSum_ckCauchyKernel_sub_ckBookFueterPolynomial (hn : 1 ≤ n)
    {x y : ℝ × EuclideanPoint n}
    (hxy : ‖(ckSpaceEquiv n).symm x‖ < ‖(ckSpaceEquiv n).symm y‖) :
    HasSum (fun k => 𝔈 (∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) x * ckCauchyKernelMultiDeriv y α))
      (𝔈 (ckCauchyKernel n (y - x))) := by
  have hy : y ≠ 0 := by rintro rfl; exact (norm_nonneg _).not_gt (by simpa using hxy)
  refine (hasSum_ckCauchyKernel_sub_fueter hn hxy).congr_fun fun k => ?_
  rw [← map_smul]
  congr 1
  simp only [ckCauchyKernelDeriv]
  rw [sum_ckFueterSymmetrized_mul_ckSpatialPartialWord
    (analyticAt_ckCoordinates_ckCauchyKernel_sub hn hy), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]
  rfl

/-- **The expansion (11.11) over combinations** [BDS82, 11.4.2, (11.11), p. 78], `n ≥ 1`: for
`|x| < |y|`, `E(y − x) = ∑ₖ ∑_{|α| = k} W_α(y) V_α(x)`, in coordinates; `|·|` is the Euclidean
norm of `ℝ^{n+1}`. -/
theorem hasSum_ckCauchyKernel_sub_ckBookFueterPolynomial_right (hn : 1 ≤ n)
    {x y : ℝ × EuclideanPoint n}
    (hxy : ‖(ckSpaceEquiv n).symm x‖ < ‖(ckSpaceEquiv n).symm y‖) :
    HasSum (fun k => 𝔈 (∑ α ∈ ckWordExponents n k,
        ckCauchyKernelMultiDeriv y α * ckRealize n (ckBookFueterPolynomial α) x))
      (𝔈 (ckCauchyKernel n (y - x))) := by
  have hy : y ≠ 0 := by rintro rfl; exact (norm_nonneg _).not_gt (by simpa using hxy)
  refine (hasSum_ckCauchyKernel_sub_fueter_right hn hxy).congr_fun fun k => ?_
  rw [← map_smul]
  congr 1
  simp only [ckCauchyKernelDeriv]
  rw [sum_ckSpatialPartialWord_mul_ckFueterSymmetrized
    (analyticAt_ckCoordinates_ckCauchyKernel_sub hn hy), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]
  rfl

end CliffordAnalysis
