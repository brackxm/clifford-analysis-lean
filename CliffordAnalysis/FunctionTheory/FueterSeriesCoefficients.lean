/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import CliffordAnalysis.CKSmooth.AnalyticCKExtension
public import CliffordAnalysis.CKSmooth.TaylorSpatial
public import CliffordAnalysis.CK.ProductExpansion
public import CliffordAnalysis.FunctionTheory.MultipleTaylor

/-!
# A convergent Fueter series is the multiple Taylor series of its sum

[BDS82, 11.3.7, Proposition, pp. 75–76]: if the series `∑ₖ ∑_{(l₁,…,l_k)} V_{l₁…l_k}(x) λ_{l₁…l_k}`,
considered as a multiple power series, converges normally on the compact subsets of an open set
`Λ ∋ 0`, then it represents a left monogenic function `f` in `Λ`, and it is precisely the
multiple Taylor series of `f` about the origin: `λ_{l₁…l_k} = ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`.
[BDS82, 11.3.8, Remark, p. 76] states the same about a point `a ≠ 0`.

In the model `ℝ × ℝⁿ` the series is `ckAnalyticSeries c a = ∑_α V_α(x₀, x − c) a_α`
(`CKSmooth/AnalyticCKExtension.lean`), with `V_α = CK(x^α)` this library's Fueter polynomial; it
converges and is monogenic on the ball `‖(x₀, x − c)‖ < R/K` once `∑_α |a_α| r^{|α|}` converges
for every `r < R` (`smoothCKMonogenicOnNhd_ckAnalyticSeries`, the first assertion of 11.3.7). The
source's `V_α = CK(x^α/α!)` is `ckBookFueterPolynomial α`, so its coefficient is `λ_α = α! a_α`.

## Main results

* `smoothCKMonogenicOnNhd_ckAnalyticSeries_and_ckSpatialPartialMulti` — [BDS82, 11.3.7] as a
  whole: the sum `f` is monogenic on the ball and `α! a_α = ∂^α f(0, c)`.
* `ckSpatialPartialWord_ckAnalyticSeries` — [BDS82, 11.3.7]: for every sequence
  `l ∈ {1,…,n}^k` with exponent `α`, `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0, c) = α! a_α`, the source's
  `λ_{l₁…l_k}`.
* `ckAnalyticTerm_eq_ckBookFueterPolynomial_mul` — [BDS82, 11.3.7, "precisely the multiple
  Taylor series"]: every term of the series is `V_α(x₀, x − c) ∂^α f(0, c)` with the source's
  `V_α` (`ckBookFueterPolynomial`) and `∂^α` along the word of `α`
  (`ckSpatialPartialMulti`); `ckAnalyticSeries_eq_ckAnalyticSeries_ckSpatialPartialMulti` sums this.
* `eq_of_eventuallyEq_ckAnalyticSeries` — the coefficients of a convergent Fueter series are
  determined by its sum near `(0, c)`.
* `ckSpatialPartialWord_eq_of_ckWordExponent_eq` — the spatial derivatives of a function
  analytic at a point depend only on the exponent of the sequence `l`.

## Relation to the source

The model is `ℝ × ℝⁿ` (the source's `m = n`), `n ≥ 1`, and the series is centred at a point
`(0, c)` of the hyperplane `x₀ = 0`, which covers the source's origin and, for `a = (0, c)`, the
point `a` of 11.3.8; centres off the hyperplane are not treated. The source's "normal convergence
on the compact subsets of `Λ`, considered as a multiple power series" is replaced by the hypothesis
of `CKSmooth/AnalyticCKExtension.lean` that `∑_α |a_α| r^{|α|}` converges for `r < R`, which gives
normal convergence on the ball `‖(x₀, x − c)‖ < R/K` (sup norm, `K = ckFueterConst n`); the
identification of the coefficients only uses the series near `(0, c)`. The source sums over
`(l₁, …, l_k)` and concludes `λ_{l₁…l_k} = ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`; with its
`V_{l₁…l_k} = CK(x^α/α!)` depending only on the exponent `α`, the sum is read as one over
multi-indices, and the conclusion is stated for every sequence `l`, the derivative depending only
on its exponent.

The proof is not the source's (which subtracts the Taylor series of 11.3.4 and differentiates
the difference termwise at the origin, as in 11.3.6). On each line `t ↦ (0, c + t x)` the series
and the Taylor expansion of `f` at `(0, c)` (`eventually_hasSum_ckTaylorTerm`) are power series in
`t` with the same sum, so `D^k f(0, c)((0, x), …, (0, x))/k! = ∑_{|α| = k} x^α a_α`
(`eq_of_eventually_hasSum_pow_mul`). The left side is `∑_{l} x_{l₁} ⋯ x_{l_k} ∂_l f(0, c)`; as
polynomials in `x` the coefficients of `x^α` agree, the `k!/α!` sequences with exponent `α`
(`coeff_sum_X_pow_of_fintype`) all carrying the same derivative by the symmetry of the iterated
derivative of an analytic function.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Words and their exponents -/

/-- The exponent of a word is the multiset of its letters. -/
theorem ckWordExponent_eq_toFinsupp (l : List (Fin n)) :
    ckWordExponent l = Multiset.toFinsupp (l : Multiset (Fin n)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [ckWordExponent_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- Two words with the same exponent are rearrangements of each other. -/
theorem perm_of_ckWordExponent_eq {l m : List (Fin n)}
    (h : ckWordExponent l = ckWordExponent m) : l.Perm m := by
  rw [ckWordExponent_eq_toFinsupp, ckWordExponent_eq_toFinsupp] at h
  exact Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective h)

/-- The degree of the exponent of a word is its length. -/
theorem degree_ckWordExponent (l : List (Fin n)) : (ckWordExponent l).degree = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [ckWordExponent_cons, map_add, ih, Finsupp.degree_single, List.length_cons]
    ring

/-- The exponents of the words of length `k`. -/
def ckWordExponents (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image fun l : Fin k → Fin n => ckWordExponent (List.ofFn l)

/-- The word of `α` (`ckFueterExponentWord`), read as a sequence. -/
theorem ofFn_get_ckFueterExponentWord (α : Fin n →₀ ℕ) :
    List.ofFn (ckFueterExponentWord α).get = ckFueterExponentWord α :=
  List.ofFn_get _

/-- The exponents of the words of length `k` are the multi-indices of degree `k`. -/
theorem mem_ckWordExponents {k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ ckWordExponents n k ↔ α.degree = k := by
  constructor
  · intro hα
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hα
    rw [degree_ckWordExponent, List.length_ofFn]
  · intro hα
    subst hα
    have hlen : (ckFueterExponentWord α).length = α.degree := length_ckFueterExponentWord α
    refine Finset.mem_image.2 ⟨fun j => (ckFueterExponentWord α).get (Fin.cast hlen.symm j),
      Finset.mem_univ _, ?_⟩
    have h : List.ofFn (fun j => (ckFueterExponentWord α).get (Fin.cast hlen.symm j)) =
        ckFueterExponentWord α := by
      apply List.ext_get <;> simp [hlen]
    rw [h, ckWordExponent_ckFueterExponentWord]

/-- `x_{l₁} ⋯ x_{l_k} = x^α`, `α` the exponent of `l`. -/
theorem prod_eq_prod_ckWordExponent {k : ℕ} (l : Fin k → Fin n) (x : EuclideanPoint n) :
    ∏ j, x (l j) = (ckWordExponent (List.ofFn l)).prod fun i e => x i ^ e := by
  have h := congrArg (MvPolynomial.eval x) (prod_X_eq_monomial_ckWordExponent l)
  simpa [MvPolynomial.eval_prod, MvPolynomial.eval_X, MvPolynomial.eval_monomial] using h

/-- **The number of sequences with a given exponent**: `α!` times the number of
`l ∈ {1,…,n}^k` with exponent `α` is `k!`, `|α| = k`. -/
theorem card_filter_ckWordExponent_mul {k : ℕ} (l : Fin k → Fin n) :
    ((Finset.univ.filter fun m : Fin k → Fin n =>
        ckWordExponent (List.ofFn m) = ckWordExponent (List.ofFn l)).card : ℝ) *
      ckExponentFactorial (ckWordExponent (List.ofFn l)) = k.factorial := by
  classical
  set β := ckWordExponent (List.ofFn l)
  have hpoly : (∑ m : Fin k → Fin n,
      MvPolynomial.monomial (ckWordExponent (List.ofFn m)) (1 : ℝ)) =
      (∑ i, MvPolynomial.X i) ^ k := by
    simp_rw [← prod_X_eq_monomial_ckWordExponent]
    rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff β) hpoly
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype, MvPolynomial.coeff_sum] at hc
  simp only [MvPolynomial.coeff_monomial] at hc
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hc
  have hdeg : (β.sum fun _ m => m) = k := by
    have h := degree_ckWordExponent (List.ofFn l)
    rw [List.length_ofFn, Finsupp.degree_apply] at h
    exact h
  simp only [hdeg, ↓reduceIte] at hc
  rw [hc, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) β
  have hsum : ∑ i, β i = k := by
    rw [← Finsupp.degree_eq_sum, degree_ckWordExponent, List.length_ofFn]
  rw [hsum] at hspec
  rw [ckExponentFactorial, ← hspec]
  push_cast
  ring

/-! ## Symmetry of the spatial derivatives -/

/-- **The spatial derivatives depend only on the exponent**: at a point where `F` is analytic,
`∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F = ∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} F` when `l` and `m` have the same
exponent, by the symmetry of the iterated derivative. -/
theorem ckSpatialPartialWord_eq_of_ckWordExponent_eq
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : AnalyticAt ℝ (ckCoordinates F) p) {k : ℕ} {l m : Fin k → Fin n}
    (h : ckWordExponent (List.ofFn l) = ckWordExponent (List.ofFn m)) :
    ckSpatialPartialWord F p l = ckSpatialPartialWord F p m := by
  have hsort : l ∘ Tuple.sort l = m ∘ Tuple.sort m := by
    apply List.ofFn_injective
    refine List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort l))
      (List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort m)) ?_
    exact (Equiv.Perm.ofFn_comp_perm _ l).trans
      ((perm_of_ckWordExponent_eq h).trans (Equiv.Perm.ofFn_comp_perm _ m).symm)
  have key : ∀ (q : Fin k → Fin n) (τ : Equiv.Perm (Fin k)),
      ckSpatialPartialWord F p (q ∘ τ) = ckSpatialPartialWord F p q := by
    intro q τ
    simp only [ckSpatialPartialWord]
    congr 1
    exact (hF.contDiffAt (n := ⊤)).iteratedFDeriv_comp_perm
      (fun j => ckSpatialDirection (q j)) τ
  rw [← key l (Tuple.sort l), hsort, key]

@[deprecated (since := "2026-11-18")]
alias ckSpatialIteratedDeriv_eq_of_ckWordExponent_eq := ckSpatialPartialWord_eq_of_ckWordExponent_eq

/-! ## The coefficients on lines through the centre -/

/-- `(t x)^α = t^{|α|} x^α`. -/
theorem prod_smul_pow (α : Fin n →₀ ℕ) (t : ℝ) (x : EuclideanPoint n) :
    (α.prod fun i e => (t • x) i ^ e) = t ^ α.degree * α.prod fun i e => x i ^ e := by
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- `|x^α| ≤ ‖x‖^{|α|}`. -/
theorem abs_prod_pow_le (α : Fin n →₀ ℕ) (x : EuclideanPoint n) :
    |α.prod fun i e => x i ^ e| ≤ ‖x‖ ^ α.degree := by
  rw [Finsupp.prod, Finset.abs_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) _

/-- **The homogeneous parts of a convergent Fueter series**, `n ≥ 1`: on the spatial vector
`(0, x)`, `D^k f(0, c)((0, x), …, (0, x))/k! = ∑_{|α| = k} x^α a_α` in coordinates, `f` the sum of
`∑_α V_α(x₀, x − c) a_α`. -/
theorem iteratedFDeriv_ckAnalyticSeries_spatial (hn : n ≠ 0) (c : EuclideanPoint n) {R : ℝ}
    (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) (k : ℕ)
    (x : EuclideanPoint n) :
    ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (ckCoordinates (ckAnalyticSeries c a)) (0, c)
        (fun _ => ((0 : ℝ), x)) =
      ∑ α ∈ ckWordExponents n k, (α.prod fun i e => x i ^ e) • 𝔈 (a α) := by
  classical
  set F := ckAnalyticSeries c a
  have hK := ckFueterConst_pos (n := n)
  have hF := smoothCKMonogenicOnNhd_ckAnalyticSeries hn c ha
  have hp₀ : ((0 : ℝ), c) ∈ Metric.ball ((0 : ℝ), c) (R / ckFueterConst n) :=
    Metric.mem_ball_self (div_pos hR hK)
  set u : ℕ → EuclideanCliffordCoordinates n := fun j => ((j.factorial : ℝ))⁻¹ •
    iteratedFDeriv ℝ j (ckCoordinates F) (0, c) (fun _ => ((0 : ℝ), x))
  set v : ℕ → EuclideanCliffordCoordinates n := fun j =>
    ∑ α ∈ ckWordExponents n j, (α.prod fun i e => x i ^ e) • 𝔈 (a α)
  -- the Taylor expansion along the line
  have hcont : Tendsto (fun t : ℝ => t • (((0 : ℝ), x) : ℝ × EuclideanPoint n)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t • (((0 : ℝ), x) : ℝ × EuclideanPoint n) :=
      continuous_id.smul continuous_const
    simpa using h.tendsto 0
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun j => t ^ j • u j)
      (ckCoordinates F (((0 : ℝ), c) + t • ((0 : ℝ), x))) := by
    filter_upwards [hcont.eventually (eventually_hasSum_ckTaylorTerm
      (Nat.one_le_iff_ne_zero.mpr hn) Metric.isOpen_ball hF hp₀)] with t ht
    refine ht.congr_fun fun j => ?_
    simp only [u, ckCoordinates_ckTaylorTerm]
    rw [show (fun _ : Fin j => t • (((0 : ℝ), x) : ℝ × EuclideanPoint n)) =
        fun i => (fun _ : Fin j => t) i • (fun _ : Fin j => ((0 : ℝ), x)) i from rfl,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_comm]
  -- the series along the line, regrouped by degree
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * ‖x‖ < R := by
    have h : Continuous fun t : ℝ => |t| * ‖x‖ := continuous_abs.mul continuous_const
    have h0 : (fun t : ℝ => |t| * ‖x‖) 0 < R := by simpa using hR
    exact h.continuousAt.eventually_lt continuousAt_const h0
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun j => t ^ j • v j)
      (ckCoordinates F (((0 : ℝ), c) + t • ((0 : ℝ), x))) := by
    filter_upwards [hsmall] with t ht
    set g : (Fin n →₀ ℕ) → EuclideanCliffordCoordinates n :=
      fun α => (α.prod fun i e => x i ^ e) • 𝔈 (a α)
    have hset : ∀ j, ((ckWordExponents n j : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) =
        {α | α.degree = j} := fun j => Set.ext fun α => mem_ckWordExponents
    have hfib : ∀ j, Summable fun α : {α : Fin n →₀ ℕ // α.degree = j} => ‖g α‖ := by
      intro j
      have hfin : Set.Finite {α : Fin n →₀ ℕ | α.degree = j} :=
        hset j ▸ (ckWordExponents n j).finite_toSet
      have := hfin.to_subtype
      exact Summable.of_finite
    have hs : Summable fun α => ‖(fun j => t ^ j) α.degree • g α‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
        (ha (|t| * ‖x‖) (by positivity) ht)
      have hx := abs_prod_pow_le α x
      simp only [g, norm_smul, Real.norm_eq_abs, abs_pow]
      calc |t| ^ α.degree * (|α.prod fun i e => x i ^ e| * ‖𝔈 (a α)‖)
          = ‖𝔈 (a α)‖ * (|α.prod fun i e => x i ^ e| * |t| ^ α.degree) := by ring
        _ ≤ ‖𝔈 (a α)‖ * (‖x‖ ^ α.degree * |t| ^ α.degree) := by gcongr
        _ = ‖𝔈 (a α)‖ * (|t| * ‖x‖) ^ α.degree := by rw [mul_pow]; ring
    have hreg :=
      (ClassicalAnalysis.hasSum_smul_tsum_fiber Finsupp.degree g (fun j => t ^ j) hfib hs).1
    have hfibsum : ∀ j, ∑' α : {α : Fin n →₀ ℕ // α.degree = j}, g α = v j := by
      intro j
      calc ∑' α : {α : Fin n →₀ ℕ // α.degree = j}, g α
          = ∑' α : ({α | α.degree = j} : Set (Fin n →₀ ℕ)), g α := rfl
        _ = ∑' α : ((ckWordExponents n j : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)), g α :=
          (tsum_congr_set_coe g (hset j)).symm
        _ = v j := Finset.tsum_subtype _ g
    have hval : ckCoordinates F (((0 : ℝ), c) + t • ((0 : ℝ), x)) =
        ∑' α, t ^ α.degree • g α := by
      have hpt : ((0 : ℝ), c) + t • (((0 : ℝ), x) : ℝ × EuclideanPoint n) = (0, c + t • x) :=
        Prod.ext (by simp) rfl
      simp only [ckCoordinates, hpt, F, ckAnalyticSeries_zero_fst, LinearEquiv.apply_symm_apply,
        add_sub_cancel_left, prod_smul_pow, g, mul_smul]
    rw [hval]
    simpa only [hfibsum] using hreg
  have huv : u = v := by
    funext j
    funext s
    have h := eq_of_eventually_hasSum_pow_mul (a := fun j => u j s) (b := fun j => v j s) (by
      filter_upwards [h1, h2] with t ht1 ht2
      refine ⟨ckCoordinates F (((0 : ℝ), c) + t • ((0 : ℝ), x)) s, ?_, ?_⟩
      · exact (Pi.hasSum.1 ht1 s).congr_fun fun j => by simp [mul_comm]
      · exact (Pi.hasSum.1 ht2 s).congr_fun fun j => by simp [mul_comm])
    exact congrFun h j
  exact congrFun huv k

/-! ## The coefficients are the spatial derivatives -/

/-- **The coefficients of a convergent Fueter series are its spatial derivatives**, `n ≥ 1`
[BDS82, 11.3.7, Proposition, pp. 75–76; 11.3.8, p. 76]: if `∑_α |a_α| r^{|α|}` converges for
`r < R`, the sum `f` of `∑_α V_α(x₀, x − c) a_α` satisfies
`∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0, c) = α! a_α` for every `l ∈ {1,…,n}^k` with exponent `α`; `α! a_α`
is the coefficient `λ_α` of the source's `V_α = CK(x^α/α!)`. -/
theorem ckSpatialPartialWord_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n) {R : ℝ}
    (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) {k : ℕ}
    (l : Fin k → Fin n) :
    ckSpatialPartialWord (ckAnalyticSeries c a) (0, c) l =
      (ckExponentFactorial (ckWordExponent (List.ofFn l)) : ℝ) •
        a (ckWordExponent (List.ofFn l)) := by
  classical
  set F := ckAnalyticSeries c a
  set β := ckWordExponent (List.ofFn l)
  have hK := ckFueterConst_pos (n := n)
  have hF := smoothCKMonogenicOnNhd_ckAnalyticSeries hn c ha
  have hp₀ : ((0 : ℝ), c) ∈ Metric.ball ((0 : ℝ), c) (R / ckFueterConst n) :=
    Metric.mem_ball_self (div_pos hR hK)
  have hA : AnalyticAt ℝ (ckCoordinates F) (0, c) :=
    analyticOnNhd_ckCoordinates (Nat.one_le_iff_ne_zero.mpr hn) Metric.isOpen_ball hF _ hp₀
  set d : (Fin k → Fin n) → EuclideanCliffordCoordinates n :=
    fun m => 𝔈 (ckSpatialPartialWord F (0, c) m)
  have hd : ∀ m, d m = iteratedFDeriv ℝ k (ckCoordinates F) (0, c)
      (fun j => ckSpatialDirection (m j)) := fun m => by
    simp [d, ckSpatialPartialWord]
  have hsymm : ∀ m : Fin k → Fin n, ckWordExponent (List.ofFn m) = β → d m = d l :=
    fun m hm => by simp only [d, ckSpatialPartialWord_eq_of_ckWordExponent_eq hA hm]
  apply (𝔈).injective
  rw [map_smul]
  change d l = _
  funext s
  -- the polynomial identity in `x`
  have hPQ : (∑ m : Fin k → Fin n,
      MvPolynomial.monomial (ckWordExponent (List.ofFn m)) (d m s)) =
      ∑ α ∈ ckWordExponents n k,
        MvPolynomial.monomial α ((k.factorial : ℝ) * 𝔈 (a α) s) := by
    apply MvPolynomial.funext
    intro x
    have h := congrFun (iteratedFDeriv_ckAnalyticSeries_spatial hn c hR ha k x) s
    rw [continuousMultilinearMap_apply_spatial] at h
    have hd' : ∀ m : Fin k → Fin n, iteratedFDeriv ℝ k (ckCoordinates (ckAnalyticSeries c a))
        (0, c) (fun j => ckSpatialDirection (m j)) s = d m s := fun m => by rw [hd]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hd'] at h
    simp only [map_sum, MvPolynomial.eval_monomial]
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [inv_mul_eq_iff_eq_mul₀ hk.ne', Finset.mul_sum] at h
    simp only [prod_eq_prod_ckWordExponent] at h
    calc ∑ m : Fin k → Fin n, d m s * (ckWordExponent (List.ofFn m)).prod (fun i e => x i ^ e)
        = ∑ m : Fin k → Fin n, (ckWordExponent (List.ofFn m)).prod (fun i e => x i ^ e) *
            d m s := Finset.sum_congr rfl fun m _ => mul_comm _ _
      _ = _ := h
      _ = _ := Finset.sum_congr rfl fun α _ => by ring
  -- comparing the coefficients of `x^β`
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff β) hPQ
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  have hβ : β ∈ ckWordExponents n k := Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_ite_eq_of_mem' _ _ _ hβ] at hc
  have hc' : ∑ m : Fin k → Fin n, (if ckWordExponent (List.ofFn m) = β then d l s else 0) =
      (k.factorial : ℝ) * 𝔈 (a β) s := by
    rw [← hc]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [hsymm m hm]
    · rfl
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hc'
  have hN := card_filter_ckWordExponent_mul l
  set N : ℝ := ((Finset.univ.filter fun m : Fin k → Fin n =>
    ckWordExponent (List.ofFn m) = β).card : ℝ)
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact hk.ne' hN.symm
  rw [Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hN0
  rw [hc', ← hN]
  ring

@[deprecated (since := "2026-11-18")]
alias ckSpatialIteratedDeriv_ckAnalyticSeries := ckSpatialPartialWord_ckAnalyticSeries

/-- `∂^α F(p)`: the spatial derivative along the word of `α` (`ckFueterExponentWord`),
`∂_{x_1}^{α_1} ⋯ ∂_{x_n}^{α_n} F(p)`. -/
def ckSpatialPartialMulti (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) (α : Fin n →₀ ℕ) : EuclideanCliffordAlgebra n :=
  ckSpatialPartialWord F p (ckFueterExponentWord α).get

@[deprecated (since := "2026-11-18")] alias ckSpatialMultiDeriv := ckSpatialPartialMulti

/-- **`∂^α f(0, c) = α! a_α`**, `n ≥ 1` [BDS82, 11.3.7, pp. 75–76]. -/
theorem ckSpatialPartialMulti_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n) {R : ℝ}
    (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree)
    (α : Fin n →₀ ℕ) :
    ckSpatialPartialMulti (ckAnalyticSeries c a) (0, c) α =
      (ckExponentFactorial α : ℝ) • a α := by
  rw [ckSpatialPartialMulti, ckSpatialPartialWord_ckAnalyticSeries hn c hR ha,
    ofFn_get_ckFueterExponentWord, ckWordExponent_ckFueterExponentWord]

@[deprecated (since := "2026-11-18")]
alias ckSpatialMultiDeriv_ckAnalyticSeries := ckSpatialPartialMulti_ckAnalyticSeries

/-- **A convergent Fueter series is the multiple Taylor series of its sum**, termwise, `n ≥ 1`
[BDS82, 11.3.7, Proposition, pp. 75–76]: the term `V_α(x₀, x − c) a_α` of `f = ckAnalyticSeries c a`
is `V_α(x₀, x − c) ∂^α f(0, c)` with the source's `V_α = CK(x^α/α!)`. -/
theorem ckAnalyticTerm_eq_ckBookFueterPolynomial_mul (hn : n ≠ 0) (c : EuclideanPoint n)
    {R : ℝ} (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree)
    (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) :
    ckAnalyticTerm c (a α) α p = ckRealize n (ckBookFueterPolynomial α) (p.1, p.2 - c) *
      ckSpatialPartialMulti (ckAnalyticSeries c a) (0, c) α := by
  rw [ckSpatialPartialMulti_ckAnalyticSeries hn c hR ha, ckBookFueterPolynomial, map_smul,
    Pi.smul_apply, smul_mul_smul_comm, inv_mul_cancel₀ (ckExponentFactorial_cast_ne_zero α),
    one_smul, ckAnalyticTerm]

/-- **The Fueter series of `f` with the coefficients `∂^α f(0, c)/α!`**, `n ≥ 1`
[BDS82, 11.3.7, pp. 75–76]: `f = ∑_α V_α(x₀, x − c) ∂^α f(0, c)/α!` with this library's
`V_α = CK(x^α)`, the series of `f` being its multiple Taylor series. -/
theorem ckAnalyticSeries_eq_ckAnalyticSeries_ckSpatialPartialMulti (hn : n ≠ 0)
    (c : EuclideanPoint n) {R : ℝ} (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) :
    ckAnalyticSeries c a = ckAnalyticSeries c fun α =>
      ((ckExponentFactorial α : ℝ))⁻¹ • ckSpatialPartialMulti (ckAnalyticSeries c a) (0, c) α := by
  congr 1
  funext α
  rw [ckSpatialPartialMulti_ckAnalyticSeries hn c hR ha, smul_smul,
    inv_mul_cancel₀ (ckExponentFactorial_cast_ne_zero α), one_smul]

@[deprecated (since := "2026-11-18")]
alias ckAnalyticSeries_eq_ckAnalyticSeries_ckSpatialMultiDeriv :=
  ckAnalyticSeries_eq_ckAnalyticSeries_ckSpatialPartialMulti

/-- **The coefficients of a convergent Fueter series are unique**, `n ≥ 1`
[BDS82, 11.3.7, pp. 75–76]: two convergent series `∑_α V_α(x₀, x − c) a_α` and
`∑_α V_α(x₀, x − c) b_α` with the same sum near `(0, c)` have `a = b`. -/
theorem eq_of_eventuallyEq_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n) {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R') {a b : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree)
    (hb : ∀ r, 0 ≤ r → r < R' → Summable fun α => ‖𝔈 (b α)‖ * r ^ α.degree)
    (h : ckAnalyticSeries c a =ᶠ[𝓝 (0, c)] ckAnalyticSeries c b) : a = b := by
  funext α
  have hd : ckSpatialPartialMulti (ckAnalyticSeries c a) (0, c) α =
      ckSpatialPartialMulti (ckAnalyticSeries c b) (0, c) α := by
    have hco : ckCoordinates (ckAnalyticSeries c a) =ᶠ[𝓝 (0, c)]
        ckCoordinates (ckAnalyticSeries c b) := h.fun_comp 𝔈
    simp only [ckSpatialPartialMulti, ckSpatialPartialWord,
      (hco.iteratedFDeriv ℝ _).eq_of_nhds]
  rw [ckSpatialPartialMulti_ckAnalyticSeries hn c hR ha,
    ckSpatialPartialMulti_ckAnalyticSeries hn c hR' hb] at hd
  exact smul_right_injective _ (ckExponentFactorial_cast_ne_zero α) hd

/-- **[BDS82, 11.3.7, Proposition, pp. 75–76]**, `n ≥ 1`: if `∑_α |a_α| r^{|α|}` converges for
`r < R`, the series `∑_α V_α(x₀, x − c) a_α` represents a monogenic function `f` on the ball
`‖(x₀, x − c)‖ < R/K`, and its coefficients are those of the multiple Taylor series of `f` about
`(0, c)`: `α! a_α = ∂^α f(0, c)`. -/
theorem smoothCKMonogenicOnNhd_ckAnalyticSeries_and_ckSpatialPartialMulti (hn : n ≠ 0)
    (c : EuclideanPoint n) {R : ℝ} (hR : 0 < R) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) (Metric.ball (0, c) (R / ckFueterConst n)) ∧
      ∀ α, ckSpatialPartialMulti (ckAnalyticSeries c a) (0, c) α =
        (ckExponentFactorial α : ℝ) • a α :=
  ⟨smoothCKMonogenicOnNhd_ckAnalyticSeries hn c ha,
    ckSpatialPartialMulti_ckAnalyticSeries hn c hR ha⟩

@[deprecated (since := "2026-11-18")]
alias smoothCKMonogenicOnNhd_ckAnalyticSeries_and_ckSpatialMultiDeriv :=
  smoothCKMonogenicOnNhd_ckAnalyticSeries_and_ckSpatialPartialMulti

end CliffordAnalysis

