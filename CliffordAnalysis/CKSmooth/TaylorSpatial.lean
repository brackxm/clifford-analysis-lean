/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Taylor

/-!
# The Taylor coefficients of a monogenic function are its spatial derivatives

[BDS82, 11.2.5, pp. 69–70] writes a left inner spherical monogenic `P_k` of order `k` as
`∑ V_{l₁…l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P_k`, [BDS82, 11.3.4, (11.4), p. 73] and
[BDS82, 11.3.8, p. 76] write the Taylor series of a monogenic `f` about a point `a` the same way
with the coefficients `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(a)`, and [BDS82, 11.3.9, pp. 76–77] concludes that
a monogenic function on a connected open set vanishes once all these spatial derivatives vanish at
one point. Only derivatives in the variables `x₁, …, xₘ` enter, never `∂_{x₀}`.

`CKSmooth/Taylor.lean` writes the Taylor terms as `∑_{|α| = k} V_α a_α` with the `a_α` taken from
the boundary value; this file identifies them with the spatial derivatives.

## Main results

* `ckSpatialPartialWord` — `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a)`, the `k`-th derivative of `F` at `a` in
  the directions `(0, e_{l₁}), …, (0, e_{l_k})`, read through the coordinates.
* `ckTaylorTerm_eq_sum_ckSpatialPartialWord` — [BDS82, 11.3.4, (11.4); 11.3.8], the
  coefficients: the `k`-th Taylor term at `a` is
  `∑_{l ∈ {1,…,n}^k} V_{l₁…l_k} ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a)`, each term `1/k!` times this.
* `eq_smul_ckRealize_sum_ckSpatialPartialWord` — [BDS82, 11.2.5]: a monogenic function on
  `ℝ^{n+1}`, homogeneous of degree `k`, is `(1/k!) ∑_{l} V_{l₁…l_k} ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`.
* `eqOn_zero_iff_exists_ckSpatialPartialWord` — [BDS82, 11.3.9]: on a connected open set,
  `F ≡ 0` if and only if at some point all `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a)`, `k ≥ 0`, vanish.

## Relation to the source

The model is `ℝ × ℝⁿ` with `∂₀ + D` (the source's `m = n`), as in `CKSmooth/Taylor.lean`, with
`n ≥ 1`. The sums here run over all ordered sequences `l ∈ {1,…,n}^k`, and `V_{l₁…l_k}` is
`ckFueterSymmetrized`, the mean of the products `z_{l_{π1}} ⋯ z_{l_{πk}}` over all `k!` orderings,
which is `CK(x^α)` for the exponent `α` of `l` (`ckFueterSymmetrized_eq_ckFueterMonomial`). The
source sums over combinations with repetition, its `V_α = CK(x^α)/α!` (`ckBookFueterPolynomial`,
[BDS82, 11.2.2, p. 68]); the `k!/α!` sequences with exponent `α` turn `(1/k!) ∑_l CK(x^{α(l)}) ∂_l`
into the source's `∑_α V_α ∂^α` (the count is `card_filter_ckWordExponent_mul` in
`FunctionTheory/FueterSeriesCoefficients.lean`). In 11.2.5 the source's `P_k`
is a homogeneous polynomial; here it is any function monogenic on `ℝ^{n+1}` with
`P(t q) = tᵏ P(q)`. In 11.3.9 the index `k` runs over `k ≥ 0` (for `k = 0` the condition is
`f(a) = 0`); without it the statement fails for constants.

The proof of 11.3.9 is not the source's open-and-closed argument: the vanishing spatial
derivatives make every Taylor term at `a` vanish, so `F = 0` near `a`, and the identity theorem
(`eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`) spreads this over the connected set. The proof
of 11.2.5 is not the source's induction on `k` with Euler's formula, but the expansion above at
`0` together with uniqueness of power series along rays.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-- The spatial unit direction `(0, eᵢ)` of `ℝ × ℝⁿ`. -/
def ckSpatialDirection (i : Fin n) : ℝ × EuclideanPoint n :=
  (0, Pi.single i 1)

/-- The iterated spatial derivative `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a)`, read through the coordinates:
the `k`-th derivative of `F` at `a` in the directions `(0, e_{l₁}), …, (0, e_{l_k})`. -/
def ckSpatialPartialWord (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (a : ℝ × EuclideanPoint n) {k : ℕ} (l : Fin k → Fin n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (iteratedFDeriv ℝ k (ckCoordinates F) a fun j => ckSpatialDirection (l j))

@[deprecated (since := "2026-11-18")] alias ckSpatialIteratedDeriv := ckSpatialPartialWord

/-- A `k`-linear map on `ℝ × ℝⁿ` evaluated on the spatial vector `(0, x)` in every slot is the
sum over all index sequences of `x_{l₁} ⋯ x_{l_k}` times its values on the directions
`(0, e_{lⱼ})`. -/
theorem continuousMultilinearMap_apply_spatial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × EuclideanPoint n) E)
    (x : EuclideanPoint n) :
    A (fun _ => ((0 : ℝ), x)) =
      ∑ l : Fin k → Fin n, (∏ j, x (l j)) • A fun j => ckSpatialDirection (l j) := by
  have hx : ((0 : ℝ), x) = ∑ i, x i • ckSpatialDirection i := by
    ext
    · simp [ckSpatialDirection, Prod.fst_sum]
    · simp [ckSpatialDirection, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hx, A.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [A.map_smul_univ]

/-- The product `x_{l₁} ⋯ x_{l_k}` is the monomial of the exponent of the word `l₁ ⋯ l_k`. -/
theorem prod_X_eq_monomial_ckWordExponent {k : ℕ} (l : Fin k → Fin n) :
    ∏ j, (MvPolynomial.X (l j) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (ckWordExponent (List.ofFn l)) 1 := by
  rw [ckWordExponent, List.map_ofFn, List.sum_ofFn, MvPolynomial.monomial_sum_one]
  rfl

/-- **The Taylor terms of a monogenic function in its spatial derivatives**, `n ≥ 1`
[BDS82, 11.3.4, (11.4), p. 73; 11.3.8, p. 76]: the `k`-th Taylor term at `a` is
`∑_{l ∈ {1,…,n}^k} V_{l₁…l_k}(q) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a)`, with `V_{l₁…l_k}` the
symmetrized product of the Fueter variables `z_{l₁}, …, z_{l_k}` (`ckFueterSymmetrized`), which is
`α!` times the source's `V_α` for the exponent `α` of `l`. -/
theorem ckTaylorTerm_eq_sum_ckSpatialPartialWord (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (k : ℕ) :
    ckTaylorTerm F a k = ckRealize n (∑ l : Fin k → Fin n,
      ckRightMul (ckSpatialPartialWord F a l) (ckFueterSymmetrized (List.ofFn l))) := by
  obtain ⟨f, -, hbd, hT⟩ := exists_ckRealize_ckExtension_eq_ckTaylorTerm hn hΩ hF ha k
  have hf : f = ∑ l : Fin k → Fin n, CliffordPolynomial.tmul (ckSpatialPartialWord F a l)
      (∏ j, MvPolynomial.X (l j)) := by
    apply cliffordPolynomialRealize_injective n
    funext x
    rw [hbd, map_sum, Finset.sum_apply]
    simp only [ckTaylorTerm, continuousMultilinearMap_apply_spatial, map_sum, map_smul,
      cliffordPolynomialRealize_tmul, MvPolynomial.eval_prod, MvPolynomial.eval_X,
      ckSpatialPartialWord]
  rw [← hT, hf, ckExtension_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ckFueterSymmetrized_eq_ckFueterMonomial, ← ckFueterMonomial_eq_ckRightMul, ckFueterMonomial,
    prod_X_eq_monomial_ckWordExponent]

@[deprecated (since := "2026-11-18")]
alias ckTaylorTerm_eq_sum_ckSpatialIteratedDeriv := ckTaylorTerm_eq_sum_ckSpatialPartialWord

/-- **A homogeneous monogenic function in its spatial derivatives at the origin**, `n ≥ 1`
[BDS82, 11.2.5, Proposition, pp. 69–70]: if `P` is monogenic on `ℝ^{n+1}` and homogeneous of
degree `k`, then `P = (1/k!) ∑_{l ∈ {1,…,n}^k} V_{l₁…l_k} ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`, with
`V_{l₁…l_k}` the symmetrized product of `z_{l₁}, …, z_{l_k}` (`ckFueterSymmetrized`), `α!` times
the source's `V_α`; regrouped by exponents this is the source's `∑_α V_α ∂^α P`. -/
theorem eq_smul_ckRealize_sum_ckSpatialPartialWord (hn : 1 ≤ n)
    {P : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hP : SmoothCKMonogenicOnNhd P Set.univ) {k : ℕ}
    (hhom : ∀ (t : ℝ) (q : ℝ × EuclideanPoint n), P (t • q) = t ^ k • P q) :
    P = ((k.factorial : ℝ))⁻¹ • ckRealize n (∑ l : Fin k → Fin n,
      ckRightMul (ckSpatialPartialWord P 0 l) (ckFueterSymmetrized (List.ofFn l))) := by
  rw [← ckTaylorTerm_eq_sum_ckSpatialPartialWord hn isOpen_univ hP (Set.mem_univ 0) k]
  funext q
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  set T := ckTaylorTerm P 0
  set a : ℕ → ℝ := fun j => ((j.factorial : ℝ))⁻¹ * ckCoordinates (T j) q s
  set b : ℕ → ℝ := fun j => if j = k then ckCoordinates P q s else 0
  have hT := eventually_hasSum_ckTaylorTerm hn isOpen_univ hP (Set.mem_univ 0)
  have hab : a = b := by
    refine eq_of_eventually_hasSum_pow_mul ?_
    have hcont : Tendsto (fun t : ℝ => t • q) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • q := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [hcont.eventually hT] with t ht
    refine ⟨ckCoordinates P (t • q) s, ?_, ?_⟩
    · have h := Pi.hasSum.1 ht s
      rw [zero_add] at h
      refine h.congr_fun fun j => ?_
      simp only [a, T, Pi.smul_apply, smul_eq_mul, ckCoordinates, ckTaylorTerm_smul, map_smul]
      ring
    · have h : ckCoordinates P (t • q) s = ckCoordinates P q s * t ^ k := by
        simp only [ckCoordinates, hhom, map_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h]
      convert hasSum_ite_eq k (ckCoordinates P q s * t ^ k) using 1
      funext j
      by_cases hj : j = k
      · simp [b, hj]
      · simp [b, hj]
  have hk := congrFun hab k
  simp only [a, b, ↓reduceIte] at hk
  rw [Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact hk.symm

@[deprecated (since := "2026-11-18")]
alias eq_smul_ckRealize_sum_ckSpatialIteratedDeriv := eq_smul_ckRealize_sum_ckSpatialPartialWord

/-- A Taylor term whose spatial derivatives of its order all vanish is zero, `n ≥ 1`. -/
theorem ckTaylorTerm_eq_zero_of_ckSpatialPartialWord (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    {k : ℕ} (h : ∀ l : Fin k → Fin n, ckSpatialPartialWord F a l = 0) :
    ckTaylorTerm F a k = 0 := by
  rw [ckTaylorTerm_eq_sum_ckSpatialPartialWord hn hΩ hF ha k]
  simp [h, ckRightMul_zero_left]

@[deprecated (since := "2026-11-18")]
alias ckTaylorTerm_eq_zero_of_ckSpatialIteratedDeriv := ckTaylorTerm_eq_zero_of_ckSpatialPartialWord

/-- A monogenic function all of whose spatial derivatives vanish at a point vanishes near it,
`n ≥ 1`. -/
theorem eventuallyEq_zero_of_ckSpatialPartialWord (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (h : ∀ (k : ℕ) (l : Fin k → Fin n), ckSpatialPartialWord F a l = 0) :
    F =ᶠ[𝓝 a] fun _ => 0 := by
  have h0 : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanPoint n), ckCoordinates F (a + q) = 0 := by
    filter_upwards [eventually_hasSum_ckTaylorTerm hn hΩ hF ha] with q hq
    refine hq.unique ?_
    convert hasSum_zero with k
    rw [ckTaylorTerm_eq_zero_of_ckSpatialPartialWord hn hΩ hF ha (h k)]
    simp [ckCoordinates]
  have hlim : Tendsto (fun p => p - a) (𝓝 a) (𝓝 (0 : ℝ × EuclideanPoint n)) := by
    simpa using ((continuous_sub_right a).tendsto a)
  filter_upwards [hlim.eventually h0] with p hp
  rw [add_sub_cancel] at hp
  exact (euclideanCliffordCoordinateEquiv n).injective (by simpa [ckCoordinates] using hp)

@[deprecated (since := "2026-11-18")]
alias eventuallyEq_zero_of_ckSpatialIteratedDeriv := eventuallyEq_zero_of_ckSpatialPartialWord

/-- **A monogenic function on a connected open set all of whose spatial derivatives vanish at
one point vanishes identically**, `n ≥ 1` [BDS82, 11.3.9, (ii) ⇒ (i), pp. 76–77]. -/
theorem eqOn_zero_of_ckSpatialPartialWord (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (h : ∀ (k : ℕ) (l : Fin k → Fin n), ckSpatialPartialWord F a l = 0) :
    Set.EqOn F (fun _ => 0) Ω :=
  eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq hn hΩ hΩc hF smoothCKMonogenicOnNhd_zero ha
    (eventuallyEq_zero_of_ckSpatialPartialWord hn hΩ hF ha h)

@[deprecated (since := "2026-11-18")]
alias eqOn_zero_of_ckSpatialIteratedDeriv := eqOn_zero_of_ckSpatialPartialWord

/-- **The identity theorem through spatial derivatives** [BDS82, 11.3.9, Theorem, pp. 76–77],
`n ≥ 1`: a monogenic function on a connected open set vanishes identically if and only if, at
some point `a` of the set, `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} F(a) = 0` for every `k` and every
`(l₁, …, l_k) ∈ {1, …, n}^k`. -/
theorem eqOn_zero_iff_exists_ckSpatialPartialWord (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    Set.EqOn F (fun _ => 0) Ω ↔
      ∃ a ∈ Ω, ∀ (k : ℕ) (l : Fin k → Fin n), ckSpatialPartialWord F a l = 0 := by
  refine ⟨fun hz => ?_, fun ⟨a, ha, h⟩ => eqOn_zero_of_ckSpatialPartialWord hn hΩ
    hΩc.isPreconnected hF ha h⟩
  obtain ⟨a, ha⟩ := hΩc.nonempty
  refine ⟨a, ha, fun k l => ?_⟩
  have hev : ckCoordinates F =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hΩ.mem_nhds ha] with p hp
    simp [ckCoordinates, hz hp]
  simp [ckSpatialPartialWord, (hev.iteratedFDeriv ℝ k).eq_of_nhds]

@[deprecated (since := "2026-11-18")]
alias eqOn_zero_iff_exists_ckSpatialIteratedDeriv := eqOn_zero_iff_exists_ckSpatialPartialWord

end CliffordAnalysis
