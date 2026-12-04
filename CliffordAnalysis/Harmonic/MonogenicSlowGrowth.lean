/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.WeakSlowGrowth
public import CliffordAnalysis.Harmonic.InteriorEstimates

/-!
# Entire monogenic functions of slow growth are polynomials

[BDS82, 26.11, p. 209]: `M_{(r)}(ℝ^{m+1}; A) ∩ S'_{(l)}(ℝ^{m+1}; A) = P_{(r)}`, an entire
monogenic function which is a tempered distribution is a monogenic polynomial. The source's proof:
by Theorem 25.3 such an `f` has `|f(x)| ≤ C (1 + |x|)ᵏ`, so its Taylor series breaks off.

* `exists_polynomialMonogenic_realize_eq_of_iteratedFDeriv` — **Theorem 26.11**, the inclusion
  `M ∩ S' ⊆ P`: for `n ≥ 2` and `f` `C²` with `D f = 0` on `ℝⁿ` whose coordinates are weakly
  `∂_{v₁} ⋯ ∂_{v_k} g`, `|g(y)| ≤ C (1 + |y|²)^m`, `f` is the realization of a monogenic Clifford
  polynomial of degree at most `2m`;
* `exists_abs_eval_le_mul_pow` — a real polynomial in `n` variables has `|Q(x)| ≤ C (1 + |x|)^N`;
* `exists_iteratedFDeriv_iff_exists_polynomialMonogenic` — **Theorem 26.11, `M ∩ S' = P`**: for
  `f` `C²` with `D f = 0` on `ℝⁿ`, `n ≥ 2`, a representation `f = ∂_{v₁} ⋯ ∂_{v_k} g` with `g` of
  slow growth exists if and only if `f` is the realization of a monogenic Clifford polynomial; the
  reverse direction is the case `k = 0`, `g = f`, the coordinates being polynomials.

Theorem 25.3 on the whole space (`exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv`, where the
distance factor is `1`) gives the growth `(1 + |x|)^{2m}`, and Liouville's theorem for polynomial
growth (`exists_polynomialMonogenic_realize_eq_of_growth`) gives the polynomial.

## Deviations from the source

As in `Harmonic/WeakSlowGrowth.lean`, membership in `S'_{(l)}(ℝ^{m+1}; A)` is replaced by the
representation `f = ∂^α g` of [BDS82, 5.4, p. 32], `g` of slow growth, read weakly on the Clifford
coordinates against smooth compactly supported real test functions; `∂^α` becomes
`∂_{v₁} ⋯ ∂_{v_k}`, and `g` need only satisfy the growth bound. The space is `ℝⁿ` with
`Cl_{0,n}`, `n ≥ 2`, the smooth model of the library, rather than `ℝ^{m+1}` with `A`. The
degree bound `2m` is not in the source.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Theorem 26.11 of [BDS82, p. 209]**, `M ∩ S' ⊆ P`: for `n ≥ 2`, a `C²` function `f` on `ℝⁿ`
with `D f = 0` whose coordinates are weakly `∂_{v₁} ⋯ ∂_{v_k} g` on `ℝⁿ`, with
`|g(y)| ≤ C (1 + |y|²)^m`, is the realization of a monogenic Clifford polynomial of degree at
most `2m`. -/
theorem exists_polynomialMonogenic_realize_eq_of_iteratedFDeriv (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {g : EuclideanSpace ℝ (Fin n) → EuclideanCliffordCoordinates n}
    {C : ℝ} {m : ℕ} (hgC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ 2) ^ m) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin n))
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, φ y • cliffordCoordinatesL2 f y =
        (-1 : ℝ) ^ k • ∫ y, iteratedFDeriv ℝ k φ y v • g y) :
    ∃ Q : Finset (Fin n) → MvPolynomial (Fin n) ℝ, (∀ s, (Q s).totalDegree ≤ 2 * m) ∧
      PolynomialMonogenic (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) ∧
      cliffordPolynomialRealize n
        (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) = f := by
  obtain ⟨C', hC'⟩ := exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv hn isOpen_univ
    (fun y _ => harmonicAt_of_cliffordContDiff hf hD y) (fun y _ => hgC y) v
    (fun φ hφ hφc _ => hrep φ hφ hφc)
  refine exists_polynomialMonogenic_realize_eq_of_growth hn hf hD (C := max C' 0) fun y => ?_
  have h := hC' y (mem_univ y)
  rw [compl_univ, infDist_empty, inv_zero, add_zero, one_pow, mul_one] at h
  refine h.trans ?_
  rw [pow_mul]
  refine mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity)
    (le_max_right _ _)
  nlinarith [norm_nonneg y]

/-- A real polynomial in `n` variables grows at most polynomially:
`|Q(x)| ≤ C (1 + |x|)^N`. -/
theorem exists_abs_eval_le_mul_pow (Q : MvPolynomial (Fin n) ℝ) :
    ∃ C N, 0 ≤ C ∧ ∀ x : EuclideanPoint n, |MvPolynomial.eval x Q| ≤ C * (1 + ‖x‖) ^ N := by
  refine MvPolynomial.induction_on (motive := fun Q => ∃ C N, 0 ≤ C ∧
      ∀ x : EuclideanPoint n, |MvPolynomial.eval x Q| ≤ C * (1 + ‖x‖) ^ N) Q
    (fun a => ⟨|a|, 0, abs_nonneg _, fun x => by simp⟩) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · obtain ⟨C₁, N₁, h₁0, h₁⟩ := hp
    obtain ⟨C₂, N₂, h₂0, h₂⟩ := hq
    refine ⟨C₁ + C₂, max N₁ N₂, by positivity, fun x => ?_⟩
    have hb : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [map_add]
    calc |MvPolynomial.eval x p + MvPolynomial.eval x q|
        ≤ |MvPolynomial.eval x p| + |MvPolynomial.eval x q| := abs_add_le _ _
      _ ≤ C₁ * (1 + ‖x‖) ^ N₁ + C₂ * (1 + ‖x‖) ^ N₂ := add_le_add (h₁ x) (h₂ x)
      _ ≤ C₁ * (1 + ‖x‖) ^ max N₁ N₂ + C₂ * (1 + ‖x‖) ^ max N₁ N₂ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (C₁ + C₂) * (1 + ‖x‖) ^ max N₁ N₂ := by ring
  · obtain ⟨C, N, h0, h⟩ := hp
    refine ⟨C, N + 1, h0, fun x => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul]
    have hxi : |x i| ≤ 1 + ‖x‖ := by
      have := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at this
      linarith [norm_nonneg x]
    calc |MvPolynomial.eval x p| * |x i| ≤ C * (1 + ‖x‖) ^ N * (1 + ‖x‖) :=
          mul_le_mul (h x) hxi (abs_nonneg _) (by positivity)
      _ = C * (1 + ‖x‖) ^ (N + 1) := by ring

/-- **Theorem 26.11 of [BDS82, p. 209]**, `M ∩ S' = P`: for `n ≥ 2` and `f` of class `C²` on `ℝⁿ`
with `D f = 0`, the coordinates of `f` are weakly `∂_{v₁} ⋯ ∂_{v_k} g` for some `g` of slow growth
if and only if `f` is the realization of a monogenic Clifford polynomial. -/
theorem exists_iteratedFDeriv_iff_exists_polynomialMonogenic (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) :
    (∃ (g : EuclideanSpace ℝ (Fin n) → EuclideanCliffordCoordinates n) (C : ℝ) (m k : ℕ)
        (v : Fin k → EuclideanSpace ℝ (Fin n)), (∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ 2) ^ m) ∧
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ y, φ y • cliffordCoordinatesL2 f y =
            (-1 : ℝ) ^ k • ∫ y, iteratedFDeriv ℝ k φ y v • g y) ↔
      ∃ Q : Finset (Fin n) → MvPolynomial (Fin n) ℝ,
        PolynomialMonogenic (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) ∧
        cliffordPolynomialRealize n
          (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) = f := by
  constructor
  · rintro ⟨g, C, m, k, v, hgC, hrep⟩
    obtain ⟨Q, -, hQ, hreal⟩ :=
      exists_polynomialMonogenic_realize_eq_of_iteratedFDeriv hn hf hD hgC v hrep
    exact ⟨Q, hQ, hreal⟩
  · rintro ⟨Q, -, hreal⟩
    choose C N hC0 hC using fun s => exists_abs_eval_le_mul_pow (Q s)
    set N₀ := ∑ s, N s
    refine ⟨cliffordCoordinatesL2 f, (∑ s, C s) * 2 ^ N₀, N₀, 0, fun i => i.elim0, fun y => ?_,
      fun φ _ _ => ?_⟩
    · -- the coordinates of `f` are the polynomials `Q s`
      have hreal' : f (euclideanSpaceEquiv n y) =
          ∑ s, MvPolynomial.eval (euclideanSpaceEquiv n y) (Q s) • euclideanCliffordBasis n s := by
        rw [← hreal, map_sum, Finset.sum_apply]
        simp only [cliffordPolynomialRealize_tmul]
      have hcoord : ∀ s, cliffordCoordinatesL2 f y s =
          MvPolynomial.eval (euclideanSpaceEquiv n y) (Q s) := by
        intro s
        simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, hreal',
          euclideanCliffordCoordinateEquiv, LinearEquiv.trans_apply,
          Finsupp.linearEquivFunOnFinite_apply, Module.Basis.repr_sum_self]
      have hnorm : ‖euclideanSpaceEquiv n y‖ ≤ ‖y‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => ?_
        have := PiLp.norm_apply_le y i
        simpa [euclideanSpaceEquiv] using this
      have hb : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have h2 : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [norm_nonneg y]
      have hCs : 0 ≤ ∑ s, C s := Finset.sum_nonneg fun s _ => hC0 s
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCs (by positivity))
        (by positivity))).2 fun s => ?_
      rw [hcoord, Real.norm_eq_abs]
      have hNs : N s ≤ N₀ := Finset.single_le_sum (fun s _ => Nat.zero_le (N s)) (Finset.mem_univ s)
      have hCle : C s ≤ ∑ s, C s := Finset.single_le_sum (fun s _ => hC0 s) (Finset.mem_univ s)
      calc |MvPolynomial.eval (euclideanSpaceEquiv n y) (Q s)|
          ≤ C s * (1 + ‖euclideanSpaceEquiv n y‖) ^ N s := hC s _
        _ ≤ C s * (1 + ‖y‖) ^ N₀ := mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
              (pow_le_pow_right₀ hb hNs)) (hC0 s)
        _ ≤ (∑ s, C s) * (2 * (1 + ‖y‖ ^ 2)) ^ N₀ :=
            mul_le_mul hCle (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) hCs
        _ = (∑ s, C s) * 2 ^ N₀ * (1 + ‖y‖ ^ 2) ^ N₀ := by rw [mul_pow]; ring
    · simp [iteratedFDeriv_zero_apply]

end CliffordAnalysis
