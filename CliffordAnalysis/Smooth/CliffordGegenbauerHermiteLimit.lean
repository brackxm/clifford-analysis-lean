/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerHermiteLimit
public import CliffordAnalysis.Polynomial.CliffordGegenbauer
public import CliffordAnalysis.Smooth.Local

/-!
# The Clifford–Hermite limit of the Clifford–Gegenbauer polynomials, uniformly on compacta

[DSS92, III.1.2.4, Theorem 1, pp. 308–309]: for all `s, k ∈ ℕ`,

`lim_{α → +∞} (−1/√(2α))^s C^α_{s,m,k}(x/√(2α)) = H_{s,m,k}(x)`,

uniformly on compact sets, where `C^α_s(P_k) = C^α_{s,m,k}(x) P_k(x)` and
`H_s(P_k) = H_{s,m,k}(x) P_k(x)` for `P_k` monogenic and homogeneous of degree `k`.
`Polynomial/GegenbauerHermiteLimit.lean` proves the limit pointwise for the real radial factors
(`tendsto_gegenbauerRadial_eval`); this file proves it coefficientwise and, as the source states
it, for the Clifford-valued functions `C^α_{s,m,k}(x/√(2α)) P_k(x)`, locally uniformly on `ℝⁿ`.

* `tendsto_coeff_gegenbauerRadial` — **the limit, coefficientwise**: the coefficient of `y^j` in
  `(−λ)^s C^α_{s,N}(λy)`, `λ = 1/√(2α)`, tends to that of `H_{s,N}(y)`; for `s = 2p` and
  `j = 2i` it is `c_N(p, i) ρ(2α + 2p + 2, p)/(2α)^p · ρ(2α + 2p + N, i)/(2α)^i`, and similarly for
  `s` odd (`tendsto_gegenbauerRadial_term`, `one_div_sqrt_pow_two_mul`).
* `natDegree_gegenbauerRadial_le`, `natDegree_hermiteRadial_le` — both have degree at most `s`.
* `gegenbauerScaled`, `eval_gegenbauerScaled` — the real polynomial
  `y ↦ (−1/√(2α))^s C^α_{s,N}(y/√(2α))`.
* `tendstoLocallyUniformly_sum_smul` — finite sums `∑_j a_j(α) G_j` with `G_j` continuous and
  `a(α) → b` converge locally uniformly.
* `tendstoLocallyUniformly_cliffordGegenbauerScaled` — **Theorem 1, uniformly on compacta**: for
  `P_k` homogeneous of degree `k` and monogenic in `ℝⁿ`, the functions
  `x ↦ (−1/√(2α))^s C^α_{s,n,k}(x/√(2α)) P_k(x)` tend to `H_s(P_k)(x)` locally uniformly on `ℝⁿ`
  as `α → +∞`.

## Deviations from the source

The source substitutes `x/√(2α)` in the radial factor only (its `C^α_{n,m,k}`), as the proof via
(1.29) shows; the statement is read that way (see `tendsto_gegenbauerRadial_one_eval_one_atTop`).
The proof compares the explicit coefficients instead of passing to the limit in Rodrigues'
formula.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Polynomial

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The coefficients -/

/-- `(1/√(2α))^{2m} = 1/(2α)^m` for `α > 0`. -/
theorem one_div_sqrt_pow_two_mul {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (1 / √(2 * α)) ^ (2 * m) = 1 / (2 * α) ^ m := by
  rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div_pow]

/-- The coefficient of `y^{2i + e}` in `(−λ)^s C^α_s(λ y)`, `s = 2p + e`, `λ = 1/√(2α)`, tends
to that of `H_s`. -/
theorem tendsto_gegenbauerRadial_term (N s i : ℕ) :
    Tendsto (fun α : ℝ => (-(1 / √(2 * α))) ^ s *
      (if s % 2 = 0 then gegenbauerEvenCoeff α N (s / 2) i
        else gegenbauerOddCoeff α N (s / 2) i) * (1 / √(2 * α)) ^ (2 * i + s % 2))
      atTop (𝓝 (hermiteCoeff N (s % 2) (s / 2) i)) := by
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · simp only [show 2 * p % 2 = 0 by omega, show 2 * p / 2 = p by omega, ↓reduceIte, add_zero]
    have hlim := (tendsto_const_nhds (x := hermiteCoeff N 0 p i)).mul
      ((tendsto_gegenbauerRise_div (2 * p + 2) p).mul (tendsto_gegenbauerRise_div (2 * p + N) i))
    rw [mul_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have e : (-(1 / √(2 * α))) ^ (2 * p) * gegenbauerEvenCoeff α N p i *
        (1 / √(2 * α)) ^ (2 * i) = gegenbauerRise (2 * α + (2 * p + 2)) p *
          hermiteCoeff N 0 p i * gegenbauerRise (2 * α + (2 * p + N)) i *
            (1 / √(2 * α)) ^ (2 * (p + i)) := by
      rw [gegenbauerEvenCoeff, Even.neg_pow ⟨p, two_mul p⟩,
        show 2 * (p + i) = 2 * p + 2 * i by ring, pow_add,
        show 2 * α + 2 * p + 2 = 2 * α + (2 * p + 2) by ring,
        show 2 * α + 2 * p + N = 2 * α + (2 * p + N) by ring]
      ring
    rw [e, one_div_sqrt_pow_two_mul hα, pow_add]
    have hne : (2 * α) ≠ 0 := by positivity
    field_simp
  · simp only [show (2 * p + 1) % 2 = 1 by omega, show (2 * p + 1) / 2 = p by omega, one_ne_zero,
      ↓reduceIte]
    have hlim := (tendsto_const_nhds (x := hermiteCoeff N 1 p i)).mul
      ((tendsto_gegenbauerRise_div (2 * p + 2) (p + 1)).mul
        (tendsto_gegenbauerRise_div (2 * p + N + 2) i))
    rw [mul_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have e : (-(1 / √(2 * α))) ^ (2 * p + 1) * gegenbauerOddCoeff α N p i *
        (1 / √(2 * α)) ^ (2 * i + 1) = gegenbauerRise (2 * α + (2 * p + 2)) (p + 1) *
          hermiteCoeff N 1 p i * gegenbauerRise (2 * α + (2 * p + N + 2)) i *
            (1 / √(2 * α)) ^ (2 * (p + 1 + i)) := by
      rw [gegenbauerOddCoeff, Odd.neg_pow ⟨p, rfl⟩,
        show 2 * (p + 1 + i) = (2 * p + 1) + (2 * i + 1) by ring, pow_add,
        show 2 * α + 2 * p + 2 = 2 * α + (2 * p + 2) by ring,
        show 2 * α + 2 * p + N + 2 = 2 * α + (2 * p + N + 2) by ring]
      ring
    rw [e, one_div_sqrt_pow_two_mul hα, pow_add]
    have hne : (2 * α) ≠ 0 := by positivity
    field_simp
    ring

/-- **The limit, coefficientwise** ([DSS92, III.1.2.4, Theorem 1, p. 309]): for every `j`, the
coefficient of `y^j` in `(−1/√(2α))^s C^α_{s,N}(y/√(2α))` tends to that of `H_{s,N}(y)` as
`α → +∞`. -/
theorem tendsto_coeff_gegenbauerRadial (N s j : ℕ) :
    Tendsto (fun α : ℝ => (-(1 / √(2 * α))) ^ s * (gegenbauerRadial α N s).coeff j *
      (1 / √(2 * α)) ^ j) atTop (𝓝 ((hermiteRadial N s).coeff j)) := by
  simp only [gegenbauerRadial, hermiteRadial, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.mul_sum, Finset.sum_mul]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hj : j = 2 * i + s % 2
  · subst hj
    simp only [↓reduceIte]
    exact tendsto_gegenbauerRadial_term N s i
  · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
    exact tendsto_const_nhds

/-! ## The scaled polynomial -/

theorem natDegree_gegenbauerRadial_le (α : ℝ) (N s : ℕ) :
    (gegenbauerRadial α N s).natDegree ≤ s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.1 hi
  have h1 := Nat.div_add_mod s 2
  have h2 := Nat.mod_lt s two_pos
  omega

theorem natDegree_hermiteRadial_le (N s : ℕ) : (hermiteRadial N s).natDegree ≤ s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.1 hi
  have h1 := Nat.div_add_mod s 2
  have h2 := Nat.mod_lt s two_pos
  omega

/-- **The scaled Gegenbauer polynomial** `y ↦ (−1/√(2α))^s C^α_{s,N}(y/√(2α))`, by its
coefficients. -/
def gegenbauerScaled (α : ℝ) (N s : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (s + 1), C ((-(1 / √(2 * α))) ^ s * (gegenbauerRadial α N s).coeff j *
    (1 / √(2 * α)) ^ j) * X ^ j

/-- `gegenbauerScaled α N s` is `y ↦ (−1/√(2α))^s C^α_{s,N}(y/√(2α))`. -/
theorem eval_gegenbauerScaled (α : ℝ) (N s : ℕ) (y : ℝ) :
    (gegenbauerScaled α N s).eval y =
      (-(1 / √(2 * α))) ^ s * (gegenbauerRadial α N s).eval (y / √(2 * α)) := by
  rw [eval_eq_sum_range' (n := s + 1) (Nat.lt_succ_of_le (natDegree_gegenbauerRadial_le α N s)),
    gegenbauerScaled, eval_finsetSum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_one_div y, mul_pow]
  ring

/-! ## Locally uniform convergence -/

/-- Finite sums `∑_j a_j(α) G_j` with `G_j` continuous and `a(α) → b` converge locally
uniformly to `∑_j b_j G_j`. -/
theorem tendstoLocallyUniformly_sum_smul {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ι → X → E}
    (hG : ∀ j, Continuous (G j)) {a : ℝ → ι → ℝ} {b : ι → ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    TendstoLocallyUniformly (fun α y => ∑ j, a α j • G j y) (fun y => ∑ j, b j • G j y)
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK u hu
  have hf : ContinuousOn (Function.uncurry fun (p : ι → ℝ) (y : X) => ∑ j, p j • G j y)
      (Set.univ ×ˢ K) :=
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).smul ((hG j).comp continuous_snd)).continuousOn
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hf (Set.mem_univ b) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [ha hv] with α hα y hy
  exact hvu _ hα y hy

variable {n k : ℕ} {M : CliffordPolynomial n}

/-- **Theorem 1 of III.1.2.4** ([DSS92, III.1.2.4, Theorem 1, pp. 308–309]): for `M`
homogeneous of degree `k` and monogenic in `ℝⁿ`, the functions
`x ↦ (−1/√(2α))^s C^α_{s,n,k}(x/√(2α)) M(x)` tend to `H_s(M)(x)` locally uniformly on `ℝⁿ` as
`α → +∞`, where `C^α_s(M) = C^α_{s,n,k}(x) M(x)`
(`cliffordGegenbauer_eq_aeval_gegenbauerRadial`). -/
theorem tendstoLocallyUniformly_cliffordGegenbauerScaled
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    TendstoLocallyUniformly
      (fun α : ℝ => cliffordCoordinates (cliffordPolynomialRealize n
        (aeval (polynomialPositionLinearMap (n := n)) (gegenbauerScaled α (n + 2 * k) s) M)))
      (cliffordCoordinates (cliffordPolynomialRealize n (cliffordHermite s M))) atTop := by
  have hG : ∀ j : Fin (s + 1), Continuous (cliffordCoordinates (cliffordPolynomialRealize n
      (((polynomialPositionLinearMap (n := n)) ^ (j : ℕ)) M))) := fun j =>
    (cliffordPolynomialRealize_smooth _).continuous
  have ha : Tendsto (fun α : ℝ => fun j : Fin (s + 1) =>
      (-(1 / √(2 * α))) ^ s * (gegenbauerRadial α (n + 2 * k) s).coeff j *
        (1 / √(2 * α)) ^ (j : ℕ)) atTop
      (𝓝 fun j : Fin (s + 1) => (hermiteRadial (n + 2 * k) s).coeff j) :=
    tendsto_pi_nhds.2 fun j => tendsto_coeff_gegenbauerRadial _ _ _
  have hconv := tendstoLocallyUniformly_sum_smul hG ha
  have hcoords : ∀ (q : Polynomial ℝ), q.natDegree < s + 1 →
      cliffordCoordinates (cliffordPolynomialRealize n
        (aeval (polynomialPositionLinearMap (n := n)) q M)) = fun y => ∑ j : Fin (s + 1),
          q.coeff j • cliffordCoordinates (cliffordPolynomialRealize n
            (((polynomialPositionLinearMap (n := n)) ^ (j : ℕ)) M)) y := by
    intro q hq
    funext y
    rw [aeval_eq_sum_range' hq, LinearMap.sum_apply, map_sum, ← Fin.sum_univ_eq_sum_range]
    simp [cliffordCoordinates, map_sum, map_smul, Finset.sum_apply]
  have hdegS : ∀ α : ℝ, (gegenbauerScaled α (n + 2 * k) s).natDegree < s + 1 := fun α =>
    Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  have hcoeffS : ∀ α : ℝ, ∀ j : Fin (s + 1), (gegenbauerScaled α (n + 2 * k) s).coeff j =
      (-(1 / √(2 * α))) ^ s * (gegenbauerRadial α (n + 2 * k) s).coeff j *
        (1 / √(2 * α)) ^ (j : ℕ) := fun α j => by
    rw [gegenbauerScaled, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range, j.2, ↓reduceIte]
  rw [cliffordHermite_eq_aeval_hermiteRadial hM hmono,
    hcoords _ (Nat.lt_succ_of_le (natDegree_hermiteRadial_le _ s))]
  refine hconv.congr fun α => ?_
  rw [hcoords _ (hdegS α)]
  intro y
  simp only [hcoeffS]

end CliffordAnalysis
