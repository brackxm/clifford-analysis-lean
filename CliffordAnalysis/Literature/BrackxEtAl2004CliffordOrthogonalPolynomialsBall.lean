/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CliffordBallOrthogonalPolynomials
public import ClassicalAnalysis.SpecialFunctions.JacobiMomentHypergeometric
public import ClassicalAnalysis.Sphere.BallDivergence

/-!
# [BDeSS04d]: Clifford algebra-valued orthogonal polynomials in the open unit ball of Euclidean space

F. Brackx, N. De Schepper and F. Sommen, "Clifford algebra-valued orthogonal polynomials in the open
unit ball of Euclidean space," *International Journal of Mathematics and Mathematical Sciences*
2004, no. 52, 2761–2772, doi:10.1155/S0161171204401045 (Crossref); read in full in the authors'
preprint and its LaTeX source. The paper has no numbered results but the Proposition of §3 and the
displays (vglin), (Jacobiweight), (hyp1), (hyp2), (recAtia), (recAtia2), (exprJac), (uitdr1),
(uitdr2), (GegCnops); the declarations are named by section.

The setting is [BDeSS05]'s: `ℂ_m = ℂ ⊗ ℝ_{0,m}`, `r = |x|` (`euclideanNorm`), `ix` (`iVec`),
`P^± = ½(1 ± iω)`, the conjugation `complexCliffordConj`, the `ℂ_m`-valued integral
`complexCliffordIntegral`, `A_m = σ(S^{m−1})`; the integral over the open unit ball `B(1)` is that
of the indicator of `{x : |x| < 1}`.

Where the formal statement departs from the paper:

* a weight `W(ix)` on `B(1)` is either the series `∑ bⱼ (ix)ʲ` of a power series converging on
  `]−1, 1[` (`iVecSeries`), or any `ℂ_m`-valued function equal to `W(r) P⁺ + W(−r) P⁻` on the
  punctured ball (`IsBallWeight`, Proposition (iv)); `(1 ± ix)^α` are the binomial series
  (`onePlusIVecRPow`, `oneSubIVecRPow`), `(1 + ix)^α (1 − ix)^β` their product; the integrability
  the paper assumes tacitly is assumed in Type 1;
* `F(a, b; c; −1)` in (hyp1), (hyp2) and `N(n)` is the limit of the partial sums of the series
  (it converges, absolutely only for `α + β > −1`), with mathlib's
  `ordinaryHypergeometricCoefficient`; `B(x, y) = Γ(x)Γ(y)/Γ(x + y)` is written out;
* the Gram–Schmidt polynomials `p_n` are `gjPolynomial` (monic), their values at `ix` the
  generalized Clifford–Jacobi polynomials; Belmehdi's `S_n^{(α,γ)}` are defined by their
  recurrence (`generalizedGegenbauer`), Atia's polynomials by theirs (`atiaPolynomial`, in the
  real parameter `μ < 1`, the paper's `Re(−μ) > −1`, and `α > −1` real); the theorems of Atia and
  Belmehdi the paper quotes are proved (orthogonality, Jacobi forms), with `α + γ + 1 ≠ 0`
  (`2α + 1 − μ ≠ 0`), where the printed `κ₁` is `0/0`; the Gamma forms take `α + γ + 1 > 0`;
* the statements on `B(1)` with `γ = m/2 − 1` or `μ = 1 − m` take `m ≥ 2` (the paper's `m > 1`);
* Cnops' `C^α_{n,m}(x)` are [DSS92]'s `C^α_{n,m,0}` (`gegenbauerRadial`) at the vector variable
  `x = −i(ix)` (`vecC`), with `x² = −|x|²`; (GegCnops) is also stated as the polynomial identity in
  `s = x²` (`section_6_gegCnops_line`);
* the recurrence of `Q_n` and the Maple lists `J̃₀, …, J̃₅` (§5), `G₀, …, G₅` (§6) are stated with
  real scalars acting on `ℂ_m`, for `α > −1` (and `m ≥ 2` for `G_n`), where the printed denominators
  do not vanish; the denominators are as printed, the lists are proved from the recurrences;
* Proposition (i), "`W(ix)` is real-analytic in `(x₁, …, x_m)`", is the analyticity of the
  coordinates of `W(ix)` in the basis `1 ⊗ e_A` (`complexCliffordBasis`), `ℂ_m ≅ ℂ^{2^m}`;
* `∫_{S^{m−1}} ω dS(ω) = 0` is stated for the vector `ω ∈ S^{m−1} ⊆ ℝ^m`, i.e. coordinatewise.

Each declaration's docstring gives its section. This file is [BDeSS04d]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Topology TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS04d

variable {m : ℕ}

/-! ### §2 -/

/-- **[BDeSS04d, §2]**: `P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P⁺)² = P⁺`, `(P⁻)² = P⁻`. -/
theorem section_2_relations {x : EuclideanPoint m} (hx : x ≠ 0) :
    cliffordHeavisidePos x + cliffordHeavisideNeg x = 1 ∧
      cliffordHeavisidePos x * cliffordHeavisideNeg x = 0 ∧
      cliffordHeavisideNeg x * cliffordHeavisidePos x = 0 ∧
      cliffordHeavisidePos x * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      cliffordHeavisideNeg x * cliffordHeavisideNeg x = cliffordHeavisideNeg x :=
  cliffordHeaviside_relations hx

/-- **[BDeSS04d, §2]**: `iω P^± = ±P^±` and hence `ix P^± = ±r P^±`. -/
theorem section_2_eigen {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVec (unitDirection x) * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      iVec (unitDirection x) * cliffordHeavisideNeg x = -cliffordHeavisideNeg x ∧
      iVec x * cliffordHeavisidePos x = (euclideanNorm x : ℂ) • cliffordHeavisidePos x ∧
      iVec x * cliffordHeavisideNeg x = -((euclideanNorm x : ℂ) • cliffordHeavisideNeg x) :=
  cliffordHeaviside_eigen hx

/-! ### §3: the general construction -/

/-- **[BDeSS04d, Proposition (i)]**: if `W(r) = ∑ bⱼ rʲ` on `]−ρ, ρ[`, then in `B(0, ρ)`, `W(ix)` is
real-analytic in the variables `(x₁, …, x_m)`. -/
theorem proposition_i {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) :
    AnalyticOnNhd ℝ (fun x : EuclideanPoint m => (complexCliffordBasis m).equivFun (iVecSeries b x))
      {x : EuclideanPoint m | euclideanNorm x < ρ} :=
  analyticOnNhd_iVecSeries hW

/-- **[BDeSS04d, Proposition (ii)]**: if `W(r) = ∑ bⱼ rʲ` on `]−ρ, ρ[`, then in `B(0, ρ)`,
`W(ix) P⁺ = P⁺ W(ix) = W(r) P⁺`. -/
theorem proposition_ii {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisidePos x = cliffordHeavisidePos x * iVecSeries b x ∧
      cliffordHeavisidePos x * iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x :=
  iVecSeries_mul_cliffordHeavisidePos hW hx hx0

/-- **[BDeSS04d, Proposition (iii)]**: in `B(0, ρ)`, `W(ix) P⁻ = P⁻ W(ix) = W(−r) P⁻`. -/
theorem proposition_iii {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisideNeg x = cliffordHeavisideNeg x * iVecSeries b x ∧
      cliffordHeavisideNeg x * iVecSeries b x = W (-euclideanNorm x) • cliffordHeavisideNeg x :=
  iVecSeries_mul_cliffordHeavisideNeg hW hx hx0

/-- **[BDeSS04d, Proposition (iv)]**: in `B(0, ρ)`, `W(ix) = W(r) P⁺ + W(−r) P⁻`. -/
theorem proposition_iv {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) :
    iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x :=
  iVecSeries_eq_of_lt hW hx

/-- **[BDeSS04d, §3.1, (vglin)]**, Type 1: for `W(r) = ∑ bⱼ rʲ` on `]−1, 1[`,
`∫_{B(1)} p̄(ix) W(ix) q(ix) dx = (A_m/2) ∫_{−1}^{1} p̄(r) W(r) |r|^{m−1} q(r) dr`. -/
theorem section_3_1 (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (-1 : ℝ)..1,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_ball_conj_aeval_mul_mul_aeval hm (isBallWeight_iVecSeries hW) p q hint

/-- **[BDeSS04d, §3.1]**: `∫_{S^{m−1}} ω dS(ω) = 0`. -/
theorem section_3_1_sphere :
    ∫ ω, (ω : EuclideanSpace ℝ (Fin m)) ∂sphereMeasure m = 0 :=
  integral_sphere_clm_eq_zero (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))

/-- **[BDeSS04d, §3.1]**: `p_n(ix)`, `p_{n'}(ix)` are orthogonal on `B(1)` for `W(ix)` if and only
if `p_n(r)`, `p_{n'}(r)` are orthogonal on `[−1, 1]` for `W(r)|r|^{m−1}`. -/
theorem section_3_1_iff (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r in (-1 : ℝ)..1, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 :=
  complexCliffordIntegral_ball_eq_zero_iff hm (isBallWeight_iVecSeries hW) p q hint

/-- **[BDeSS04d, §3.1]**, `m` odd: the weight on `[−1, 1]` is `W(r) r^{m−1}`. -/
theorem section_3_1_odd (hm : Odd m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r in (-1 : ℝ)..1, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 :=
  complexCliffordIntegral_ball_eq_zero_iff_of_odd hm (isBallWeight_iVecSeries hW) p q hint

/-- **[BDeSS04d, §3.2]**, Type 2: `∫_{B(1)} p̄(ix) W(ix) P⁺ q(ix) dx =
(A_m/2) ∫₀¹ p̄(r) W(r) r^{m−1} q(r) dr`. -/
theorem section_3_2 (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x *
          cliffordHeavisidePos x * aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (0 : ℝ)..1,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_ball_conj_aeval_mul_mul_cliffordHeavisidePos_mul_aeval hm
    (isBallWeight_iVecSeries hW) p q

/-- **[BDeSS04d, §3.2]**, with `W(ix)P⁻ = W(−r)P⁻`:
`(p_n(ix), p_{n'}(ix)) = (A_m/2)(−1)^{m−1} ∫_{−1}^0 p̄_n(r) W(r) r^{m−1} p_{n'}(r) dr`. -/
theorem section_3_2_neg (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x *
          cliffordHeavisideNeg x * aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2 * (-1) ^ (m - 1)) • ∫ r in (-1 : ℝ)..0,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_ball_conj_aeval_mul_mul_cliffordHeavisideNeg_mul_aeval hm
    (isBallWeight_iVecSeries hW) p q

/-! ### §4: the generalized Clifford–Jacobi polynomials -/

/-- **[BDeSS04d, §4, (Jacobiweight)]**: `(1 + x)^α (1 − x)^β |x|^{m−1}` is Vanlessen's generalized
Jacobi weight with `n₀ = 1`, `x₁ = 0`, `2λ₁ = m − 1`, `h = 1`, `α` and `β` switched. -/
theorem section_4_vanlessen (α β : ℝ) (hm : 1 ≤ m) (x : ℝ) :
    gjWeight α β m x = vanlessenWeight β α (fun _ => 1) (n₀ := 1) (fun _ => 0)
      (fun _ => ((m : ℝ) - 1) / 2) x :=
  gjWeight_eq_vanlessen α β hm x

/-- **[BDeSS04d, §4]**: the weight yields a sequence of (monic) orthogonal polynomials. -/
theorem section_4_existence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    IsMonicOrthogonal (gjForm hα hβ m) (gjPolynomial hα hβ m) :=
  isMonicOrthogonal_gjPolynomial hα hβ m

/-- **[BDeSS04d, §4]**, Gram–Schmidt on `1, r, r², …`:
`p_n = rⁿ − ∑_{k<n} ⟨p_k, rⁿ⟩/⟨p_k, p_k⟩ p_k`. -/
theorem section_4_gram_schmidt {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    gjPolynomial hα hβ m n = X ^ n - ∑ k : Fin n, C (gjForm hα hβ m (X ^ n) (gjPolynomial hα hβ m k) /
      gjForm hα hβ m (gjPolynomial hα hβ m k) (gjPolynomial hα hβ m k)) * gjPolynomial hα hβ m k :=
  gramSchmidtMonic_eq (gjForm hα hβ m) n

/-- **[BDeSS04d, §4, (hyp1)]**: `∫₀¹ rⁿ (1 + r)^α (1 − r)^β dr =
Γ(n + 1) Γ(β + 1)/Γ(β + n + 2) F(−α, n + 1; β + n + 2; −1)`. -/
theorem section_4_hyp1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    Tendsto (fun N => Real.Gamma (n + 1) * Real.Gamma (β + 1) / Real.Gamma (β + n + 2) *
      ∑ k ∈ Finset.range N, ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + 1) (β + n + 2) k *
        (-1) ^ k) atTop (𝓝 (∫ r in (0 : ℝ)..1, r ^ n * (1 + r) ^ α * (1 - r) ^ β)) :=
  tendsto_integral_one_add_rpow_mul_one_sub_rpow hα hβ n

/-- **[BDeSS04d, §4, (hyp2)]**: `∫₀¹ rⁿ (1 − r)^α (1 + r)^β dr =
Γ(n + 1) Γ(α + 1)/Γ(α + n + 2) F(−β, n + 1; α + n + 2; −1)`. -/
theorem section_4_hyp2 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    Tendsto (fun N => Real.Gamma (n + 1) * Real.Gamma (α + 1) / Real.Gamma (α + n + 2) *
      ∑ k ∈ Finset.range N, ordinaryHypergeometricCoefficient (-β) ((n : ℝ) + 1) (α + n + 2) k *
        (-1) ^ k) atTop (𝓝 (∫ r in (0 : ℝ)..1, r ^ n * (1 - r) ^ α * (1 + r) ^ β)) :=
  tendsto_integral_one_sub_rpow_mul_one_add_rpow hα hβ n

/-- **[BDeSS04d, §4]**: `N(n) = ∫_{−1}^{1} rⁿ (1 + r)^α (1 − r)^β |r|^{m−1} dr =
(−1)ⁿ B(n + m, α + 1) F(−β, n + m; α + n + m + 1; −1) + B(n + m, β + 1) F(−α, n + m; β + n + m + 1; −1)`. -/
theorem section_4_moments {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hm : 1 ≤ m) (n : ℕ) :
    Tendsto (fun N => (-1) ^ n * (Real.Gamma (n + m) * Real.Gamma (α + 1) /
        Real.Gamma (α + n + m + 1) * ∑ k ∈ Finset.range N,
          ordinaryHypergeometricCoefficient (-β) ((n : ℝ) + m) (α + n + m + 1) k * (-1) ^ k) +
      Real.Gamma (n + m) * Real.Gamma (β + 1) / Real.Gamma (β + n + m + 1) *
        ∑ k ∈ Finset.range N,
          ordinaryHypergeometricCoefficient (-α) ((n : ℝ) + m) (β + n + m + 1) k * (-1) ^ k)
      atTop (𝓝 (gjMoment α β m n)) :=
  tendsto_gjMoment hα hβ hm n

/-- **[BDeSS04d, §4]**: `p₀ = 1`, `p₁ = r − N(1)/N(0)`,
`p₂ = r² − (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) r − N(2)/N(0)
+ (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) N(1)/N(0)`. -/
theorem section_4_first {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    gjPolynomial hα hβ m 0 = 1 ∧
      gjPolynomial hα hβ m 1 = X - C (gjMoment α β m 1 / gjMoment α β m 0) ∧
      gjPolynomial hα hβ m 2 = X ^ 2 -
        C ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2)) * X -
        C (gjMoment α β m 2 / gjMoment α β m 0) +
        C ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2) *
            (gjMoment α β m 1 / gjMoment α β m 0)) :=
  ⟨gjPolynomial_zero hα hβ m, gjPolynomial_one hα hβ m, gjPolynomial_two hα hβ m⟩

/-- **[BDeSS04d, §4]**: `J₀(ix) = 1`, `J₁(ix) = ix − N(1)/N(0)`, `J₂(ix)` as `p₂` at `ix`. -/
theorem section_4_first_clifford {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x : EuclideanPoint m) :
    generalizedCliffordJacobi hα hβ m 0 x = 1 ∧
      generalizedCliffordJacobi hα hβ m 1 x =
        iVec x - (gjMoment α β m 1 / gjMoment α β m 0) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordJacobi hα hβ m 2 x = iVec x ^ 2 -
        ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2)) • iVec x -
        (gjMoment α β m 2 / gjMoment α β m 0) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) +
        ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2) *
            (gjMoment α β m 1 / gjMoment α β m 0)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  generalizedCliffordJacobi_first hα hβ x

/-- **[BDeSS04d, §4]**: the generalized Clifford–Jacobi polynomials are orthogonal on `B(1)` for
`(1 + ix)^α (1 − ix)^β`. -/
theorem section_4_orthogonal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hm : 0 < m) {n k : ℕ}
    (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (generalizedCliffordJacobi hα hβ m n x) *
          (onePlusIVecRPow α x * oneSubIVecRPow β x) * generalizedCliffordJacobi hα hβ m k x) = 0 :=
  integral_ball_generalizedCliffordJacobi hα hβ hm hnk

/-! ### §5: the case `β = α + 1` -/

/-- **[BDeSS04d, §5, (recAtia)]**, after Atia (2000): the monic polynomials of the recurrence with
Atia's `β_n`, `γ_n` are orthogonal on `[−1, 1]` for `|x|^{−μ}(1 + x)^α (1 − x)^{α+1}`. -/
theorem section_5_atia {α μ : ℝ} (hα : -1 < α) (hμ : μ < 1) (hc : 2 * α + 1 - μ ≠ 0) :
    IsMonicOrthogonal (atiaForm hα hμ) (atiaPolynomial α μ) :=
  isMonicOrthogonal_atiaPolynomial hα hμ hc

/-- **[BDeSS04d, §5, (recAtia2)]**: at `μ = 1 − m`, `β̃₀ = −m/(2α + m + 2)`,
`β̃_{n+1} = (−1)ⁿ((m − 1)(m + 2n + 2α + 3) + (−1)^{n+1}(2α + 1))/((2n + 2α + m + 2)(2n + 2α + m + 4))`,
`γ̃_{2n+1} = 2(n + α + 1)(2n + m)/(4n + 2α + m + 2)²`,
`γ̃_{2n+2} = (2n + 2)(2n + 2α + m + 2)/(4n + 2α + m + 4)²`. -/
theorem section_5_tilde (α : ℝ) (n : ℕ) :
    atiaBeta α (1 - m) 0 = -(m : ℝ) / (2 * α + m + 2) ∧
      atiaBeta α (1 - m) (n + 1) = (-1) ^ n * (((m : ℝ) - 1) * (m + 2 * n + 2 * α + 3) +
        (-1) ^ (n + 1) * (2 * α + 1)) / ((2 * n + 2 * α + m + 2) * (2 * n + 2 * α + m + 4)) ∧
      atiaGamma α (1 - m) (2 * n) =
        2 * (n + α + 1) * (2 * n + m) / (4 * n + 2 * α + m + 2) ^ 2 ∧
      atiaGamma α (1 - m) (2 * n + 1) =
        (2 * n + 2) * (2 * n + 2 * α + m + 2) / (4 * n + 2 * α + m + 4) ^ 2 :=
  ⟨atiaBeta_one_sub_zero α m, atiaBeta_one_sub_succ α m n, atiaGamma_one_sub_two_mul α m n,
    atiaGamma_one_sub_two_mul_add_one α m n⟩

/-- **[BDeSS04d, §5]**, the recurrence of `J̃_n^{(α,α+1)}(ix)`. -/
theorem section_5_recurrence (α : ℝ) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 0 x = 1 ∧
      atiaCliffordJacobi α m 1 x =
        iVec x - atiaBeta α (1 - m) 0 • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      ∀ n : ℕ, atiaCliffordJacobi α m (n + 2) x =
        (iVec x - atiaBeta α (1 - m) (n + 1) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
            atiaCliffordJacobi α m (n + 1) x -
          atiaGamma α (1 - m) n • atiaCliffordJacobi α m n x :=
  atiaCliffordJacobi_recurrence α x

/-- **[BDeSS04d, §5]**: the `J̃_n^{(α,α+1)}(ix)` are orthogonal on `B(1)` for
`(1 + ix)^α (1 − ix)^{α+1}`. -/
theorem section_5_orthogonal {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) {n k : ℕ} (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (atiaCliffordJacobi α m n x) *
          (onePlusIVecRPow α x * oneSubIVecRPow (α + 1) x) * atiaCliffordJacobi α m k x) = 0 :=
  integral_ball_atiaCliffordJacobi hα hm hnk

/-- **[BDeSS04d, §5]**: they coincide with the generalized Clifford–Jacobi polynomials
`J_n^{(α,α+1)}(ix)`. -/
theorem section_5_coincide {α : ℝ} (hα : -1 < α) (hα1 : -1 < α + 1) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    atiaCliffordJacobi α m n x = generalizedCliffordJacobi hα hα1 m n x :=
  atiaCliffordJacobi_eq_generalizedCliffordJacobi hα hm n x

/-- **[BDeSS04d, §5]**, the Maple list `J̃₀, …, J̃₅` (`J̃ₙ = J̃_n^{(α,α+1)}(ix)`). -/
theorem section_5_list {α : ℝ} (hα : -1 < α) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 0 x = 1 ∧
      atiaCliffordJacobi α m 1 x =
        iVec x + (m / (2 + m + 2 * α)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      atiaCliffordJacobi α m 2 x = iVec x ^ 2 + (2 / (2 * α + 4 + m)) • iVec x -
        (m / (2 * α + 4 + m)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      atiaCliffordJacobi α m 3 x = iVec x ^ 3 + ((2 + m) / (2 * α + 6 + m)) • iVec x ^ 2 -
        ((2 + m) / (2 * α + 6 + m)) • iVec x -
        ((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m))) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      atiaCliffordJacobi α m 4 x = iVec x ^ 4 + (4 / (2 * α + 8 + m)) • iVec x ^ 3 -
        (2 * (2 + m) / (2 * α + 8 + m)) • iVec x ^ 2 -
        (4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) • iVec x +
        (m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      atiaCliffordJacobi α m 5 x = iVec x ^ 5 + ((4 + m) / (2 * α + 10 + m)) • iVec x ^ 4 -
        (2 * (4 + m) / (2 * α + 10 + m)) • iVec x ^ 3 -
        (2 * (2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) • iVec x ^ 2 +
        ((2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) • iVec x +
        (m * (4 + m) * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m) * (2 * α + 10 + m))) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  ⟨(atiaCliffordJacobi_recurrence α x).1, atiaCliffordJacobi_one α x, atiaCliffordJacobi_two hα x,
    atiaCliffordJacobi_three hα x, atiaCliffordJacobi_four hα x, atiaCliffordJacobi_five hα x⟩

/-! ### §6: the generalized Clifford–Gegenbauer polynomials -/

/-- **[BDeSS04d, §6]**, after Belmehdi (2001): the generalized Gegenbauer polynomials are
orthogonal on `[−1, 1]` for `(1 − x²)^α |x|^{2γ+1}`. -/
theorem section_6_belmehdi {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0) :
    IsMonicOrthogonal (ggForm hα hγ) (generalizedGegenbauer α γ) :=
  isMonicOrthogonal_generalizedGegenbauer hα hγ hc

/-- **[BDeSS04d, §6]**: `S_{2n} = n! Γ(n + α + γ + 1)/Γ(2n + α + γ + 1) P_n^{(α,γ)}(2x² − 1)`. -/
theorem section_6_jacobi_even {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 1) / Real.Gamma (2 * n + α + γ + 1) *
        (jacobiP n α γ).eval (2 * x ^ 2 - 1) :=
  generalizedGegenbauer_two_mul_Gamma hα hγ hc n x

/-- **[BDeSS04d, §6]**: `S_{2n+1} = n! Γ(n + α + γ + 2)/Γ(2n + α + γ + 2) x P_n^{(α,γ+1)}(2x² − 1)`. -/
theorem section_6_jacobi_odd {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 2) / Real.Gamma (2 * n + α + γ + 2) *
        (x * (jacobiP n α (γ + 1)).eval (2 * x ^ 2 - 1)) :=
  generalizedGegenbauer_two_mul_add_one_Gamma hα hγ hc n x

/-- **[BDeSS04d, §6, (exprJac)]**: `P_n^{(α,γ)}(x) = Γ(α + n + 1)/(n! Γ(α + γ + n + 1))
∑_{r ≤ n} C(n, r) Γ(α + γ + n + r + 1)/Γ(α + r + 1) ((x − 1)/2)^r`, the first form being the
definition (`jacobiP_eval`). -/
theorem section_6_exprJac (n : ℕ) {α γ : ℝ} (hα : -1 < α) (hc : 0 < α + γ + n + 1) (x : ℝ) :
    (jacobiP n α γ).eval x = Real.Gamma (α + n + 1) / (n.factorial * Real.Gamma (α + γ + n + 1)) *
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + γ + n + r + 1) /
        Real.Gamma (α + r + 1)) * ((x - 1) / 2) ^ r :=
  jacobiP_eval_eq_sum_Gamma n hα hc x

/-- **[BDeSS04d, §6, (uitdr1)]**, both forms. -/
theorem section_6_uitdr1 {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
        n.factorial * Real.Gamma (n + α + γ + 1) / Real.Gamma (2 * n + α + γ + 1) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + γ) (n - r) * x ^ (2 * r) * (x ^ 2 - 1) ^ (n - r) ∧
      (generalizedGegenbauer α γ (2 * n)).eval x =
        Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + γ + 1) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + γ + n + r + 1) /
            Real.Gamma (α + r + 1)) * (x ^ 2 - 1) ^ r :=
  ⟨generalizedGegenbauer_two_mul_eq_sum hα hγ hc n x,
    generalizedGegenbauer_two_mul_eq_sum_Gamma hα hγ hc n x⟩

/-- **[BDeSS04d, §6, (uitdr2)]**, both forms. -/
theorem section_6_uitdr2 {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
        n.factorial * Real.Gamma (n + α + γ + 2) / Real.Gamma (2 * n + α + γ + 2) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + γ + 1) (n - r) * x ^ (2 * r + 1) * (x ^ 2 - 1) ^ (n - r) ∧
      (generalizedGegenbauer α γ (2 * n + 1)).eval x =
        Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + γ + 2) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + γ + 2 + n + r) /
            Real.Gamma (α + r + 1)) * (x * (x ^ 2 - 1) ^ r) :=
  ⟨generalizedGegenbauer_two_mul_add_one_eq_sum hα hγ hc n x,
    generalizedGegenbauer_two_mul_add_one_eq_sum_Gamma hα hγ hc n x⟩

/-- **[BDeSS04d, §6]**: for `γ = m/2 − 1`, `m ≥ 2`, they are the orthogonal polynomials of
`(1 − x²)^α |x|^{m−1}`, i.e. the generalized Clifford–Jacobi polynomials with `α = β`. -/
theorem section_6_half {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) :
    gjPolynomial hα hα m = generalizedGegenbauer α ((m : ℝ) / 2 - 1) :=
  gjPolynomial_eq_generalizedGegenbauer hα hm

/-- **[BDeSS04d, §6]**: `κ̃_{n+1} = (n + 1 + δ̃ₙ)(n + 1 + 2α + δ̃ₙ)/(4(n + α + m/2)(n + α + m/2 + 1))`. -/
theorem section_6_kappa (α : ℝ) (n : ℕ) :
    ggKappa α ((m : ℝ) / 2 - 1) n =
      ((n : ℝ) + 1 + ((m : ℝ) - 1) * (1 + (-1) ^ n) / 2) *
        ((n : ℝ) + 1 + 2 * α + ((m : ℝ) - 1) * (1 + (-1) ^ n) / 2) /
          (4 * ((n : ℝ) + α + m / 2) * ((n : ℝ) + α + m / 2 + 1)) :=
  ggKappa_half_sub_one α m n

/-- **[BDeSS04d, §6]**, the recurrence of `G_n^{(α)}(ix)`. -/
theorem section_6_recurrence (α : ℝ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 0 x = 1 ∧ generalizedCliffordGegenbauer α m 1 x = iVec x ∧
      ∀ n : ℕ, generalizedCliffordGegenbauer α m (n + 2) x =
        iVec x * generalizedCliffordGegenbauer α m (n + 1) x -
          ggKappa α ((m : ℝ) / 2 - 1) n • generalizedCliffordGegenbauer α m n x :=
  generalizedCliffordGegenbauer_recurrence α x

/-- **[BDeSS04d, §6]**: `G_n^{(α)}(ix)` are orthogonal on `B(1)` for `(1 − |x|²)^α`. -/
theorem section_6_orthogonal {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) {n k : ℕ} (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (generalizedCliffordGegenbauer α m n x) *
          ((((1 - euclideanNormSq x) ^ α : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
            generalizedCliffordGegenbauer α m k x) = 0 :=
  integral_ball_generalizedCliffordGegenbauer hα hm hnk

/-- **[BDeSS04d, §6]**, the Jacobi forms of `G_{2n}^{(α)}(ix)` and `G_{2n+1}^{(α)}(ix)`. -/
theorem section_6_jacobi_clifford {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n) x =
        ((n.factorial * Real.Gamma (n + α + m / 2) / Real.Gamma (2 * n + α + m / 2) *
          (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) •
            (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordGegenbauer α m (2 * n + 1) x =
        ((n.factorial * Real.Gamma (n + α + m / 2 + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
          (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • iVec x :=
  ⟨generalizedCliffordGegenbauer_two_mul hα hm n x,
    generalizedCliffordGegenbauer_two_mul_add_one hα hm n x⟩

/-- **[BDeSS04d, §6]**, the explicit expressions of `G_{2n}^{(α)}(ix)`. -/
theorem section_6_explicit_even {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n) x =
        ((n.factorial * Real.Gamma (n + α + m / 2) / Real.Gamma (2 * n + α + m / 2) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + m / 2 - 1) (n - r) * euclideanNormSq x ^ r *
              (euclideanNormSq x - 1) ^ (n - r) : ℝ) : ℂ) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordGegenbauer α m (2 * n) x =
        ((Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + m / 2) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + n + r + m / 2) /
            Real.Gamma (α + r + 1)) * (euclideanNormSq x - 1) ^ r : ℝ) : ℂ) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  generalizedCliffordGegenbauer_two_mul_eq_sum hα hm n x

/-- **[BDeSS04d, §6]**, the explicit expressions of `G_{2n+1}^{(α)}(ix)`. -/
theorem section_6_explicit_odd {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n + 1) x =
        ((n.factorial * Real.Gamma (n + α + m / 2 + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + m / 2) (n - r) * euclideanNormSq x ^ r *
              (euclideanNormSq x - 1) ^ (n - r) : ℝ) : ℂ) • iVec x ∧
      generalizedCliffordGegenbauer α m (2 * n + 1) x =
        ((Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + n + r + m / 2 + 1) /
            Real.Gamma (α + r + 1)) * (euclideanNormSq x - 1) ^ r : ℝ) : ℂ) • iVec x :=
  generalizedCliffordGegenbauer_two_mul_add_one_eq_sum hα hm n x

/-- **[BDeSS04d, §6]**: the generalized Clifford–Gegenbauer polynomials coincide with the
generalized Clifford–Jacobi polynomials `J_n^{(α,α)}(ix)`. -/
theorem section_6_coincide {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m n x = generalizedCliffordJacobi hα hα m n x :=
  generalizedCliffordGegenbauer_eq_generalizedCliffordJacobi hα hm n x

/-- **[BDeSS04d, §6, (GegCnops)]** in `s = x²`: `C^α_{2n,m} = 2^{2n}(α + n + 1)_n n!
P_n^{(m/2−1,α)}(1 + 2s)` and `C^α_{2n+1,m} = −2^{2n+1}(α + n + 1)_{n+1} n! x P_n^{(m/2,α)}(1 + 2s)`. -/
theorem section_6_gegCnops_line (α : ℝ) (m n : ℕ) (s : ℝ) :
    ∑ i ∈ Finset.range (n + 1), gegenbauerEvenCoeff α m n i * s ^ i =
        2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) * n.factorial *
          (jacobiP n ((m : ℝ) / 2 - 1) α).eval (1 + 2 * s) ∧
      ∑ i ∈ Finset.range (n + 1), gegenbauerOddCoeff α m n i * s ^ i =
        -(2 ^ (2 * n + 1) * (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * n.factorial *
          (jacobiP n ((m : ℝ) / 2) α).eval (1 + 2 * s)) :=
  ⟨sum_gegenbauerEvenCoeff_eq_jacobiP α m n s, sum_gegenbauerOddCoeff_eq_jacobiP α m n s⟩

/-- **[BDeSS04d, §6, (GegCnops)]** and its rewriting by `P_n^{(a,b)}(−x) = (−1)ⁿ P_n^{(b,a)}(x)`:
`C^α_{2n,m}(x) = 2^{2n}(α + n + 1)_n n! P_n^{(m/2−1,α)}(1 + 2x²)
= (−1)ⁿ 2^{2n}(α + n + 1)_n n! P_n^{(α,m/2−1)}(2|x|² − 1)`. -/
theorem section_6_gegCnops_even (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n) x = ((2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
        n.factorial * (jacobiP n ((m : ℝ) / 2 - 1) α).eval (1 + 2 * -euclideanNormSq x) : ℝ) : ℂ) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      cnopsGegenbauer α m (2 * n) x = (((-1) ^ n * 2 ^ (2 * n) * (ascPochhammer ℝ n).eval
        (α + n + 1) * n.factorial * (jacobiP n α ((m : ℝ) / 2 - 1)).eval
          (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  cnopsGegenbauer_two_mul α n x

/-- **[BDeSS04d, §6, (GegCnops)]**: `C^α_{2n+1,m}(x) = −2^{2n+1}(α + n + 1)_{n+1} n! x
P_n^{(m/2,α)}(1 + 2x²) = (−1)^{n+1} 2^{2n+1}(α + n + 1)_{n+1} n! x P_n^{(α,m/2)}(2|x|² − 1)`. -/
theorem section_6_gegCnops_odd (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n + 1) x = ((-(2 ^ (2 * n + 1) * (ascPochhammer ℝ (n + 1)).eval
        (α + n + 1) * n.factorial * (jacobiP n ((m : ℝ) / 2) α).eval
          (1 + 2 * -euclideanNormSq x)) : ℝ) : ℂ) • vecC x ∧
      cnopsGegenbauer α m (2 * n + 1) x = (((-1) ^ (n + 1) * 2 ^ (2 * n + 1) *
        (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * n.factorial *
          (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • vecC x :=
  cnopsGegenbauer_two_mul_add_one α n x

/-- **[BDeSS04d, §6]**: `C^α_{2n,m}(x) = (−1)ⁿ 2^{2n}(α + n + 1)_n (α + n + m/2)_n G_{2n}^{(α)}(ix)`. -/
theorem section_6_relation_even {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n) x = (((-1) ^ n * 2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
      (ascPochhammer ℝ n).eval (α + n + m / 2) : ℝ) : ℂ) •
        generalizedCliffordGegenbauer α m (2 * n) x :=
  cnopsGegenbauer_two_mul_eq hα hm n x

/-- **[BDeSS04d, §6]**: `C^α_{2n+1,m}(x) = (−1)ⁿ i 2^{2n+1}(α + n + 1)_{n+1} (α + n + m/2 + 1)_n
G_{2n+1}^{(α)}(ix)`. -/
theorem section_6_relation_odd {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n + 1) x = ((-1) ^ n * Complex.I * (2 ^ (2 * n + 1) *
      (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * (ascPochhammer ℝ n).eval (α + n + m / 2 + 1) :
        ℝ)) • generalizedCliffordGegenbauer α m (2 * n + 1) x :=
  cnopsGegenbauer_two_mul_add_one_eq hα hm n x

/-- **[BDeSS04d, §6]**, the examples `G₀, …, G₅` (`Gₙ = G_n^{(α)}(ix)`). -/
theorem section_6_list {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 0 x = 1 ∧ generalizedCliffordGegenbauer α m 1 x = iVec x ∧
      generalizedCliffordGegenbauer α m 2 x =
        iVec x ^ 2 - (m / (2 * α + m + 2)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordGegenbauer α m 3 x = iVec x ^ 3 - ((m + 2) / (2 * α + m + 4)) • iVec x ∧
      generalizedCliffordGegenbauer α m 4 x =
        iVec x ^ 4 - ((m + 2) / (α + m / 2 + 3)) • iVec x ^ 2 +
        (((m - 2) * (m + 4) + 8) / ((2 * α + m + 6) * (2 * α + m + 4))) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordGegenbauer α m 5 x =
        iVec x ^ 5 - ((m + 4) / (α + m / 2 + 4)) • iVec x ^ 3 +
        (((m - 2) * (m + 8) + 24) / ((2 * α + m + 8) * (2 * α + m + 6))) • iVec x :=
  ⟨(generalizedCliffordGegenbauer_recurrence α x).1, (generalizedCliffordGegenbauer_recurrence α x).2.1,
    generalizedCliffordGegenbauer_two hα hm x, generalizedCliffordGegenbauer_three hα hm x,
    generalizedCliffordGegenbauer_four hα hm x, generalizedCliffordGegenbauer_five hα hm x⟩

/-! ### §7: the shifted Clifford–Jacobi polynomials -/

/-- **[BDeSS04d, §7]**: `∫₀¹ P_n^{(α,m−1)}(2r − 1) P_{n'}^{(α,m−1)}(2r − 1) (1 − r)^α r^{m−1} dr =
Γ(α + n + 1) Γ(m + n)/(n! Γ(α + n + m)(α + 2n + m)) δ_{n,n'}`. -/
theorem section_7_line {α : ℝ} (hα : -1 < α) (hm : 1 ≤ m) (n n' : ℕ) :
    ∫ r in (0 : ℝ)..1, (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
        (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - r) ^ α * r ^ (m - 1)) =
      if n = n' then Real.Gamma (α + n + 1) * Real.Gamma (m + n) /
        (n.factorial * Real.Gamma (α + n + m) * (α + 2 * n + m)) else 0 :=
  integral_shiftedJacobi_mul hα hm n n'

/-- **[BDeSS04d, §7]**: `∫_{B(1)} Q_n(ix) (1 − ix)^α P⁺ Q_{n'}(ix) dx =
(A_m/2) Γ(α + n + 1) Γ(m + n)/(n! Γ(α + n + m)(α + 2n + m)) δ_{n,n'}`. -/
theorem section_7_orthogonal {α : ℝ} (hα : -1 < α) (hm : 0 < m) (n n' : ℕ) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => shiftedCliffordJacobi α m n x * oneSubIVecRPow α x * cliffordHeavisidePos x *
          shiftedCliffordJacobi α m n' x) =
      (((sphereMeasure m).real univ / 2 *
        if n = n' then Real.Gamma (α + n + 1) * Real.Gamma (m + n) /
          (n.factorial * Real.Gamma (α + n + m) * (α + 2 * n + m)) else 0 : ℝ) : ℂ) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  integral_ball_shiftedCliffordJacobi hα hm n n'

/-- **[BDeSS04d, §7]**, the explicit expressions of `Q_n^{(α)}(ix)`. -/
theorem section_7_explicit {α : ℝ} (hα : -1 < α) (hm : 1 ≤ m) (n : ℕ) (x : EuclideanPoint m) :
    shiftedCliffordJacobi α m n x = ∑ k ∈ Finset.range (n + 1), (Ring.choose ((n : ℝ) + α) k *
        Ring.choose ((n : ℝ) + m - 1) (n - k)) • (iVec x ^ k * (iVec x - 1) ^ (n - k)) ∧
      shiftedCliffordJacobi α m n x = (Real.Gamma (α + n + 1) /
        (n.factorial * Real.Gamma (α + m + n))) • ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (Real.Gamma (α + m + n + k) / Real.Gamma (α + k + 1))) •
            (iVec x - 1) ^ k :=
  ⟨shiftedCliffordJacobi_eq_sum α n x, shiftedCliffordJacobi_eq_sum_Gamma hα hm n x⟩

/-- **[BDeSS04d, §7]**, the three-term recurrence of `Q_n^{(α)}(ix)`, `n ≥ 2`. -/
theorem section_7_recurrence {α : ℝ} (hα : -1 < α) (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanPoint m) :
    (2 * n * (α + m + n - 1) * (α + m + 2 * n - 3)) • shiftedCliffordJacobi α m n x =
      ((ascPochhammer ℝ 3).eval (α + m + 2 * n - 3) • ((2 : ℝ) • iVec x - 1) +
          ((α ^ 2 - ((m : ℝ) - 1) ^ 2) * (α + m + 2 * n - 2)) •
            (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) * shiftedCliffordJacobi α m (n - 1) x -
        (2 * (α + n - 1) * (m + n - 2) * (α + m + 2 * n - 1)) •
          shiftedCliffordJacobi α m (n - 2) x :=
  shiftedCliffordJacobi_recurrence hα hm hn x

/-- **[BDeSS04d, §7]**: `Q₀ = 1`, `Q₁(ix) = (α + m + 1) ix − m`,
`Q₂(ix) = (α + m + 3)(α + m + 2)/2 (ix)² − (m + 1)(m + α + 2) ix + m(m + 1)/2`. -/
theorem section_7_first (α : ℝ) (x : EuclideanPoint m) :
    shiftedCliffordJacobi α m 0 x = 1 ∧
      shiftedCliffordJacobi α m 1 x =
        (α + m + 1) • iVec x - (m : ℝ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      shiftedCliffordJacobi α m 2 x = ((α + m + 3) * (α + m + 2) / 2) • iVec x ^ 2 -
        ((m + 1) * (m + α + 2)) • iVec x +
          ((m : ℝ) * (m + 1) / 2) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  shiftedCliffordJacobi_first α x

end CliffordAnalysis.BDeSS04d
