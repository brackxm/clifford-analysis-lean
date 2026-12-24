/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CliffordOrthogonalPolynomials

/-!
# [BDeSS05]: Clifford algebra-valued orthogonal polynomials in Euclidean space

F. Brackx, N. De Schepper and F. Sommen, "Clifford algebra-valued orthogonal polynomials in
Euclidean space," *Journal of Approximation Theory* 137 (2005), no. 1, 108–122,
doi:10.1016/j.jat.2005.08.004; read in the authors' `elsart` preprint (20 pp.), whose pages the
docstrings give.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting: the complex Clifford algebra `ℂ_m = ℂ ⊗ ℝ_{0,m}`
(`ℂ ⊗[ℝ] EuclideanCliffordAlgebra m`), `x = rω`, `r = |x|` (`euclideanNorm`), the vector `ix`
(`iVec`), the Clifford–Heaviside functions `P^± = ½(1 ± iω)` (`cliffordHeavisidePos`,
`cliffordHeavisideNeg`), the conjugation `\overline{c ⊗ a} = c̄ ⊗ ā` (`complexCliffordConj`), the
`ℂ_m`-valued integral over `ℝᵐ` taken in the coordinates of the basis `1 ⊗ e_A`
(`complexCliffordIntegral`), and `A_m = σ(S^{m−1})` (`sphereMeasure`).

Where the formal statement departs from the paper:

* the paper has no numbered results but the Proposition of §3; the declarations are named by
  section; the relations of `P^±` and `iωP^± = ±P^±` are in the text of §2;
* a polynomial `p_n(ix) = ∑ aₖ (ix)ᵏ` with complex coefficients is `aeval (iVec x) p`, a real one
  `aeval (iVec x) (p.map (algebraMap ℝ ℂ))`; `p̄_n(r)` is the complex conjugate of `p_n(r)`;
* a weight `W(ix)` is the series `∑ bⱼ (ix)ʲ` (`iVecSeries`) of a power series `W(r) = ∑ bⱼ rʲ`,
  given by its coefficients and the sums `HasSum (bⱼ rʲ) (W r)`; the Proposition takes them on
  `]−ρ, ρ[` and `x` in `B(0, ρ)`, `x ≠ 0` in (ii)–(iii), where `P^±` is defined; §§3.1–3.2 take them on
  the whole line, which the definition of `W(ix)` by the series at `0` requires and which is more than
  the paper's "real-analytic in `]−∞, +∞[`" (`1/(1 + r²)` is that, its series at `0` is not); the
  integrability the paper assumes tacitly is assumed in Type 1, where both halves of the line enter,
  and not needed in Type 2;
* `m ≥ 1` replaces the paper's `m > 1` throughout; the paper's `|ix|²` and `(ix)²` are `|x|²`
  (`iVec_mul_self`), and its §4 weight `exp(−|ix|²) = exp(−|x|²)` is the scalar `e^{−|x|²} · 1`;
* the generalized Hermite polynomials `K_n^{(γ)}` are defined by the recurrence (recK) the paper
  quotes from Dette (1996) (`generalizedHermite`), and their orthogonality and Laguerre form are proved;
  the generalized Laguerre polynomials are `generalizedLaguerre`, with `C(N, k)` the binomial
  coefficient of a real `N` (`Ring.choose`); the recurrences are stated from `n = 2` on, with
  `n = p + 2`;
* the radial Clifford–Hermite polynomials `H_{n,m}` of Sommen's "Special functions in Clifford analysis and axial symmetry" (1988) are read as [DSS92]'s `H_n(1) =
  (x − ∂)ⁿ 1` (`cliffordHermite`), real-valued in `ℝ_{0,m}`; the paper's `L_n(−x²/2)`, `x² = −|x|²`,
  is `L_n(|x|²/2)`, and `H_{n,m}(√2 x)` enters `ℂ_m` as `1 ⊗ H_{n,m}(√2 x)`;
* the half-range polynomials `φ_n^γ` are any family of monic polynomials of degree `n` orthogonal on
  `[0, ∞)` for `x^γ e^{−x²}`, whose existence is Gram–Schmidt for the positive definite form
  `∫₀^∞ x^γ e^{−x²} p q`; the recurrence and Ball's relations (rec1), (rec2) hold for every such
  family, with the coefficients given by existence, `n` a natural number cast to `ℝ`, and (rec1),
  (rec2) for `n ≥ 1`, `β₀ = 0`; the paper cites Ball for them, and they are proved here from the
  Gamma recurrence of the moments (the Freud equation and an induction); the Clifford
  orthogonality is stated for any family orthogonal for `x^{m−1} e^{−x²}` (monic or not);
* the odd-`m` remark of §3.1 is stated as the equivalence of the orthogonalities for `W(ix)` and
  for `W(r)r^{m−1}`; `β̃₁`, `α̃₁` are stated through the recurrence at `n = 1`, §6's `β₁`, `α₁` at
  `γ = m − 1`;
* Proposition (i), "`W(ix)` is real-analytic in `(x₁, …, x_m)`", is the analyticity of the
  coordinates of `W(ix)` in the basis `1 ⊗ e_A` (`complexCliffordBasis`), `ℂ_m ≅ ℂ^{2^m}`.

The paper prints `β₁ = (γ + 1)/2 − Γ(γ/2 + 1)/Γ((γ + 1)/2)`, without the square of `α₀`
(`section_6_beta_1_printed`).

Each declaration's docstring gives the page. This file is [BDeSS05]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS05

variable {m : ℕ}

/-! ### §2: the Clifford–Heaviside functions -/

/-- **[BDeSS05, §2], p. 5**: `P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P⁺)² = P⁺`, `(P⁻)² = P⁻`. -/
theorem section_2_relations {x : EuclideanPoint m} (hx : x ≠ 0) :
    cliffordHeavisidePos x + cliffordHeavisideNeg x = 1 ∧
      cliffordHeavisidePos x * cliffordHeavisideNeg x = 0 ∧
      cliffordHeavisideNeg x * cliffordHeavisidePos x = 0 ∧
      cliffordHeavisidePos x * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      cliffordHeavisideNeg x * cliffordHeavisideNeg x = cliffordHeavisideNeg x :=
  cliffordHeaviside_relations hx

/-- **[BDeSS05, §2], p. 5**: `iω P^± = ±P^±` and hence `ix P^± = ±r P^±`. -/
theorem section_2_eigen {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVec (unitDirection x) * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      iVec (unitDirection x) * cliffordHeavisideNeg x = -cliffordHeavisideNeg x ∧
      iVec x * cliffordHeavisidePos x = (euclideanNorm x : ℂ) • cliffordHeavisidePos x ∧
      iVec x * cliffordHeavisideNeg x = -((euclideanNorm x : ℂ) • cliffordHeavisideNeg x) :=
  cliffordHeaviside_eigen hx

/-! ### §3: the general construction -/

/-- **[BDeSS05, Proposition (i)], p. 7**: if `W(r) = ∑ bⱼ rʲ` on `]−ρ, ρ[`, then in `B(0, ρ)`, `W(ix)`
is real-analytic in the variables `(x₁, …, x_m)`. -/
theorem proposition_i {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) :
    AnalyticOnNhd ℝ (fun x : EuclideanPoint m => (complexCliffordBasis m).equivFun (iVecSeries b x))
      {x : EuclideanPoint m | euclideanNorm x < ρ} :=
  analyticOnNhd_iVecSeries hW

/-- **[BDeSS05, Proposition (ii)], p. 7**: if `W(r) = ∑ bⱼ rʲ` on `]−ρ, ρ[`, then in `B(0, ρ)`,
`W(ix) P⁺ = P⁺ W(ix) = W(r) P⁺`. -/
theorem proposition_ii {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisidePos x = cliffordHeavisidePos x * iVecSeries b x ∧
      cliffordHeavisidePos x * iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x :=
  iVecSeries_mul_cliffordHeavisidePos hW hx hx0

/-- **[BDeSS05, Proposition (iii)], p. 7**: in `B(0, ρ)`, `W(ix) P⁻ = P⁻ W(ix) = W(−r) P⁻`. -/
theorem proposition_iii {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisideNeg x = cliffordHeavisideNeg x * iVecSeries b x ∧
      cliffordHeavisideNeg x * iVecSeries b x = W (-euclideanNorm x) • cliffordHeavisideNeg x :=
  iVecSeries_mul_cliffordHeavisideNeg hW hx hx0

/-- **[BDeSS05, Proposition (iv)], p. 7**: in `B(0, ρ)`, `W(ix) = W(r) P⁺ + W(−r) P⁻`. -/
theorem proposition_iv {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint m}
    (hx : euclideanNorm x < ρ) :
    iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x :=
  iVecSeries_eq_of_lt hW hx

/-- **[BDeSS05, §3.1], pp. 8–9**, Type 1:
`(p_n(ix), p_{n'}(ix)) = ∫_{ℝᵐ} p̄_n(ix) W(ix) p_{n'}(ix) dV(x) =
(A_m/2) ∫_{−∞}^{+∞} p̄_n(r) W(r) |r|^{m−1} p_{n'}(r) dr`. -/
theorem section_3_1 (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
        complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r : ℝ,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_aeval hm hW p q hint

/-- **[BDeSS05, §3.1], p. 9**: `p_n(ix)`, `p_{n'}(ix)` are orthogonal on `ℝᵐ` for `W(ix)` if and
only if `p_n(r)`, `p_{n'}(r)` are orthogonal on `]−∞, +∞[` for `W(r)|r|^{m−1}`. -/
theorem section_3_1_iff (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
        complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r : ℝ, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 :=
  complexCliffordIntegral_eq_zero_iff hm hW p q hint

/-- **[BDeSS05, §3.1], p. 9**: in the special case where the dimension `m` is odd, `p_n(ix)`,
`p_{n'}(ix)` are orthogonal on `ℝᵐ` for `W(ix)` if and only if `p_n(r)`, `p_{n'}(r)` are orthogonal
on `]−∞, +∞[` for `W(r)r^{m−1}`. -/
theorem section_3_1_odd (hm : Odd m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
        complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r : ℝ, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 :=
  complexCliffordIntegral_eq_zero_iff_of_odd hm hW p q hint

/-- **[BDeSS05, §3.2], p. 10**, Type 2:
`∫_{ℝᵐ} p̄_n(ix) W(ix) P⁺ p_{n'}(ix) dV(x) = (A_m/2) ∫₀^{+∞} p̄_n(r) W(r) r^{m−1} p_{n'}(r) dr`. -/
theorem section_3_2 (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
        complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisidePos x *
          aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r in Ioi (0 : ℝ),
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval hm hW p q

/-- **[BDeSS05, §3.2], p. 10**, with `W(ix) P⁻ = W(−r) P⁻`:
`(p_n(ix), p_{n'}(ix)) = (A_m/2)(−1)^{m−1} ∫_{−∞}^0 p̄_n(r) W(r) r^{m−1} p_{n'}(r) dr`. -/
theorem section_3_2_neg (hm : 0 < m) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
        complexCliffordConj m (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisideNeg x *
          aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2 * (-1) ^ (m - 1)) • ∫ r in Iic (0 : ℝ),
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisideNeg_mul_aeval hm hW p q

/-! ### §4: the generalized Clifford–Hermite polynomials -/

/-- **[BDeSS05, §4, (recK)], p. 11**: `K_{n+1}^{(γ)}(x) = x K_n^{(γ)}(x) − âₙ K_{n−1}^{(γ)}(x)`,
`n ≥ 1`. -/
theorem section_4_recK (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (n + 2) =
      X * generalizedHermite γ (n + 1) - C (generalizedHermiteCoeff γ (n + 1)) * generalizedHermite γ n :=
  generalizedHermite_add_two γ n

/-- **[BDeSS05, §4], p. 11**: `K_{2n}^{(γ)}(x) = (−1)ⁿ n! L_n^{(γ/2−1/2)}(x²)`. -/
theorem section_4_laguerre_even (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (2 * n) =
      C ((-1) ^ n * (n.factorial : ℝ)) * (generalizedLaguerre (γ / 2 - 1 / 2) n).comp (X ^ 2) :=
  generalizedHermite_two_mul γ n

/-- **[BDeSS05, §4], p. 11**: `K_{2n+1}^{(γ)}(x) = (−1)ⁿ n! x L_n^{(γ/2+1/2)}(x²)`. -/
theorem section_4_laguerre_odd (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (2 * n + 1) =
      C ((-1) ^ n * (n.factorial : ℝ)) * X * (generalizedLaguerre (γ / 2 + 1 / 2) n).comp (X ^ 2) :=
  generalizedHermite_two_mul_add_one γ n

/-- **[BDeSS05, §4, (expr_Lag)], p. 11**:
`L_n^{(α)}(x) = ∑_{k ≤ n} (−1)ᵏ C(n + α, n − k) xᵏ/k!`. -/
theorem section_4_expr_Lag (α : ℝ) (n : ℕ) :
    generalizedLaguerre α n = ∑ k ∈ range (n + 1),
      C ((-1) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / k.factorial) * X ^ k :=
  generalizedLaguerre_eq_sum_choose α n

/-- **[BDeSS05, §4], p. 11**: the generalized Hermite polynomials are orthogonal on
`]−∞, +∞[` for `|x|^γ e^{−x²}`, `γ > −1`. -/
theorem section_4_orthogonal_line {γ : ℝ} (hγ : -1 < γ) {s t : ℕ} (hst : s ≠ t) :
    ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ s).eval x *
      (generalizedHermite γ t).eval x = 0 :=
  integral_generalizedHermite_mul_generalizedHermite hγ hst

/-- **[BDeSS05, §4], p. 12**, the recurrence: `K_{−1}(ix) = 0`, `K_0(ix) = 1`,
`K_{n+1}(ix) = ix K_n(ix) − ãₙ K_{n−1}(ix)`. -/
theorem section_4_recurrence (x : EuclideanPoint m) :
    generalizedCliffordHermite m 0 x = 1 ∧ generalizedCliffordHermite m 1 x = iVec x ∧
      ∀ s : ℕ, generalizedCliffordHermite m (s + 2) x =
        iVec x * generalizedCliffordHermite m (s + 1) x -
          (generalizedHermiteCoeff ((m : ℝ) - 1) (s + 1) : ℂ) • generalizedCliffordHermite m s x :=
  generalizedCliffordHermite_recurrence x

/-- **[BDeSS05, §4], p. 12**: `K_{2n}(ix) = (−1)ⁿ n! L_n^{(m/2−1)}(|x|²)`. -/
theorem section_4_laguerre_even_clifford (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
      (((-1) ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval (euclideanNormSq x) : ℝ) :
        ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  generalizedCliffordHermite_two_mul s x

/-- **[BDeSS05, §4], p. 12**: `K_{2n+1}(ix) = (−1)ⁿ n! ix L_n^{(m/2)}(|x|²)`. -/
theorem section_4_laguerre_odd_clifford (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s + 1) x =
      (((-1) ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2) s).eval (euclideanNormSq x) : ℝ) :
        ℂ) • iVec x :=
  generalizedCliffordHermite_two_mul_add_one s x

/-- **[BDeSS05, §4], p. 12**, the explicit expression:
`K_{2n}(ix) = (−1)ⁿ n! ∑_{k ≤ n} (−1)ᵏ C(n + m/2 − 1, n − k) (ix)^{2k}/k!`. -/
theorem section_4_explicit_even (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
      (((-1) ^ s * s.factorial : ℝ) : ℂ) • ∑ k ∈ range (s + 1),
        (((-1) ^ k * Ring.choose ((s : ℝ) + ((m : ℝ) / 2 - 1)) (s - k) / k.factorial : ℝ) : ℂ) •
          iVec x ^ (2 * k) :=
  generalizedCliffordHermite_two_mul_eq_sum s x

/-- **[BDeSS05, §4], p. 12**, the explicit expression:
`K_{2n+1}(ix) = n! ∑_{k ≤ n} (−1)^{n+k} C(n + m/2, n − k) (ix)^{2k+1}/k!`. -/
theorem section_4_explicit_odd (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s + 1) x =
      ((s.factorial : ℝ) : ℂ) • ∑ k ∈ range (s + 1),
        (((-1) ^ (s + k) * Ring.choose ((s : ℝ) + (m : ℝ) / 2) (s - k) / k.factorial : ℝ) : ℂ) •
          iVec x ^ (2 * k + 1) :=
  generalizedCliffordHermite_two_mul_add_one_eq_sum s x

/-- **[BDeSS05, §4], pp. 12–13**, the first generalized Clifford–Hermite polynomials:
`K_0 = 1`, `K_1 = ix`, `K_2 = (ix)² − m/2`, `K_3 = (ix)³ − ((m + 2)/2) ix`,
`K_4 = (ix)⁴ − (m + 2)(ix)² + ((m + 2)/2)(m/2)`,
`K_5 = (ix)⁵ − (m + 4)(ix)³ + ((m + 4)/2)((m + 2)/2) ix`. -/
theorem section_4_first (x : EuclideanPoint m) :
    generalizedCliffordHermite m 0 x = 1 ∧
      generalizedCliffordHermite m 1 x = iVec x ∧
      generalizedCliffordHermite m 2 x =
        iVec x ^ 2 - ((m : ℂ) / 2) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordHermite m 3 x = iVec x ^ 3 - (((m : ℂ) + 2) / 2) • iVec x ∧
      generalizedCliffordHermite m 4 x = iVec x ^ 4 - ((m : ℂ) + 2) • iVec x ^ 2 +
        ((((m : ℂ) + 2) / 2) * ((m : ℂ) / 2)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      generalizedCliffordHermite m 5 x = iVec x ^ 5 - ((m : ℂ) + 4) • iVec x ^ 3 +
        ((((m : ℂ) + 4) / 2) * (((m : ℂ) + 2) / 2)) • iVec x :=
  generalizedCliffordHermite_first x

/-- **[BDeSS05, §4], p. 13**: `K_{2n}(ix)` is real-valued, while `K_{2n+1}(ix)` is complex
vector-valued. -/
theorem section_4_scalar_vector (s : ℕ) (x : EuclideanPoint m) :
    (∃ c : ℝ, generalizedCliffordHermite m (2 * s) x =
        (c : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) ∧
      ∃ c : ℝ, generalizedCliffordHermite m (2 * s + 1) x = (c : ℂ) • iVec x :=
  generalizedCliffordHermite_scalar_vector s x

/-- **[BDeSS05, §4], p. 13**: `H_{2n,m}(x) = 2ⁿ n! L_n^{(m/2−1)}(−x²/2)` and
`H_{2n+1,m}(x) = 2ⁿ n! x L_n^{(m/2)}(−x²/2)`, which corrects Cnops's thesis, p. 70, and [DSS92, p. 309]. -/
theorem section_4_radial (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * s) (CliffordPolynomial.ofClifford 1)) x =
        (2 ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval
          (euclideanNormSq x / 2)) • (1 : EuclideanCliffordAlgebra m) ∧
      cliffordPolynomialRealize m (cliffordHermite (2 * s + 1) (CliffordPolynomial.ofClifford 1)) x =
        (2 ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2) s).eval
          (euclideanNormSq x / 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermite_one_laguerre s x

/-- **[BDeSS05, §4], p. 13**: `H_{2n,m}(√2 x) = 2ⁿ n! L_n^{(m/2−1)}(|x|²)` and
`H_{2n+1,m}(√2 x) = 2ⁿ n! √2 x L_n^{(m/2)}(|x|²)`. -/
theorem section_4_radial_sqrt_two (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * s) (CliffordPolynomial.ofClifford 1))
        (Real.sqrt 2 • x) =
        (2 ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval
          (euclideanNormSq x)) • (1 : EuclideanCliffordAlgebra m) ∧
      cliffordPolynomialRealize m (cliffordHermite (2 * s + 1) (CliffordPolynomial.ofClifford 1))
        (Real.sqrt 2 • x) =
        (2 ^ s * s.factorial * Real.sqrt 2 * (generalizedLaguerre ((m : ℝ) / 2) s).eval
          (euclideanNormSq x)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermite_one_sqrt_two s x

/-- **[BDeSS05, §4], p. 13**, the relation between the generalized and the radial Clifford–Hermite
polynomials: `K_{2n}(ix) = (−1)ⁿ 2^{−n} H_{2n,m}(√2 x)`,
`K_{2n+1}(ix) = (−1)ⁿ i 2^{−(n+1/2)} H_{2n+1,m}(√2 x)`. -/
theorem section_4_relation (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
        (((-1) ^ s * (2 : ℝ) ^ (-(s : ℝ)) : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ]
          cliffordPolynomialRealize m (cliffordHermite (2 * s) (CliffordPolynomial.ofClifford 1))
            (Real.sqrt 2 • x)) ∧
      generalizedCliffordHermite m (2 * s + 1) x =
        ((((-1) ^ s * (2 : ℝ) ^ (-((s : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ]
          cliffordPolynomialRealize m (cliffordHermite (2 * s + 1) (CliffordPolynomial.ofClifford 1))
            (Real.sqrt 2 • x)) :=
  generalizedCliffordHermite_eq_cliffordHermite s x

/-- **[BDeSS05, §4], pp. 11–12**: the generalized Clifford–Hermite polynomials are orthogonal on
`ℝᵐ` for `W(ix) = exp(−|ix|²) = exp(−|x|²)`. -/
theorem section_4_orthogonal (hm : 0 < m) {s t : ℕ} (hst : s ≠ t) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (generalizedCliffordHermite m s x) *
        ((Real.exp (-euclideanNormSq x) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
          generalizedCliffordHermite m t x) = 0 :=
  integral_conj_generalizedCliffordHermite_mul hm hst

/-! ### §5: the Clifford–Laguerre polynomials -/

/-- **[BDeSS05, §5], p. 14**: `(ix)^α P⁺ = r^α P⁺`. -/
theorem section_5_power (α : ℝ) {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVecRPow α x * cliffordHeavisidePos x =
      ((euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x :=
  iVecRPow_mul_cliffordHeavisidePos α hx

/-- **[BDeSS05, §5], p. 14**: `W(ix) P⁺ = exp(−ix) (ix)^α P⁺ = exp(−r) r^α P⁺`. -/
theorem section_5_weight (α : ℝ) {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVecSeries (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial) x * iVecRPow α x * cliffordHeavisidePos x =
      ((Real.exp (-euclideanNorm x) * euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x :=
  iVecSeries_exp_mul_iVecRPow_mul_cliffordHeavisidePos α hx

/-- **[BDeSS05, §5], p. 14**, the orthogonality of the generalized Laguerre polynomials, `α > −m`:
`∫₀^∞ e^{−r} r^{α+m−1} L_n^{(α+m−1)}(r) L_{n'}^{(α+m−1)}(r) dr = Γ(α + m) C(n + α + m − 1, n) δ_{n,n'}`. -/
theorem section_5_orthogonal_line {α : ℝ} (hα : -(m : ℝ) < α) (n k : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + m - 1) * (generalizedLaguerre (α + m - 1) n).eval r *
        (generalizedLaguerre (α + m - 1) k).eval r =
      if n = k then Real.Gamma (α + m) * Ring.choose ((n : ℝ) + α + m - 1) n else 0 :=
  integral_laguerre_mul_laguerre_shifted hα n k

/-- **[BDeSS05, §5], p. 15**, the recurrence of the generalized Laguerre polynomials:
`n L_n^{(a)}(r) = (2n + a − 1 − r) L_{n−1}^{(a)}(r) − (n + a − 1) L_{n−2}^{(a)}(r)`, `a = α + m − 1`,
`n = p + 2`. -/
theorem section_5_recurrence_line (a : ℝ) (p : ℕ) :
    C ((p : ℝ) + 2) * generalizedLaguerre a (p + 2) =
      (C (2 * (p : ℝ) + 3 + a) - X) * generalizedLaguerre a (p + 1) -
        C ((p : ℝ) + 1 + a) * generalizedLaguerre a p :=
  generalizedLaguerre_recurrence a p

/-- **[BDeSS05, §5], p. 15**, the explicit form of the Clifford–Laguerre polynomials:
`L_n^{(α)}(ix) = ∑_{k ≤ n} (−1)ᵏ C(n + α + m − 1, n − k) (ix)ᵏ/k!`. -/
theorem section_5_explicit (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordLaguerre m α n x = ∑ k ∈ range (n + 1),
      (((-1) ^ k * Ring.choose ((n : ℝ) + α + m - 1) (n - k) / k.factorial : ℝ) : ℂ) • iVec x ^ k :=
  cliffordLaguerre_eq_sum α n x

/-- **[BDeSS05, §5], p. 15**, the recurrence:
`n L_n^{(α)}(ix) = (2n + α + m − 2 − ix) L_{n−1}^{(α)}(ix) − (n + α + m − 2) L_{n−2}^{(α)}(ix)`,
`n = p + 2`. -/
theorem section_5_recurrence (α : ℝ) (p : ℕ) (x : EuclideanPoint m) :
    (((p + 2 : ℕ) : ℝ) : ℂ) • cliffordLaguerre m α (p + 2) x =
      ((2 * ((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) • cliffordLaguerre m α (p + 1) x -
        iVec x * cliffordLaguerre m α (p + 1) x -
        ((((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) • cliffordLaguerre m α p x :=
  cliffordLaguerre_recurrence α p x

/-- **[BDeSS05, §5], p. 15**, the first Clifford–Laguerre polynomials. -/
theorem section_5_first (α : ℝ) (x : EuclideanPoint m) :
    cliffordLaguerre m α 0 x = 1 ∧
      cliffordLaguerre m α 1 x =
        -iVec x + ((α + m : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      cliffordLaguerre m α 2 x = (1 / 2 : ℂ) • iVec x ^ 2 - ((α + m + 1 : ℝ) : ℂ) • iVec x +
        ((1 / 2 * (α + m) * (α + m + 1) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ∧
      cliffordLaguerre m α 3 x = -((1 / 6 : ℂ) • iVec x ^ 3) +
        ((1 / 2 * (α + m + 2) : ℝ) : ℂ) • iVec x ^ 2 -
        ((1 / 2 * (α + m + 1) * (α + m + 2) : ℝ) : ℂ) • iVec x +
        ((1 / 6 * (α + m) * (α + m + 1) * (α + m + 2) : ℝ) : ℂ) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  cliffordLaguerre_first α x

/-- **[BDeSS05, §5], pp. 14–15**: the Clifford–Laguerre polynomials are orthogonal on `ℝᵐ` for
`exp(−ix) (ix)^α P⁺`, `α > −m`. -/
theorem section_5_orthogonal (hm : 0 < m) {α : ℝ} (hα : -(m : ℝ) < α) {n k : ℕ} (hnk : n ≠ k) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (cliffordLaguerre m α n x) *
        (iVecSeries (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial) x * iVecRPow α x *
          cliffordHeavisidePos x) * cliffordLaguerre m α k x) = 0 :=
  integral_conj_cliffordLaguerre_mul hm hα hnk

/-! ### §6: the half-range Clifford–Hermite polynomials -/

/-- **[BDeSS05, §6], p. 17**: `φ_1^γ(x) = x − Γ(γ/2 + 1)/Γ((γ + 1)/2)`, the starting value
`α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2)`. -/
theorem section_6_phi_1 {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 1 = X - C (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) :=
  halfRange_one hγ hmon hdeg horth

/-- **[BDeSS05, §6], p. 17**: `φ_2^γ(x) = x² − α₀/(2D) x + α₀²/(2D) − (1 + γ)/2`,
`D = (1 + γ)/2 − α₀²`. -/
theorem section_6_phi_2 {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 2 = X ^ 2 -
      C (Real.Gamma (γ / 2 + 1) / (2 * Real.Gamma ((γ + 1) / 2) *
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2))) * X +
      C (Real.Gamma (γ / 2 + 1) ^ 2 / (2 * Real.Gamma ((γ + 1) / 2) ^ 2 *
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2)) - (1 + γ) / 2) :=
  halfRange_two hγ hmon hdeg horth

/-- **[BDeSS05, §6, (rec_half)], pp. 16–17**, at `n = 1`: `φ_2 = (x − α₁) φ_1 − β₁ φ_0` with
`β₁ = (γ + 1)/2 − α₀²` and `α₁ = (α₀³ − (γ/2) α₀)/((1 + γ)/2 − α₀²)`. -/
theorem section_6_coefficients {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 2 = (X - C (((Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 3 -
          γ / 2 * (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2))) /
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2))) * φ 1 -
      C ((γ + 1) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2) * φ 0 :=
  halfRange_two_eq_recurrence hγ hmon hdeg horth

/-- **[BDeSS05, §6], p. 16**, after Ball (2003): for `γ > −1` there are monic polynomials `φ_n^γ` of
degree `n`, orthogonal on `[0, +∞[` for `x^γ exp(−x²)`. -/
theorem section_6_existence {γ : ℝ} (hγ : -1 < γ) :
    ∃ φ : ℕ → ℝ[X], (∀ n, (φ n).Monic) ∧ (∀ n, (φ n).natDegree = n) ∧
      ∀ n n', n ≠ n' →
        ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0 :=
  exists_halfRange hγ

/-- **[BDeSS05, §6, (rec_half), (rec1), (rec2)], p. 16**: the half-range generalized Hermite
polynomials satisfy `φ_{n+1}^γ(x) = (x − αₙ) φ_n^γ(x) − βₙ φ_{n−1}^γ(x)`, `φ_{−1} = 0`, `φ_0 = 1`,
with `β_n + β_{n−1} + α_{n−1}² = (2n − 1 + γ)/2`,
`αₙ α_{n−1} βₙ = ((n + γ/2)/2 − βₙ)² − γ²/16`, and starting values
`α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2)`, `β₀ = 0`. -/
theorem section_6_rec_half {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    ∃ α β : ℕ → ℝ, β 0 = 0 ∧ α 0 = Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) ∧
      φ 1 = (X - C (α 0)) * φ 0 ∧
      (∀ n, φ (n + 2) = (X - C (α (n + 1))) * φ (n + 1) - C (β (n + 1)) * φ n) ∧
      (∀ n : ℕ, 1 ≤ n → β n + β (n - 1) + α (n - 1) ^ 2 = (2 * (n : ℝ) - 1 + γ) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        α n * α (n - 1) * β n = (((n : ℝ) + γ / 2) / 2 - β n) ^ 2 - γ ^ 2 / 16 :=
  halfRange_rec_half hγ hmon hdeg horth

/-- **[BDeSS05, §6], p. 17**, as printed: `β₁ = (γ + 1)/2 − Γ(γ/2 + 1)/Γ((γ + 1)/2)`, without the
square; at `γ = 0` this value fails the paper's (rec1) at `n = 1`, `β₁ + β₀ + α₀² = (2 − 1 + γ)/2`,
`β₀ = 0`. -/
theorem section_6_beta_1_printed :
    ((0 : ℝ) + 1) / 2 - Real.Gamma ((0 : ℝ) / 2 + 1) / Real.Gamma (((0 : ℝ) + 1) / 2) + 0 +
        (Real.Gamma ((0 : ℝ) / 2 + 1) / Real.Gamma (((0 : ℝ) + 1) / 2)) ^ 2 ≠
      (2 * 1 - 1 + (0 : ℝ)) / 2 :=
  halfRange_beta_one_printed_ne

/-- **[BDeSS05, §6], p. 17**: `W(ix) = exp(−(ix)²) = exp(−|x|²)`. -/
theorem section_6_weight (x : EuclideanPoint m) :
    iVecSeries (fun j : ℕ => if Even j then (-1 : ℂ) ^ (j / 2) / (j / 2).factorial else 0) x =
      ((Real.exp (-euclideanNormSq x) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  iVecSeries_exp_neg_sq x

/-- **[BDeSS05, §6], p. 17**: polynomials orthogonal on `[0, +∞[` for `exp(−r²) r^{m−1}` yield, at
`ix`, polynomials orthogonal on `ℝᵐ` for `exp(−(ix)²) P⁺`. -/
theorem section_6_orthogonal (hm : 0 < m) {φ : ℕ → ℝ[X]}
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    {s t : ℕ} (hst : s ≠ t) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (aeval (iVec x) ((φ s).map (algebraMap ℝ ℂ))) *
        iVecSeries (fun j : ℕ => if Even j then (-1 : ℂ) ^ (j / 2) / (j / 2).factorial else 0) x *
          cliffordHeavisidePos x * aeval (iVec x) ((φ t).map (algebraMap ℝ ℂ))) = 0 :=
  integral_conj_halfRange_mul hm horth hst

/-- **[BDeSS05, §6], p. 18**: `φ_1(ix) = ix − Γ((m + 1)/2)/Γ(m/2)`. -/
theorem section_6_phi_1_clifford (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) =
      iVec x - ((Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) : ℝ) : ℂ) •
        (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  halfRange_one_iVec hm hmon hdeg horth x

/-- **[BDeSS05, §6], p. 18**: `φ_2(ix) = (ix)² − α̃₀/(2D̃) ix + α̃₀²/(2D̃) − m/2`,
`α̃₀ = Γ((m + 1)/2)/Γ(m/2)`, `D̃ = m/2 − α̃₀²`. -/
theorem section_6_phi_2_clifford (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 2).map (algebraMap ℝ ℂ)) =
      iVec x ^ 2 -
        ((Real.Gamma (((m : ℝ) + 1) / 2) / (2 * Real.Gamma ((m : ℝ) / 2) *
          ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2)) : ℝ) : ℂ) •
          iVec x +
        ((Real.Gamma (((m : ℝ) + 1) / 2) ^ 2 / (2 * Real.Gamma ((m : ℝ) / 2) ^ 2 *
          ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2)) -
          (m : ℝ) / 2 : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  halfRange_two_iVec hm hmon hdeg horth x

/-- **[BDeSS05, §6], p. 18**, at `n = 1`: `φ_2(ix) = (ix − α̃₁)φ_1(ix) − β̃₁φ_0(ix)` with
`β̃₁ = m/2 − α̃₀²` and `α̃₁ = (α̃₀³ − ((m − 1)/2)α̃₀)/(m/2 − α̃₀²)`, `α̃₀ = Γ((m + 1)/2)/Γ(m/2)`. -/
theorem section_6_coefficients_clifford (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 2).map (algebraMap ℝ ℂ)) =
      (iVec x - ((((Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 3 -
          ((m : ℝ) - 1) / 2 * (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2))) /
        ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2) : ℝ) : ℂ) •
          (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) * aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) -
        (((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2 : ℝ) : ℂ) •
          aeval (iVec x) ((φ 0).map (algebraMap ℝ ℂ)) :=
  halfRange_two_eq_recurrence_iVec hm hmon hdeg horth x

/-- **[BDeSS05, §6], p. 18**: the half-range Clifford–Hermite polynomials satisfy
`φ_{n+1}(ix) = (ix − α̃ₙ) φ_n(ix) − β̃ₙ φ_{n−1}(ix)`, `φ_{−1}(ix) = 0`, `φ_0(ix) = 1`, with
`β̃ₙ + β̃_{n−1} + α̃_{n−1}² = (2n + m − 2)/2`,
`α̃ₙ α̃_{n−1} β̃ₙ = ((n + (m − 1)/2)/2 − β̃ₙ)² − (m − 1)²/16`, `α̃₀ = Γ((m + 1)/2)/Γ(m/2)`, `β̃₀ = 0`. -/
theorem section_6_recurrence_clifford (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    ∃ α β : ℕ → ℝ, β 0 = 0 ∧
      α 0 = Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) ∧
      (∀ x : EuclideanPoint m, aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) =
        (iVec x - ((α 0 : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
          aeval (iVec x) ((φ 0).map (algebraMap ℝ ℂ))) ∧
      (∀ (n : ℕ) (x : EuclideanPoint m), aeval (iVec x) ((φ (n + 2)).map (algebraMap ℝ ℂ)) =
        (iVec x - ((α (n + 1) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
            aeval (iVec x) ((φ (n + 1)).map (algebraMap ℝ ℂ)) -
          ((β (n + 1) : ℝ) : ℂ) • aeval (iVec x) ((φ n).map (algebraMap ℝ ℂ))) ∧
      (∀ n : ℕ, 1 ≤ n → β n + β (n - 1) + α (n - 1) ^ 2 = (2 * (n : ℝ) + m - 2) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        α n * α (n - 1) * β n = (((n : ℝ) + ((m : ℝ) - 1) / 2) / 2 - β n) ^ 2 - ((m : ℝ) - 1) ^ 2 / 16 :=
  halfRange_recurrence_iVec hm hmon hdeg horth

end CliffordAnalysis.BDeSS05
