/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicBiharmonic
public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicEstimate
public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicMonogenic
public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicPolynomial

/-!
# [MPS09]: A Cauchy–Kowalevski theorem for inframonogenic functions

H. R. Malonek, D. Peña Peña and F. Sommen, "A Cauchy–Kowalevski theorem for inframonogenic
functions," arXiv:0911.0716v1, 2009, 7 pp. (marked "accepted for publication in Mathematical
Journal of Okayama University"; no journal version found; read in the arXiv version, whose page
numbers are used).

The paper's claim-making statements, stated as the paper states them, each proved by one
declaration of the library. The setting is the library's CK model: `ℝ^{m+1} = ℝ × ℝᵐ` with points
`(x₀, x)`, `Cl_{0,m}`-valued functions, the generalized Cauchy–Riemann operator
`∂ = ∂₀ + ∂ₓ` (`smoothCKDirac`), `F∂ = ∂₀F + F∂ₓ` (`smoothCKRightDirac`), `∂ₓ` and `·∂ₓ` on `ℝᵐ`
(`smoothDirac`, `smoothRightDirac`), `∂ₓⁱA∂ₓʲ = smoothDiracSandwich i j A`; "inframonogenic in `U`"
is `CKInframonogenicOn F U` (`C²` with `∂(F∂) = 0`); "analytic in `Ω`" is mathlib's
`AnalyticOnNhd ℝ` of the coordinates; the coefficients (4) are `inframonogenicCKCoeff A₀ A₁ n`, the
series (5) is `inframonogenicCK A₀ A₁`; "`x₀`-normal open neighbourhood" is `IsX0NormalNhd`;
`|·|` is the sup norm of the coordinates (`euclideanCliffordCoordinateEquiv`).

Where the formal statement departs from the paper:

* `∂F∂` is read as `∂(F∂)`; Theorem 1's `Ω` need not be connected;
* the displays of p. 3 are stated for `Aₙ` smooth on an open `Ω` (the paper's `Aₙ` are analytic),
  the second one for finite sums `∑_{n ≤ N} x₀ⁿAₙ`, `Aₙ = 0` for `n > N`; "`F` is inframonogenic iff
  the recurrence holds" is stated as its two directions: the time-Taylor coefficients
  `φₙ = ∂₀ⁿF|_{x₀=0} = n!Aₙ` of a smooth inframonogenic `F` satisfy the recurrence in the form
  `φₙ₊₂ = −(∂ₓφₙ₊₁ + φₙ₊₁∂ₓ) − ∂ₓφₙ∂ₓ`, and a finite sum whose coefficients satisfy it is
  inframonogenic; the infinite series is Theorem 1;
* (4) is stated as: every solution of the recurrence smooth on `Ω` with the data `A₀`, `A₁` is
  given by (4) on `Ω`, and the coefficients (4) satisfy the recurrence;
* the estimates of pp. 3–4 use the sup norm of the coordinates; "converges normally in `Ω̃`" is
  stated as a summable bound for the terms on `[−ρ, ρ] × B(y, R(y))`, `ρ < R(y)` (on the whole slab
  `|x₀| < R(y)` the bound `M(n + R − 1)/Rⁿ |x₀|ⁿ` is not summable uniformly);
* Theorem 1 is stated with the series (3) converging absolutely on the neighbourhood, and the
  function smooth there; the neighbourhood is not claimed to be the `Ω̃` of the convergence
  argument (the proof is not the paper's: the Cauchy problem is solved by Cauchy–Kowalevski and the
  series identified with the solution's Taylor series in `x₀`);
* the left (right) monogenic extension of p. 4 is stated as: `CK[A₀, −∂ₓA₀]` (`CK[A₀, −A₀∂ₓ]`)
  is, on an `x₀`-normal neighbourhood, the sum of `∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀` (`∑ₙ (−x₀)ⁿ/n! A₀∂ₓⁿ`),
  smooth, left (right) monogenic, and `A₀` on `Ω`; monogenic functions are smooth by definition;
* in the polynomial part, `P(k)` is `homogeneousCliffordSubmodule m k` realized by
  `cliffordPolynomialRealize`, a homogeneous polynomial of degree `k` in `ℝ^{m+1}` is `ckRealize m R`
  with `R ∈ homogeneousCKSubmodule m k`, `I(k)` is `ckInframonogenicHomogeneous m k`; the paper's
  `P(k − 1)` for `k = 0`, `{0}`, is the hypothesis `k = 0 → Q = 0`, or `homogeneousCliffordPred m k`;
  `⟨x, u⟩ = x ⬝ᵥ u`, `u` in Clifford products is `CliffordAlgebra.ι _ u`, and the two displays of
  p. 5 are stated for any Clifford number in place of `e_A`; "it suffices to calculate" is stated as
  the spanning of `P(k)` by the plane waves `⟨x, u⟩ᵏe_A` and `CK[Pₖ, Pₖ₋₁]` lying in the span of
  the `CK[⟨x, u⟩ᵏe_A, 0]`, `CK[0, ⟨x, u⟩ᵏ⁻¹e_A]`;
* not restated: the recollections of §1 (the Clifford algebra, conjugation, norm, `Δ = ∂∂̄`, in
  the library's `Smooth/` and `CKSmooth/` files).

This file is [MPS09]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis.MPS09

open CliffordAnalysis ClassicalAnalysis

open scoped ContDiff Nat

variable {m : ℕ}

/-! ### §1 -/

/-- **[MPS09, p. 2]**: monogenic functions (null-solutions of `∂`) are inframonogenic. -/
theorem page_2_monogenic {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (hF : SmoothCKMonogenicOnNhd F U) :
    CKInframonogenicOn F U :=
  hF.ckInframonogenicOn hU

/-- **[MPS09, p. 2]**: every inframonogenic function `F ∈ C⁴(U)` satisfies the biharmonic
equation `Δ²F = 0` in `U`, `Δ = ∂∂̄`. -/
theorem page_2_biharmonic {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 (ckCoordinates F) U)
    (hF : CKInframonogenicOn F U) : ∀ p ∈ U, smoothCKLaplacian (smoothCKLaplacian F) p = 0 :=
  hF.biharmonic hU h4

/-! ### §2 -/

/-- **[MPS09, p. 3, first display]**:
`∂(x₀ⁿAₙ)∂ = n(n − 1)x₀ⁿ⁻²Aₙ + n x₀ⁿ⁻¹(∂ₓAₙ + Aₙ∂ₓ) + x₀ⁿ ∂ₓAₙ∂ₓ`. -/
theorem page_3_display_1 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A : EuclideanPoint m → EuclideanCliffordAlgebra m} (hA : CliffordSmoothOn A Ω) (k : ℕ)
    {p : ℝ × EuclideanPoint m} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => q.1 ^ k • A q.2) p =
      (((k * (k - 1) : ℕ) : ℝ) * p.1 ^ (k - 2)) • A p.2 +
        ((k : ℝ) * p.1 ^ (k - 1)) • (smoothDirac A p.2 + smoothRightDirac A p.2) +
          p.1 ^ k • smoothDirac (smoothRightDirac A) p.2 :=
  smoothCKDirac_smoothCKRightDirac_pow_smul hΩ hA k hp

/-- **[MPS09, p. 3, second display]**:
`∂F∂ = ∑ₙ x₀ⁿ((n + 2)(n + 1)Aₙ₊₂ + (n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)` for `F = ∑ₙ x₀ⁿAₙ`. -/
theorem page_3_display_2 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m} (hA : ∀ k, CliffordSmoothOn (A k) Ω)
    (N : ℕ) (hN : ∀ k, N < k → A k = 0) {p : ℝ × EuclideanPoint m} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => ∑ k ∈ Finset.range (N + 1), q.1 ^ k • A k q.2) p =
      ∑ k ∈ Finset.range (N + 1), p.1 ^ k • ((((k + 2) * (k + 1) : ℕ) : ℝ) • A (k + 2) p.2 +
        ((k + 1 : ℕ) : ℝ) • (smoothDirac (A (k + 1)) p.2 + smoothRightDirac (A (k + 1)) p.2) +
          smoothDirac (smoothRightDirac (A k)) p.2) :=
  smoothCKDirac_smoothCKRightDirac_sum_pow_smul hΩ hA N hN hp

/-- **[MPS09, p. 3]**, "`F` is inframonogenic only if": the time-Taylor coefficients
`φₙ = ∂₀ⁿF|_{x₀=0}` of a smooth inframonogenic `F` satisfy `φₙ₊₂ = −(∂ₓφₙ₊₁ + φₙ₊₁∂ₓ) − ∂ₓφₙ∂ₓ`
(the paper's recurrence for `Aₙ = φₙ/n!`), read in coordinates. -/
theorem page_3_recurrence_of_inframonogenic {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ (ckCoordinates F) U)
    (hF : CKInframonogenicOn F U) (k : ℕ) {x : EuclideanPoint m} (hx : ((0 : ℝ), x) ∈ U) :
    ckTimeZeroSlice ((directionalDeriv ((1 : ℝ), (0 : EuclideanPoint m)))^[k + 2]
        (ckCoordinates F)) x =
      -(smoothDirac (ckTimeZeroSlice ((directionalDeriv ((1 : ℝ), (0 : EuclideanPoint m)))^[k + 1]
          (ckCoordinates F))) x +
        smoothRightDirac (ckTimeZeroSlice ((directionalDeriv ((1 : ℝ), (0 : EuclideanPoint m)))^[k + 1]
          (ckCoordinates F))) x) -
        smoothDirac (smoothRightDirac (ckTimeZeroSlice
          ((directionalDeriv ((1 : ℝ), (0 : EuclideanPoint m)))^[k] (ckCoordinates F)))) x :=
  iterate_time_slice_recurrence hU hs ((ckInframonogenicOn_iff hU hs).1 hF) k hx

/-- **[MPS09, p. 3]**, "`F` is inframonogenic if": a finite sum `∑_{n ≤ N} x₀ⁿAₙ` whose
coefficients satisfy `Aₙ₊₂ = −1/((n + 2)(n + 1)) ((n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)` is
inframonogenic. -/
theorem page_3_inframonogenic_of_recurrence {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m} (hA : ∀ k, CliffordSmoothOn (A k) Ω)
    (N : ℕ) (hN : ∀ k, N < k → A k = 0)
    (hrec : ∀ k, ∀ x ∈ Ω, A (k + 2) x =
      -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) • (((k : ℝ) + 1) •
        (smoothDirac (A (k + 1)) x + smoothRightDirac (A (k + 1)) x) +
          smoothDirac (smoothRightDirac (A k)) x)) :
    CKInframonogenicOn (fun q => ∑ k ∈ Finset.range (N + 1), q.1 ^ k • A k q.2)
      {q : ℝ × EuclideanPoint m | q.2 ∈ Ω} :=
  ckInframonogenicOn_sum_pow_smul_of_recurrence hΩ hA N hN hrec

/-- **[MPS09, p. 3, (4)]**: the solution of the recurrence with the data `A₀`, `A₁` is
`Aₙ = (−1)ⁿ⁺¹/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1}A₀∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1}A₁∂ₓ^j)`. -/
theorem equation_4 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) {A : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA : ∀ k, CliffordSmoothOn (A k) Ω) (h₀ : EqOn (A 0) A₀ Ω) (h₁ : EqOn (A 1) A₁ Ω)
    (hrec : ∀ k, ∀ x ∈ Ω, A (k + 2) x =
      -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) • (((k : ℝ) + 1) •
        (smoothDirac (A (k + 1)) x + smoothRightDirac (A (k + 1)) x) +
          smoothDirac (smoothRightDirac (A k)) x)) (k : ℕ) :
    EqOn (A k) (inframonogenicCKCoeff A₀ A₁ k) Ω :=
  eqOn_inframonogenicCKCoeff_of_recurrence hΩ hA₀ hA₁ hA h₀ h₁ hrec k

/-- **[MPS09, p. 3, (4)]**: the coefficients (4) satisfy the recurrence, in the form `n!Aₙ`. -/
theorem equation_4_recurrence {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) (k : ℕ) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ((k + 2)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 2) x =
      -(smoothDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x +
        smoothRightDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x) -
        smoothDirac (smoothRightDirac fun y => (k ! : ℝ) • inframonogenicCKCoeff A₀ A₁ k y) x :=
  factorial_smul_inframonogenicCKCoeff_recurrence hΩ hA₀ hA₁ k hx

/-- **[MPS09, p. 3]**: for `A₀`, `A₁` analytic in `Ω` and `y ∈ Ω` there are a ball
`B(y, R(y)) ⊆ Ω` and `M(y)` with `|∂ₓⁿ⁻ʲAₛ(x)∂ₓʲ| ≤ M(y) n!/R(y)ⁿ` on it, `j ≤ n`, `s = 0, 1`. -/
theorem page_3_estimate {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) {y : EuclideanPoint m} (hy : y ∈ Ω) :
    ∃ R > 0, ∃ M ≥ (0 : ℝ), Metric.ball y R ⊆ Ω ∧ ∀ x ∈ Metric.ball y R, ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k :=
  exists_ball_norm_smoothDiracSandwich_le hΩ hA₀ hA₁ hy

/-- **[MPS09, p. 4]**: "it follows that" `|Aₙ(x)| ≤ M(n + R − 1)/Rⁿ`, `n ≥ 2`. -/
theorem page_4_estimate {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m} {R M : ℝ}
    (hR : 0 < R) {x : EuclideanPoint m}
    (h : ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k) {k : ℕ} (hk : 2 ≤ k) :
    ‖euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤
      M * (k + R - 1) / R ^ k :=
  norm_inframonogenicCKCoeff_le hR h hk

/-- **[MPS09, p. 4]**: "therefore the series (3) converges normally", on `[−ρ, ρ] × B`,
`ρ < R`, where the estimates hold. -/
theorem page_4_normal_convergence {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {R M ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hρR : ρ < R) {B : Set (EuclideanPoint m)}
    (h : ∀ x ∈ B, ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, 2 ≤ k → ∀ x ∈ B, ∀ t : ℝ, |t| ≤ ρ →
      ‖t ^ k • euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤ u k :=
  exists_summable_bound_inframonogenicCKCoeff hR hρ hρR h

/-- **[MPS09, p. 4]**: `Ω̃ = ⋃_{y ∈ Ω} (−R(y), R(y)) × B(y, R(y))` is an `x₀`-normal open
neighbourhood of `Ω` in `ℝ^{m+1}`. -/
theorem page_4_x0_normal {Ω : Set (EuclideanPoint m)} {R : EuclideanPoint m → ℝ}
    (hR : ∀ y ∈ Ω, 0 < R y) (hRΩ : ∀ y ∈ Ω, Metric.ball y (R y) ⊆ Ω) :
    IsX0NormalNhd Ω (⋃ y ∈ Ω, Metric.ball ((0 : ℝ), y) (R y)) :=
  isX0NormalNhd_iUnion_ball hR hRΩ

/-- **[MPS09, Theorem 1, p. 4]**: for `A₀`, `A₁` analytic in `Ω`, `CK[A₀, A₁]` given by (5) is
inframonogenic in an `x₀`-normal open neighbourhood of `Ω` in `ℝ^{m+1}` and satisfies (1)–(2);
the series converges absolutely there. -/
theorem theorem_1 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧ CKInframonogenicOn (inframonogenicCK A₀ A₁) U ∧
      ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ A₁)) U ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ A₁ ((0 : ℝ), x) = A₀ x) ∧
      (∀ x ∈ Ω, smoothCKTimeDerivative (inframonogenicCK A₀ A₁) ((0 : ℝ), x) = A₁ x) ∧
      ∀ p ∈ U, HasSum (fun k => p.1 ^ k •
          euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k p.2))
          (euclideanCliffordCoordinateEquiv m (inframonogenicCK A₀ A₁ p)) ∧
        Summable fun k => ‖p.1 ^ k •
          euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k p.2)‖ :=
  inframonogenicCK_theorem hΩ hA₀ hA₁

/-- **[MPS09, p. 4]**: `CK[A₀, −∂ₓA₀] = ∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀`, the left monogenic extension of
`A₀`. -/
theorem page_4_left_monogenic {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧
      SmoothCKMonogenicOnNhd (inframonogenicCK A₀ fun x => -smoothDirac A₀ x) U ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ (fun x => -smoothDirac A₀ x) ((0 : ℝ), x) = A₀ x) ∧
      ∀ p ∈ U, HasSum (fun k => ((-p.1) ^ k / k !) •
          euclideanCliffordCoordinateEquiv m ((smoothDirac^[k] A₀) p.2))
        (euclideanCliffordCoordinateEquiv m (inframonogenicCK A₀ (fun x => -smoothDirac A₀ x) p)) :=
  inframonogenicCK_neg_smoothDirac hΩ hA₀

/-- **[MPS09, p. 4]**: `CK[A₀, −A₀∂ₓ] = ∑ₙ (−x₀)ⁿ/n! A₀∂ₓⁿ`, the right monogenic extension of
`A₀`. -/
theorem page_4_right_monogenic {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧
      ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ fun x => -smoothRightDirac A₀ x)) U ∧
      (∀ p ∈ U, smoothCKRightDirac (inframonogenicCK A₀ fun x => -smoothRightDirac A₀ x) p = 0) ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ (fun x => -smoothRightDirac A₀ x) ((0 : ℝ), x) = A₀ x) ∧
      ∀ p ∈ U, HasSum (fun k => ((-p.1) ^ k / k !) •
          euclideanCliffordCoordinateEquiv m ((smoothRightDirac^[k] A₀) p.2))
        (euclideanCliffordCoordinateEquiv m
          (inframonogenicCK A₀ (fun x => -smoothRightDirac A₀ x) p)) :=
  inframonogenicCK_neg_smoothRightDirac hΩ hA₀

/-! ### Homogeneous polynomials, pp. 4–5 -/

local notation "ℜ" => cliffordPolynomialRealize m

/-- **[MPS09, p. 4]**: for `Pₖ ∈ P(k)`, `Pₖ₋₁ ∈ P(k − 1)`,
`CK[Pₖ, Pₖ₋₁] = Pₖ + x₀Pₖ₋₁ − ∑_{n=2}^{k} (−x₀)ⁿ/n! (…)`, "since the other terms in the series (5)
vanish". -/
theorem page_4_polynomial {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hQ : Q ∈ homogeneousCliffordSubmodule m (k - 1))
    (t : ℝ) (x : EuclideanPoint m) :
    inframonogenicCK (ℜ P) (ℜ Q) (t, x) = ℜ P x + t • ℜ Q x -
      ∑ n ∈ Finset.Icc 2 k, ((-t) ^ n / (n ! : ℝ)) •
        (∑ j ∈ Finset.range (n - 1), smoothDiracSandwich (n - j - 1) (j + 1) (ℜ P) x +
          ∑ j ∈ Finset.range n, smoothDiracSandwich (n - j - 1) j (ℜ Q) x) :=
  inframonogenicCK_realize_eq hP hQ t x

/-- **[MPS09, p. 4]**: `CK[Pₖ, Pₖ₋₁]` is a homogeneous inframonogenic polynomial of degree `k` in
`ℝ^{m+1}`. -/
theorem page_4_polynomial_homogeneous {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hQ : Q ∈ homogeneousCliffordSubmodule m (k - 1))
    (hk0 : k = 0 → Q = 0) :
    (∃ R ∈ homogeneousCKSubmodule m k, ckRealize m R = inframonogenicCK (ℜ P) (ℜ Q)) ∧
      CKInframonogenicOn (inframonogenicCK (ℜ P) (ℜ Q)) univ :=
  inframonogenicCK_realize_mem_homogeneous hP hQ hk0

/-- **[MPS09, pp. 4–5]**, "Conversely": for `Pₖ` a homogeneous inframonogenic polynomial of degree
`k` in `ℝ^{m+1}`, `Pₖ|_{x₀=0} ∈ P(k)`, `∂₀Pₖ|_{x₀=0} ∈ P(k − 1)` and
`CK[Pₖ|_{x₀=0}, ∂₀Pₖ|_{x₀=0}] = Pₖ`. -/
theorem page_5_conversely {k : ℕ} {R : CKPolynomial m} (hR : R ∈ homogeneousCKSubmodule m k)
    (hi : CKInframonogenicOn (ckRealize m R) univ) :
    (∃ P ∈ homogeneousCliffordSubmodule m k, ℜ P = fun x => ckRealize m R ((0 : ℝ), x)) ∧
      (∃ Q ∈ homogeneousCliffordSubmodule m (k - 1), (k = 0 → Q = 0) ∧
        ℜ Q = fun x => smoothCKTimeDerivative (ckRealize m R) ((0 : ℝ), x)) ∧
      inframonogenicCK (fun x => ckRealize m R ((0 : ℝ), x))
        (fun x => smoothCKTimeDerivative (ckRealize m R) ((0 : ℝ), x)) = ckRealize m R :=
  inframonogenicCK_zero_fst_of_mem_homogeneous hR hi

/-- **[MPS09, p. 5]**: `CK[·, ·]` establishes a bijection between `P(k) × P(k − 1)` and `I(k)`. -/
theorem page_5_bijection (k : ℕ) : Function.Bijective (inframonogenicCKHomogeneous m k) :=
  inframonogenicCKHomogeneous_bijective k

/-- **[MPS09, p. 5]**: `Pₖ(x) = Pₖ(∂ᵤ) ⟨x, u⟩ᵏ/k!`. -/
theorem page_5_differential_operator {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (x u : EuclideanPoint m) :
    cliffordPolynomialDiffOp P
        (fun v => ((x ⬝ᵥ v) ^ k / (k ! : ℝ)) • (1 : EuclideanCliffordAlgebra m)) u = ℜ P x :=
  cliffordPolynomialDiffOp_dotProduct_pow hP x u

/-- **[MPS09, p. 5]**, "it suffices to calculate": the plane waves `⟨x, u⟩ᵏe_A` span `P(k)`. -/
theorem page_5_span (k : ℕ) (P : CliffordPolynomial m) :
    P ∈ homogeneousCliffordSubmodule m k ↔ P ∈ Submodule.span ℝ
      (Set.range fun uA : EuclideanPoint m × Finset (Fin m) =>
        planeWavePolynomial uA.1 k (euclideanCliffordBasis m uA.2)) :=
  mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave k P

/-- **[MPS09, p. 5]**, "it suffices to calculate": `CK[Pₖ, Pₖ₋₁]` is a real combination of the
`CK[⟨x, u⟩ᵏe_A, 0]` and `CK[0, ⟨x, u⟩ᵏ⁻¹e_A]`. -/
theorem page_5_suffices {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hQ : Q ∈ homogeneousCliffordSubmodule m (k - 1)) :
    inframonogenicCK (ℜ P) (ℜ Q) ∈ Submodule.span ℝ
      (Set.range (fun uA : EuclideanPoint m × Finset (Fin m) =>
          inframonogenicCK (fun x => (x ⬝ᵥ uA.1) ^ k • euclideanCliffordBasis m uA.2) 0) ∪
        Set.range (fun uA : EuclideanPoint m × Finset (Fin m) =>
          inframonogenicCK 0
            (fun x => (x ⬝ᵥ uA.1) ^ (k - 1) • euclideanCliffordBasis m uA.2))) :=
  inframonogenicCK_realize_mem_span_planeWave hP hQ

/-- **[MPS09, p. 5, first display]**: `CK[⟨x, u⟩ᵏe_A, 0]`, for any Clifford number in place of
`e_A`. -/
theorem page_5_display_1 (u : EuclideanPoint m) (k : ℕ) (a : EuclideanCliffordAlgebra m) (t : ℝ)
    (x : EuclideanPoint m) :
    inframonogenicCK (fun y => (y ⬝ᵥ u) ^ k • a) 0 (t, x) = (x ⬝ᵥ u) ^ k • a -
      ∑ n ∈ Finset.Icc 2 k, ((k.choose n : ℝ) * (-t) ^ n * (x ⬝ᵥ u) ^ (k - n)) •
        ∑ j ∈ Finset.range (n - 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (n - j - 1) *
          a * CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (j + 1) :=
  inframonogenicCK_planeWave_zero u k a t x

/-- **[MPS09, p. 5, second display]**: `CK[0, ⟨x, u⟩ᵏ⁻¹e_A]`, `k ≥ 1`, for any Clifford number in
place of `e_A`. -/
theorem page_5_display_2 (u : EuclideanPoint m) {k : ℕ} (hk : 1 ≤ k)
    (a : EuclideanCliffordAlgebra m) (t : ℝ) (x : EuclideanPoint m) :
    inframonogenicCK 0 (fun y => (y ⬝ᵥ u) ^ (k - 1) • a) (t, x) = t • (x ⬝ᵥ u) ^ (k - 1) • a -
      (1 / (k : ℝ)) • ∑ n ∈ Finset.Icc 2 k, ((k.choose n : ℝ) * (-t) ^ n * (x ⬝ᵥ u) ^ (k - n)) •
        ∑ j ∈ Finset.range n, CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (n - j - 1) * a *
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ j :=
  inframonogenicCK_zero_planeWave u hk a t x

end CliffordAnalysis.MPS09
