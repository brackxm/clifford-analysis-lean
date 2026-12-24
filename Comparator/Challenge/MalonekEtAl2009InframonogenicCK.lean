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
# The comparator challenge: [MPS09]

Generated from `CliffordAnalysis/Literature/MalonekEtAl2009InframonogenicCK.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set

open CliffordAnalysis ClassicalAnalysis

open scoped ContDiff Nat

namespace CliffordAnalysis.Comparator.MPS09

open CliffordAnalysis ClassicalAnalysis

open scoped ContDiff Nat

variable {m : ℕ}

/-! ### §1 -/

/-- **[MPS09, p. 2]**: monogenic functions (null-solutions of `∂`) are inframonogenic. -/
theorem page_2_monogenic {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (hF : SmoothCKMonogenicOnNhd F U) :
    CKInframonogenicOn F U := sorry

/-- **[MPS09, p. 2]**: every inframonogenic function `F ∈ C⁴(U)` satisfies the biharmonic
equation `Δ²F = 0` in `U`, `Δ = ∂∂̄`. -/
theorem page_2_biharmonic {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 (ckCoordinates F) U)
    (hF : CKInframonogenicOn F U) : ∀ p ∈ U, smoothCKLaplacian (smoothCKLaplacian F) p = 0 := sorry

/-! ### §2 -/

/-- **[MPS09, p. 3, first display]**:
`∂(x₀ⁿAₙ)∂ = n(n − 1)x₀ⁿ⁻²Aₙ + n x₀ⁿ⁻¹(∂ₓAₙ + Aₙ∂ₓ) + x₀ⁿ ∂ₓAₙ∂ₓ`. -/
theorem page_3_display_1 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A : EuclideanPoint m → EuclideanCliffordAlgebra m} (hA : CliffordSmoothOn A Ω) (k : ℕ)
    {p : ℝ × EuclideanPoint m} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => q.1 ^ k • A q.2) p =
      (((k * (k - 1) : ℕ) : ℝ) * p.1 ^ (k - 2)) • A p.2 +
        ((k : ℝ) * p.1 ^ (k - 1)) • (smoothDirac A p.2 + smoothRightDirac A p.2) +
          p.1 ^ k • smoothDirac (smoothRightDirac A) p.2 := sorry

/-- **[MPS09, p. 3, second display]**:
`∂F∂ = ∑ₙ x₀ⁿ((n + 2)(n + 1)Aₙ₊₂ + (n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)` for `F = ∑ₙ x₀ⁿAₙ`. -/
theorem page_3_display_2 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m} (hA : ∀ k, CliffordSmoothOn (A k) Ω)
    (N : ℕ) (hN : ∀ k, N < k → A k = 0) {p : ℝ × EuclideanPoint m} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => ∑ k ∈ Finset.range (N + 1), q.1 ^ k • A k q.2) p =
      ∑ k ∈ Finset.range (N + 1), p.1 ^ k • ((((k + 2) * (k + 1) : ℕ) : ℝ) • A (k + 2) p.2 +
        ((k + 1 : ℕ) : ℝ) • (smoothDirac (A (k + 1)) p.2 + smoothRightDirac (A (k + 1)) p.2) +
          smoothDirac (smoothRightDirac (A k)) p.2) := sorry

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
          ((directionalDeriv ((1 : ℝ), (0 : EuclideanPoint m)))^[k] (ckCoordinates F)))) x := sorry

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
      {q : ℝ × EuclideanPoint m | q.2 ∈ Ω} := sorry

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
    EqOn (A k) (inframonogenicCKCoeff A₀ A₁ k) Ω := sorry

/-- **[MPS09, p. 3, (4)]**: the coefficients (4) satisfy the recurrence, in the form `n!Aₙ`. -/
theorem equation_4_recurrence {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) (k : ℕ) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ((k + 2)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 2) x =
      -(smoothDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x +
        smoothRightDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x) -
        smoothDirac (smoothRightDirac fun y => (k ! : ℝ) • inframonogenicCKCoeff A₀ A₁ k y) x := sorry

/-- **[MPS09, p. 3]**: for `A₀`, `A₁` analytic in `Ω` and `y ∈ Ω` there are a ball
`B(y, R(y)) ⊆ Ω` and `M(y)` with `|∂ₓⁿ⁻ʲAₛ(x)∂ₓʲ| ≤ M(y) n!/R(y)ⁿ` on it, `j ≤ n`, `s = 0, 1`. -/
theorem page_3_estimate {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) {y : EuclideanPoint m} (hy : y ∈ Ω) :
    ∃ R > 0, ∃ M ≥ (0 : ℝ), Metric.ball y R ⊆ Ω ∧ ∀ x ∈ Metric.ball y R, ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k := sorry

/-- **[MPS09, p. 4]**: "it follows that" `|Aₙ(x)| ≤ M(n + R − 1)/Rⁿ`, `n ≥ 2`. -/
theorem page_4_estimate {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m} {R M : ℝ}
    (hR : 0 < R) {x : EuclideanPoint m}
    (h : ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k) {k : ℕ} (hk : 2 ≤ k) :
    ‖euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤
      M * (k + R - 1) / R ^ k := sorry

/-- **[MPS09, p. 4]**: "therefore the series (3) converges normally", on `[−ρ, ρ] × B`,
`ρ < R`, where the estimates hold. -/
theorem page_4_normal_convergence {A₀ A₁ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {R M ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hρR : ρ < R) {B : Set (EuclideanPoint m)}
    (h : ∀ x ∈ B, ∀ k j, j ≤ k →
      ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖euclideanCliffordCoordinateEquiv m (smoothDiracSandwich (k - j) j A₁ x)‖ ≤
          M * k ! / R ^ k) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, 2 ≤ k → ∀ x ∈ B, ∀ t : ℝ, |t| ≤ ρ →
      ‖t ^ k • euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤ u k := sorry

/-- **[MPS09, p. 4]**: `Ω̃ = ⋃_{y ∈ Ω} (−R(y), R(y)) × B(y, R(y))` is an `x₀`-normal open
neighbourhood of `Ω` in `ℝ^{m+1}`. -/
theorem page_4_x0_normal {Ω : Set (EuclideanPoint m)} {R : EuclideanPoint m → ℝ}
    (hR : ∀ y ∈ Ω, 0 < R y) (hRΩ : ∀ y ∈ Ω, Metric.ball y (R y) ⊆ Ω) :
    IsX0NormalNhd Ω (⋃ y ∈ Ω, Metric.ball ((0 : ℝ), y) (R y)) := sorry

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
          euclideanCliffordCoordinateEquiv m (inframonogenicCKCoeff A₀ A₁ k p.2)‖ := sorry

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
        (euclideanCliffordCoordinateEquiv m (inframonogenicCK A₀ (fun x => -smoothDirac A₀ x) p)) := sorry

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
          (inframonogenicCK A₀ (fun x => -smoothRightDirac A₀ x) p)) := sorry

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
          ∑ j ∈ Finset.range n, smoothDiracSandwich (n - j - 1) j (ℜ Q) x) := sorry

/-- **[MPS09, p. 4]**: `CK[Pₖ, Pₖ₋₁]` is a homogeneous inframonogenic polynomial of degree `k` in
`ℝ^{m+1}`. -/
theorem page_4_polynomial_homogeneous {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hQ : Q ∈ homogeneousCliffordSubmodule m (k - 1))
    (hk0 : k = 0 → Q = 0) :
    (∃ R ∈ homogeneousCKSubmodule m k, ckRealize m R = inframonogenicCK (ℜ P) (ℜ Q)) ∧
      CKInframonogenicOn (inframonogenicCK (ℜ P) (ℜ Q)) univ := sorry

/-- **[MPS09, pp. 4–5]**, "Conversely": for `Pₖ` a homogeneous inframonogenic polynomial of degree
`k` in `ℝ^{m+1}`, `Pₖ|_{x₀=0} ∈ P(k)`, `∂₀Pₖ|_{x₀=0} ∈ P(k − 1)` and
`CK[Pₖ|_{x₀=0}, ∂₀Pₖ|_{x₀=0}] = Pₖ`. -/
theorem page_5_conversely {k : ℕ} {R : CKPolynomial m} (hR : R ∈ homogeneousCKSubmodule m k)
    (hi : CKInframonogenicOn (ckRealize m R) univ) :
    (∃ P ∈ homogeneousCliffordSubmodule m k, ℜ P = fun x => ckRealize m R ((0 : ℝ), x)) ∧
      (∃ Q ∈ homogeneousCliffordSubmodule m (k - 1), (k = 0 → Q = 0) ∧
        ℜ Q = fun x => smoothCKTimeDerivative (ckRealize m R) ((0 : ℝ), x)) ∧
      inframonogenicCK (fun x => ckRealize m R ((0 : ℝ), x))
        (fun x => smoothCKTimeDerivative (ckRealize m R) ((0 : ℝ), x)) = ckRealize m R := sorry

/-- **[MPS09, p. 5]**: `CK[·, ·]` establishes a bijection between `P(k) × P(k − 1)` and `I(k)`. -/
theorem page_5_bijection (k : ℕ) : Function.Bijective (inframonogenicCKHomogeneous m k) := sorry

/-- **[MPS09, p. 5]**: `Pₖ(x) = Pₖ(∂ᵤ) ⟨x, u⟩ᵏ/k!`. -/
theorem page_5_differential_operator {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (x u : EuclideanPoint m) :
    cliffordPolynomialDiffOp P
        (fun v => ((x ⬝ᵥ v) ^ k / (k ! : ℝ)) • (1 : EuclideanCliffordAlgebra m)) u = ℜ P x := sorry

/-- **[MPS09, p. 5]**, "it suffices to calculate": the plane waves `⟨x, u⟩ᵏe_A` span `P(k)`. -/
theorem page_5_span (k : ℕ) (P : CliffordPolynomial m) :
    P ∈ homogeneousCliffordSubmodule m k ↔ P ∈ Submodule.span ℝ
      (Set.range fun uA : EuclideanPoint m × Finset (Fin m) =>
        planeWavePolynomial uA.1 k (euclideanCliffordBasis m uA.2)) := sorry

/-- **[MPS09, p. 5]**, "it suffices to calculate": `CK[Pₖ, Pₖ₋₁]` is a real combination of the
`CK[⟨x, u⟩ᵏe_A, 0]` and `CK[0, ⟨x, u⟩ᵏ⁻¹e_A]`. -/
theorem page_5_suffices {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hQ : Q ∈ homogeneousCliffordSubmodule m (k - 1)) :
    inframonogenicCK (ℜ P) (ℜ Q) ∈ Submodule.span ℝ
      (Set.range (fun uA : EuclideanPoint m × Finset (Fin m) =>
          inframonogenicCK (fun x => (x ⬝ᵥ uA.1) ^ k • euclideanCliffordBasis m uA.2) 0) ∪
        Set.range (fun uA : EuclideanPoint m × Finset (Fin m) =>
          inframonogenicCK 0
            (fun x => (x ⬝ᵥ uA.1) ^ (k - 1) • euclideanCliffordBasis m uA.2))) := sorry

/-- **[MPS09, p. 5, first display]**: `CK[⟨x, u⟩ᵏe_A, 0]`, for any Clifford number in place of
`e_A`. -/
theorem page_5_display_1 (u : EuclideanPoint m) (k : ℕ) (a : EuclideanCliffordAlgebra m) (t : ℝ)
    (x : EuclideanPoint m) :
    inframonogenicCK (fun y => (y ⬝ᵥ u) ^ k • a) 0 (t, x) = (x ⬝ᵥ u) ^ k • a -
      ∑ n ∈ Finset.Icc 2 k, ((k.choose n : ℝ) * (-t) ^ n * (x ⬝ᵥ u) ^ (k - n)) •
        ∑ j ∈ Finset.range (n - 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (n - j - 1) *
          a * CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (j + 1) := sorry

/-- **[MPS09, p. 5, second display]**: `CK[0, ⟨x, u⟩ᵏ⁻¹e_A]`, `k ≥ 1`, for any Clifford number in
place of `e_A`. -/
theorem page_5_display_2 (u : EuclideanPoint m) {k : ℕ} (hk : 1 ≤ k)
    (a : EuclideanCliffordAlgebra m) (t : ℝ) (x : EuclideanPoint m) :
    inframonogenicCK 0 (fun y => (y ⬝ᵥ u) ^ (k - 1) • a) (t, x) = t • (x ⬝ᵥ u) ^ (k - 1) • a -
      (1 / (k : ℝ)) • ∑ n ∈ Finset.Icc 2 k, ((k.choose n : ℝ) * (-t) ^ n * (x ⬝ᵥ u) ^ (k - n)) •
        ∑ j ∈ Finset.range n, CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ (n - j - 1) * a *
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ j := sorry

end CliffordAnalysis.Comparator.MPS09
