/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionInfinityExamples

/-!
# The comparator challenge: [Bra78]

Generated from `CliffordAnalysis/Literature/Brackx1978BehaviourAtInfinity.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Set Topology MeasureTheory

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Bra78

local notation "ℍ" => Quaternion ℝ

/-- **[Bra78, Theorem 1.1], p. 50** (Cauchy), recalling [Bra76a, Theorem 4.1]: for `f`
left-`(k)`-monogenic and `x` inside the ball,
`f(x) = ∫_{∂S} ∑_{j<k} (−1)ʲ g_{j+1}(u − x) dσ_u Dʲf(u)`. -/
theorem theorem_1_1 {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f x = ∫ u, R ^ 3 • ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (quaternionKernel (j + 1) (c + R • euclideanSpaceEquiv 4 u - x) *
        quaternionPoint (euclideanSpaceEquiv 4 u) *
          quaternionDirac^[j] f (c + R • euclideanSpaceEquiv 4 u)) ∂sphereMeasure 4 := sorry

/-- **[Bra78, Theorem 1.2], pp. 50–51** (Laurent), recalling [Bra76b, Theorem 3.1]: if `f` is
left-`(k)`-monogenic in an open annulus `G = B(0, R) ∖ B̄(0, r)` which satisfies the condition (S),
then in the associated Laurent domain `f = f₁ + f₂`, the first and the second series. -/
theorem theorem_1_2 {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun y =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R₁
            (fun u => quaternionKernel (j + 1) (u - y)) (quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s x * quaternionBallFlux 0 r₁ (fueterProduct s) fun u =>
          ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] f) u))
      (f x) := sorry

/-- **[Bra78, Definition 2.1], p. 52**: `∞` is a left-`(k)`-monogenic point of `f` iff (i) there
exist `ε > 0` and `0 < a < b` so that for any `r ∈ ]0, ε[`, `f(x/r)` is left-`(k)`-monogenic for all
`x ∈ B(0, b) ∖ B̄(0, a)`; (ii) the limits `lim_{r→0+} f(x/r) = f(∞)` and
`lim_{r→0+} (x₀/r)ʲ Dʲf(x/r) = 0`, `j = 1, …, k − 1`, exist independently of `x`. -/
theorem definition_2_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {c : ℍ} :
    IsQuaternionMonogenicAtInfinity k f c ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ r ∈ Ioo 0 ε, ContDiffOn ℝ k f {y | r • y ∈ euclideanAnnulus 0 a b} ∧
        EqOn (quaternionDirac^[k] f) 0 {y | r • y ∈ euclideanAnnulus 0 a b}) ∧
      TendstoUniformlyOn (fun r x => f (r⁻¹ • x)) (fun _ => c) (𝓝[>] (0 : ℝ))
        (euclideanAnnulus (0 : EuclideanPoint 4) a b) ∧
      ∀ j, 1 ≤ j → j < k → TendstoUniformlyOn
        (fun r x => ((r⁻¹ • x) 0) ^ j • (quaternionDirac^[j] f) (r⁻¹ • x)) (fun _ => 0)
        (𝓝[>] (0 : ℝ)) (euclideanAnnulus (0 : EuclideanPoint 4) a b) := sorry

/-- **[Bra78, Theorem 2.1], p. 52**: if `f` is left-`(k)`-monogenic at `∞`, then there exist
sufficiently great radii `R` and `R'` so that `f` is left-`(k)`-monogenic in `co B̄(0, R)` and for
all `x ∈ co B̄(0, R')`
`f(x) = f(∞) − ∑ₙ ∑_{(l)} X_{l₁…lₙ}(x) ∑_{m < min(k, n+3)} (x₀ᵐ/m!) b^{(m)}_{l₁…lₙ}`, with
`b^{(m)}_{l₁…lₙ} = (1/ω₄) ∫_{∂B(0,R*)} P_{l₁…lₙ}(u) dσ_u ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) Dʲf(u)`. -/
theorem theorem_2_1 {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ} {c : ℍ}
    (h : IsQuaternionMonogenicAtInfinity k f c) :
    ∃ R, 0 < R ∧ (ContDiffOn ℝ k f {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] f) 0 {x | R < euclideanNorm x}) ∧
      ∀ ρ, R < ρ → ∀ x, ρ < euclideanNorm x →
        HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
          (x 0 ^ m / m.factorial * (n.factorial : ℝ)⁻¹) •
            (quaternionOuterFunction s x * quaternionBallFlux 0 ρ (fueterProduct s) fun u =>
              ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) •
                (quaternionDirac^[j] f) u))
          (c - f x) := sorry

/-- **[Bra78, Theorem 2.2], p. 54** (Liouville): if `f` is left-`(k)`-monogenic in
`ℝ⁴ ∪ {∞}` then `f` reduces to a constant function. -/
theorem theorem_2_2 {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f univ)
    (hD : EqOn (quaternionDirac^[k] f) 0 univ) {c : ℍ} (h : IsQuaternionMonogenicAtInfinity k f c)
    (x : EuclideanPoint 4) : f x = c := sorry

/-- **[Bra78, Theorem 2.3], p. 55** (converse of Theorem 2.1): suppose that the multiple series
`a − ∑ₙ ∑_{(l)} X_{l₁…lₙ}(x) ∑_{m < min(k, n+3)} (x₀ᵐ/m!) b^{(m)}_{l₁…lₙ}`, together with its
derived series up to order `k − 1`, converges absolutely and uniformly on the compact subsets of
`co B̄(0, R)`; then the sum `f` of this series is left-`(k)`-monogenic in `co B̄(0, R)` and at `∞`. -/
theorem theorem_2_3 {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (a : ℍ)
    (b : (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ)
    (hconv : ∀ j < k, ∀ K ⊆ {x : EuclideanPoint 4 | R < euclideanNorm x}, IsCompact K →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ K,
        ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
          ‖(quaternionDirac^[j] fun y => axisPower m (y 0) • (quaternionOuterFunction s y * b n m s))
            x‖ ≤ u n) :
    (ContDiffOn ℝ k (fun x => a - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
        axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] fun x => a - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)),
        ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) 0
        {x | R < euclideanNorm x}) ∧
      IsQuaternionMonogenicAtInfinity k (fun x => a - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)),
        ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) a := sorry

/-- **[Bra78, Definition 3.1], p. 57**: `∞` is an isolated non-left-`(k)`-monogenic point of `f`
iff (i) `∞` is not a left-`(k)`-monogenic point of `f`; (ii) there exist `r` and `R`,
`0 < r < R < +∞`, so that `f` is left-`(k)`-monogenic in `B(0, 1/r) ∖ B̄(0, 1/R)`, how small `r` may
be. -/
theorem definition_3_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) :
    IsQuaternionIsolatedInfinity k f ↔ (¬ ∃ c, IsQuaternionMonogenicAtInfinity k f c) ∧
      ∃ R, 0 < R ∧ ∀ r, 0 < r → r < R → ContDiffOn ℝ k f (euclideanAnnulus 0 R⁻¹ r⁻¹) ∧
        EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 R⁻¹ r⁻¹) := sorry

/-- **[Bra78, Definition 3.2], p. 57**: the isolated non-left-`(k)`-monogenic point `∞` is a
left-`(k)`-pole of the first kind of order `m` for `f` iff (i) the first series breaks off from
`n > m (> 0)`; (ii) in the second series the summation index `s` remains smaller than `n + 3`. -/
theorem definition_3_2 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (p : ℕ) :
    IsQuaternionPoleFirstKindInfinity k f p ↔ 0 < p ∧ IsQuaternionIsolatedInfinity k f ∧
      ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧ ∀ ρ R₁, R⁻¹ < ρ → ρ < R₁ →
        (∀ n, p < n → ∀ x, quaternionFirstSeriesTerm k f R₁ n x = 0) ∧
        ∀ m < k, ∀ d, d + 3 ≤ m → ∀ x, x ≠ 0 → quaternionSecondSeriesTerm k f 0 ρ m d x = 0 := sorry

/-- **[Bra78, Definition 3.3], p. 57**: the isolated non-left-`(k)`-monogenic point `∞` is called
essential iff (i) the first series does not break off; (ii) in the second series `s < n + 3`. -/
theorem definition_3_3 (k : ℕ) (f : EuclideanPoint 4 → ℍ) :
    IsQuaternionEssentialInfinity k f ↔ IsQuaternionIsolatedInfinity k f ∧
      ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧ ∀ ρ R₁, R⁻¹ < ρ → ρ < R₁ →
        (∀ p, ∃ n, p < n ∧ ∃ x, quaternionFirstSeriesTerm k f R₁ n x ≠ 0) ∧
        ∀ m < k, ∀ d, d + 3 ≤ m → ∀ x, x ≠ 0 → quaternionSecondSeriesTerm k f 0 ρ m d x = 0 := sorry

/-- **[Bra78, Definition 3.4], p. 57**: the isolated non-left-`(k)`-monogenic point `∞` is called
a left-`(k)`-pole of the second kind iff in the second series `s ≥ n + 3`. -/
theorem definition_3_4 (k : ℕ) (f : EuclideanPoint 4 → ℍ) :
    IsQuaternionPoleSecondKindInfinity k f ↔ IsQuaternionIsolatedInfinity k f ∧
      ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧ ∀ ρ, R⁻¹ < ρ → ∃ m < k, ∃ d, d + 3 ≤ m ∧
        ∃ x, x ≠ 0 ∧ quaternionSecondSeriesTerm k f 0 ρ m d x ≠ 0 := sorry

/-- **[Bra78, Definition 4.1], p. 58**: `Res(∞) = −b₀^{(0)}`, `b₀^{(0)}` the coefficient of
`−X₀^{(0)}(x) = x̄/ρ_x⁴` in the second series; giving `∂B` the opposite orientation,
`Res(∞) = (1/ω₄) ∫_{∂B⁻} dσ_x ∑_{j<k} ((−x₀)ʲ/j!) Dʲf(x)`. -/
theorem definition_4_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ) :
    quaternionResidueInfinity k f ρ = (2 * Real.pi ^ 2)⁻¹ • -quaternionBallFlux 0 ρ (fun _ => 1)
      (fun x => ∑ j ∈ Finset.range k, ((-x 0) ^ j / j.factorial) • (quaternionDirac^[j] f) x) ∧
    ∀ x, -quaternionSecondSeriesTerm k f 0 ρ 0 0 x =
      (euclideanNormSq x ^ 2)⁻¹ • (star (quaternionPoint x) * -quaternionResidueInfinity k f ρ) := sorry

/-- **[Bra78, Theorem 4.1], p. 58**: if the function `f` has a finite number of finite isolated
non-left-`(k)`-monogenic points `a₁, …, a_t`, then `∑_s Res(a_s) + Res(∞) = 0`; `R` is taken
great enough so that `a_s ∈ B̊(0, R)`. -/
theorem theorem_4_1 {k : ℕ} {ι : Type*} (s : Finset ι) {a : ι → EuclideanPoint 4} (ha : InjOn a s)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f (univ \ a '' s))
    (hD : EqOn (quaternionDirac^[k] f) 0 (univ \ a '' s)) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ j ∈ s, euclideanNorm (a j) < R) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∑ j ∈ s, quaternionResidue k f (a j) ρ + quaternionResidueInfinity k f R = 0 := sorry

/-- **[Bra78, §5, Example (i)], p. 59**: `f(x) = x̄/ρ_x⁴`, `x ≠ 0`, is two-sided-`(1)`-monogenic in
`ℝ⁴ ∖ {0}`; `lim f(x/r) = 0`, so `f` is `(1)`-monogenic at `∞` with residue `Res(∞) = −e₀`; the
origin is a `(1)`-pole of order `1` with residue `Res(0) = e₀`. -/
theorem example_5_i :
    (ContDiffOn ℝ ∞ (fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x))
        {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[1] fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x)) 0
        {x | 0 < euclideanNorm x}) ∧
    IsQuaternionMonogenicAtInfinity 1 (fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x)) 0 ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 1
      (fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x)) ρ = -1) ∧
    IsQuaternionPole 1 (fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x)) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 1
      (fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x)) 0 ρ = 1 := sorry

/-- **[Bra78, §5, Example (ii)], p. 59**: `f(x) = x̄ x₀²/ρ_x⁴`, `x ≠ 0`, is two-sided-`(3)`-monogenic
in `ℝ⁴ ∖ {0}`; `f(x/r) → 0`, `(x₀/r) Df(x/r) → 0`, `(x₀/r)² D²f(x/r) → 0`, so `f` is
`(3)`-monogenic at `∞` with residue `Res(∞) = 0`; the origin is a `(3)`-pole of order `1` with
residue `Res(0) = 0`. -/
theorem example_5_ii :
    (ContDiffOn ℝ ∞ (fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x))
        {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[3] fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x))
        0 {x | 0 < euclideanNorm x}) ∧
    IsQuaternionMonogenicAtInfinity 3
      (fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) 0 ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 3
      (fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) ρ = 0) ∧
    IsQuaternionPole 3 (fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 3
      (fun x => (x 0 ^ 2 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) 0 ρ = 0 := sorry

/-- **[Bra78, §5, Example (iii)], p. 59**: `f(x) = x̄ x₀³/ρ_x⁴`, `x ≠ 0`, is two-sided-`(4)`-monogenic
in `ℝ⁴ ∖ {0}`, but `lim f(x/r)` does not exist; `f` has at `∞` a `(4)`-pole of the second kind with
residue `Res(∞) = 0`, and at the origin a `(4)`-pole of order `1` with residue `Res(0) = 0`. -/
theorem example_5_iii :
    (ContDiffOn ℝ ∞ (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x))
        {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[4] fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x))
        0 {x | 0 < euclideanNorm x}) ∧
    (¬ ∃ c, Tendsto (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x))
      (comap euclideanNorm atTop) (𝓝 c)) ∧
    IsQuaternionPoleSecondKindInfinity 4
      (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 4
      (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) ρ = 0) ∧
    IsQuaternionPole 4 (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 4
      (fun x => (x 0 ^ 3 / euclideanNormSq x ^ 2) • star (quaternionPoint x)) 0 ρ = 0 := sorry

/-- **[Bra78, §5, Example (iv)], p. 60**: `f(x) = ∑_{m=0}^{k−1} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x)
a^{(m)}_{l₁…l_{n−m}}` (`n` fixed) is a left-`(k)`-entire function, `Dᵏf = 0` for all `x ∈ ℝ⁴`, but
`lim f(x/r)` does not exist; `f` has at `∞` a left-`(k)`-pole of the first kind of order `n` with
residue `Res(∞) = 0`. -/
theorem example_5_iv {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (hne : ∃ x, (∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)) ≠ 0) :
    (ContDiff ℝ ∞ (fun x => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
        (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)) ∧
      ∀ x, (quaternionDirac^[k] fun x => ∑ m ∈ Finset.range (min k (n + 1)),
        ∑ s : Fin (n - m) → Fin 3,
          (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)) x = 0) ∧
    (¬ ∃ c, Tendsto (fun x => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
        (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s))
      (comap euclideanNorm atTop) (𝓝 c)) ∧
    IsQuaternionPoleFirstKindInfinity k (fun x => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3,
        (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)) n ∧
    ∀ ρ, 0 < ρ → quaternionResidueInfinity k (fun x => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3,
        (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)) ρ = 0 := sorry

end CliffordAnalysis.Comparator.Bra78
