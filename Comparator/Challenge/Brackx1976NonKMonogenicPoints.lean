/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionMittagLeffler

/-!
# The comparator challenge: [Bra76b]

Generated from `CliffordAnalysis/Literature/Brackx1976NonKMonogenicPoints.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Set Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Bra76b

local notation "ℍ" => Quaternion ℝ

/-- **[Bra76b, Theorem 1.7], p. 140** (Weierstrass): if a sequence of left-`(k)`-monogenic
functions in `Ω` converges uniformly on the compact subsets of `Ω` to a function `g`, then `g` is
left-`(k)`-monogenic in `Ω`. -/
theorem theorem_1_7 {k : ℕ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : ℕ → EuclideanPoint 4 → ℍ} {g : EuclideanPoint 4 → ℍ}
    (hf : ∀ n, ContDiffOn ℝ k (f n) U ∧ EqOn (quaternionDirac^[k] (f n)) 0 U)
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f g atTop K) :
    ContDiffOn ℝ k g U ∧ EqOn (quaternionDirac^[k] g) 0 U := sorry

/-- **[Bra76b, Theorem 2.1 (i)], p. 140**: if `g` is `(k − 1)`-times continuously differentiable on
the boundary of the ball `B(0, R)`, the function `f(x) = ∑_{j<k} (−1)ʲ ∫_{∂B} g_{j+1}(u − x) dσ_u
Dʲg(u)` is left-`(k)`-monogenic in `B`. -/
theorem theorem_2_1_i {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ContDiffOn ℝ k (fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) (euclideanBall 0 R) ∧
      EqOn (quaternionDirac^[k] fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0 (euclideanBall 0 R) := sorry

/-- **[Bra76b, Theorem 2.1 (ii)], p. 141**: under the hypothesis of (i), in
`B_Y = B(0, (√2 − 1)R)` the function `f` of (2.1) is the sum of its second Taylor series
`∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a^{(m)}_{l₁…l_{n−m}}`, with coefficients
`a^{(m)}_{l₁…l_{n−m}} = ∂^{n−m}Dᵐf(0)/∂x_{l₁}⋯∂x_{l_{n−m}}`. -/
theorem theorem_2_1_ii {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanBall 0 ((Real.sqrt 2 - 1) * R)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterProduct s x *
        quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun x =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
            (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0))
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) := sorry

/-- **[Bra76b, Theorem 2.2 (i)], p. 141**: under the same hypothesis the same integral, for `x`
outside the closed ball, is left-`(k)`-monogenic in `co B`. -/
theorem theorem_2_2_i {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ContDiffOn ℝ k (fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0
        {x | R < euclideanNorm x} := sorry

/-- **[Bra76b, Theorem 2.2 (ii)], p. 141**: under the hypothesis of (i), in
`co B_Y = co B(0, (√2 + 1)R)` the function `f'` is
`∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) Q_{l₁…l_{n−m}}(x) b^{(m)}_{l₁…l_{n−m}}`, with `Q_l` the derivatives of
the Cauchy kernel and `b^{(m)}_l = ∫_{∂B} P_l(u) dσ_u ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) Dʲg(u)`. -/
theorem theorem_2_2_ii {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) {x : EuclideanPoint 4}
    (hx : (Real.sqrt 2 + 1) * R < euclideanNorm x) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (quaternionOuterFunction s x *
        quaternionBallFlux 0 R (fueterProduct s) fun u => ∑ j ∈ Finset.Ico m k,
          ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] g) u))
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) := sorry

/-- **[Bra76b, Theorem 3.1], p. 142** (Laurent's expansion): if `f` is left-`(k)`-monogenic
in an open annulus `G = B(0, R) ∖ B̄(0, r)` which satisfies the conditions (S), `r < r₁ < R₁ < R` with
`(√2 + 1)r₁ < (√2 − 1)R₁`, then in the associated Laurent domain
`G* = B(0, (√2 − 1)R₁) ∖ B̄(0, (√2 + 1)r₁)`,
`f(x) = ∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a^{(m)}_{l₁…l_{n−m}} +
∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) Q_{l₁…l_{n−m}}(x) b^{(m)}_{l₁…l_{n−m}}`. -/
theorem theorem_3_1 {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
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

/-- **[Bra76b, Theorem 3.2], p. 143**: if `f` is left-`(k)`-monogenic in an open annulus which
satisfies the conditions (S), then the Laurent expansion of `f` in an associated Laurent domain may
be "D-derived" term by term. -/
theorem theorem_3_2 {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => quaternionDirac (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3, (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun z =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R₁
            (fun u => quaternionKernel (j + 1) (u - z)) (quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s y * quaternionBallFlux 0 r₁ (fueterProduct s) fun u =>
          ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] f) u)) x)
      (quaternionDirac f x) := sorry

/-- **[Bra76b, Theorem 3.3], p. 143**: the Laurent expansion of a left-`(k)`-monogenic function in an
associated Laurent domain is unique: given two series converging (locally) uniformly in `B̊(0, R)`,
respectively `co B̄(0, r)`, `f₁′(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{m<k} (x₀ᵐ/m!) a′^{(m)}_{l₁…lₙ}` and
`−f₂′(x) = ∑ₙ ∑_{(l)} X_{l₁…lₙ}(x) ∑_{m<k} (x₀ᵐ/m!) b′^{(m)}_{l₁…lₙ}`, and `f = f₁′ + f₂′`, the first and
second series `f₁`, `f₂` of `f` (Theorem 3.1) are `f₁′` and `f₂′` in `G`. -/
theorem theorem_3_3 {k : ℕ} (hk : 0 < k) {r R : ℝ} (hr : 0 ≤ r)
    (a b : (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ) {f₁' f₂' : EuclideanPoint 4 → ℍ}
    (h₁ : TendstoLocallyUniformlyOn (fun N (x : EuclideanPoint 4) => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, (x 0 ^ m / (m.factorial : ℝ)) • ((n.factorial : ℝ)⁻¹ •
        (fueterSym s x * a n m s)))
      f₁' Filter.atTop (euclideanBall 0 R))
    (h₂ : TendstoLocallyUniformlyOn (fun N (x : EuclideanPoint 4) => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, (x 0 ^ m / (m.factorial : ℝ)) • (quaternionOuterFunction s x * b n m s))
      (fun x => -f₂' x) Filter.atTop {x | r < euclideanNorm x})
    {ρ₁ ρ₂ : ℝ} (h1 : r < ρ₁) (h2 : ρ₂ < R) {x : EuclideanPoint 4} (hx1 : ρ₁ < euclideanNorm x)
    (hx2 : euclideanNorm x < ρ₂) :
    (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 ρ₂
      (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] fun y => f₁' y + f₂' y)) =
        f₁' x ∧
      -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 ρ₁
        (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] fun y => f₁' y + f₂' y)) =
        f₂' x := sorry

/-- **[Bra76b, Definition 4.1], p. 143**: `a` is a non-left-`(k)`-monogenic point of `f` iff there
is no open neighbourhood of `a` in which `f` is left-`(k)`-monogenic. -/
theorem definition_4_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionNonMonogenicPoint k f a ↔ ¬ ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧
      ContDiffOn ℝ k f V ∧ EqOn (quaternionDirac^[k] f) 0 V := sorry

/-- **[Bra76b, Definition 4.2], p. 143**: the non-left-`(k)`-monogenic point `a` of `f` is isolated
iff there exist `r` and `R` so that `f` is left-`(k)`-monogenic in `B(a, R) ∖ B̄(a, r)`, however
small `r` may be. -/
theorem definition_4_2 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionIsolatedPoint k f a ↔ IsQuaternionNonMonogenicPoint k f a ∧ ∃ R, 0 < R ∧
      ∀ r, 0 < r → r < R → ContDiffOn ℝ k f (euclideanAnnulus a r R) ∧
        EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus a r R) := sorry

/-- **[Bra76b, Definition 4.3], pp. 143–144**: `a` is a left-`(k)`-pole of order `m` of `f` iff
(i) `a` is an isolated non-left-`(k)`-monogenic point of `f`; (ii) the second series of `f` breaks
off from `n ≥ m`. -/
theorem definition_4_3 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (m : ℕ) :
    IsQuaternionPole k f a m ↔ 0 < m ∧ IsQuaternionNonMonogenicPoint k f a ∧ ∃ R,
      IsQuaternionMonogenicNear k f a R ∧ ∀ ρ, 0 < ρ → ρ < R → ∀ j < k, ∀ n, m ≤ n →
        ∀ x, x ≠ a → quaternionSecondSeriesTerm k f a ρ j n x = 0 := sorry

/-- **[Bra76b, Definition 4.4], p. 144**: an isolated non-left-`(k)`-monogenic point of `f` is
essential iff the second series of `f` does not break off. -/
theorem definition_4_4 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionEssentialPoint k f a ↔ IsQuaternionIsolatedPoint k f a ∧
      ∀ m, ¬ IsQuaternionPole k f a m := sorry

/-- **[Bra76b, Definition 5.1], p. 144**: `f` is `(k)`-meromorphic in `Ω` iff there exists `S ⊆ Ω`
so that (i) `S` does not contain an accumulation point in `Ω`; (ii) `f` is `(k)`-monogenic in
`Ω ∖ S`; (iii) `f` has a `(k)`-pole in each point of `S`. -/
theorem definition_5_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) :
    IsQuaternionMeromorphic k f Ω ↔ ∃ S ⊆ Ω, (∀ a ∈ Ω, ¬ AccPt a (𝓟 S)) ∧
      ContDiffOn ℝ k f (Ω \ S) ∧ EqOn (quaternionDirac^[k] f) 0 (Ω \ S) ∧
        ∀ a ∈ S, ∃ m, IsQuaternionPole k f a m := sorry

/-- **[Bra76b, Theorem 5.1], p. 144**: if `f` is left-`(k)`-entire, then in `ℝ⁴`
`f(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{s<k} (x₀ˢ/s!) a^{(s)}_{l₁…lₙ}`. -/
theorem theorem_5_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ k f)
    (hD : ∀ x, (quaternionDirac^[k] f) x = 0) (x : EuclideanPoint 4) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0))
      (f x) := sorry

/-- **[Bra76b, Theorem 5.2], p. 145** (Mittag-Leffler): let `S = {a_i : i ∈ ℕ}` have no accumulation
point in `ℝ⁴`, and let there correspond to each `a_i` an `m(a_i) ∈ ℕ` and a function
`G_i(x) = ∑_{n<m(a_i)} ∑_{s<k} ∑_{(l)} ((x₀ − a_{i,0})ˢ/s!) X_{l₁…lₙ}(x − a_i) b^{(s)}_{l₁…lₙ}(a_i)`; then
there exists at least one function which is left-`(k)`-meromorphic in `ℝ⁴` and has `a_i` as a
left-`(k)`-pole of order `m(a_i)` with principal part `G_i`, for all `i ∈ ℕ`. -/
theorem theorem_5_2 {k : ℕ} {a : ℕ → EuclideanPoint 4} (ha : Function.Injective a)
    (hacc : ∀ x, ¬ AccPt x (𝓟 (range a))) {m : ℕ → ℕ} (hm : ∀ i, 0 < m i)
    (b : ℕ → (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ)
    (hG : ∀ i, IsQuaternionNonMonogenicPoint k (fun x : EuclideanPoint 4 =>
      ∑ n ∈ Finset.range (m i), ∑ s ∈ Finset.range k, ∑ l : Fin n → Fin 3,
        ((x 0 - a i 0) ^ s / (s.factorial : ℝ)) • (quaternionOuterFunction l (x - a i) * b i n s l))
      (a i)) :
    ∃ f : EuclideanPoint 4 → ℍ, IsQuaternionMeromorphic k f univ ∧ ∀ i,
      IsQuaternionPole k f (a i) (m i) ∧ ∃ r > 0, ∃ h : EuclideanPoint 4 → ℍ,
        ContDiffOn ℝ ∞ h (euclideanBall (a i) r) ∧
        EqOn (quaternionDirac^[k] h) 0 (euclideanBall (a i) r) ∧
        EqOn f (fun x => (∑ n ∈ Finset.range (m i), ∑ s ∈ Finset.range k, ∑ l : Fin n → Fin 3,
          ((x 0 - a i 0) ^ s / (s.factorial : ℝ)) • (quaternionOuterFunction l (x - a i) * b i n s l)) +
            h x) (euclideanBall (a i) r) := sorry

/-- **[Bra76b, Definition 7.1], p. 147**: the first term of the second series of Laurent's
expansion round the origin is `(x̄/ρ⁴) b₀^{(0)}`, and `b₀^{(0)}` is the residue `Res(0)`. -/
theorem definition_7_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ) (x : EuclideanPoint 4) :
    -quaternionSecondSeriesTerm k f 0 ρ 0 0 x =
      (euclideanNormSq x ^ 2)⁻¹ • (star (quaternionPoint x) * quaternionResidue k f 0 ρ) := sorry

/-- **[Bra76b, Theorem 7.1], p. 147**: if `0` is an isolated non-left-`(k)`-monogenic point of `f`,
then `Res(0) = (1/ω₄) ∫_{∂B} dσ_u ∑_{j<k} ((−u₀)ʲ/j!) Dʲf(u)`, on every sphere `∂B` round `0` in
which `f` is left-`(k)`-monogenic near. -/
theorem theorem_7_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (h : IsQuaternionIsolatedPoint k f 0) :
    ∃ R > 0, ∀ ρ ρ', 0 < ρ → ρ < R → 0 < ρ' → ρ' < R →
      quaternionResidue k f 0 ρ = (2 * Real.pi ^ 2)⁻¹ • quaternionBallFlux 0 ρ' (fun _ => 1)
        fun u => ∑ j ∈ Finset.range k, ((-u 0) ^ j / j.factorial) • (quaternionDirac^[j] f) u := sorry

/-- **[Bra76b, Theorem 7.2], p. 148**: if `0` is a left-`(k)`-pole of the first order of `f`, then
`Res(0) = lim_{x→0} (ρ_x² · x · f(x))`. -/
theorem theorem_7_2 {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ}
    (hp : IsQuaternionPole k f 0 1) :
    ∃ R > 0, ∀ ρ, 0 < ρ → ρ < R → Tendsto (fun x => euclideanNormSq x • (quaternionPoint x * f x))
      (𝓝[≠] 0) (𝓝 (quaternionResidue k f 0 ρ)) := sorry

/-- **[Bra76b, Theorem 7.3], p. 148**: let `S` be a compact manifold-with-boundary in `Ω`, `f`
left-`(k)`-monogenic in `Ω ∖ {a₁, …, a_t}` with `{a₁, …, a_t} ⊂ S̊`; then
`∫_{∂S} dσ_x ∑_{j<k} ((−x₀)ʲ/j!) Dʲf(x) = ω₄ ∑_s Res(a_s)`. -/
theorem theorem_7_3 {k : ℕ} {ι : Type*} (s : Finset ι) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {a : ι → EuclideanPoint 4} (ha : InjOn a s) (hin : ∀ j ∈ s, a j ∈ euclideanBall c R)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    ∀ᶠ ρ in 𝓝[>] 0, quaternionBallFlux c R (fun _ => 1)
      (fun x => ∑ j ∈ Finset.range k, ((-x 0) ^ j / j.factorial) • (quaternionDirac^[j] f) x) =
        (2 * Real.pi ^ 2) • ∑ j ∈ s, quaternionResidue k f (a j) ρ := sorry

/-- **[Bra76b, Theorem 6.1], p. 146**: let `f` be left-`(k)`-monogenic in `Ω ∖ {0}`; if
`|Dʲf(x)| ≤ Mⱼ`, `j = 0, 1, …, k − 1`, for all `x` with `0 < |x| < R`, then `0` is a removable
non-left-`(k)`-monogenic point: some `h`, equal to `f` on `Ω ∖ {0}`, is left-`(k)`-monogenic in `Ω`
[Bra76b, Definition 6.1]. -/
theorem theorem_6_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanPoint 4) ∈ Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (Ω \ {0}) ∧ EqOn (quaternionDirac^[k] f) 0 (Ω \ {0})) {R : ℝ} (hR : 0 < R)
    {M : ℕ → ℝ} (hbd : ∀ j < k, ∀ x, x ≠ 0 → euclideanNorm x < R → ‖(quaternionDirac^[j] f) x‖ ≤ M j) :
    ∃ h : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k h Ω ∧ EqOn (quaternionDirac^[k] h) 0 Ω) ∧
      EqOn h f (Ω \ {0}) := sorry

end CliffordAnalysis.Comparator.Bra76b
