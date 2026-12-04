/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylorUnique
public import ClassicalAnalysis.Calculus.QuaternionAnalytic

/-!
# [Bra76a]: On (k)-monogenic functions of a quaternion variable

F. Brackx, "On (k)-monogenic functions of a quaternion variable," in R. P. Gilbert and
R. J. Weinacht (eds.), *Function Theoretic Methods in Differential Equations*, Research Notes in
Mathematics, Pitman, 1976.

The paper's numbered results, each stated as the paper states it and proved by one declaration
of the library.  The setting is the paper's: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃` on the left
(`quaternionDirac`) and on the right (`quaternionRightDirac`), `f` left-`(k)`-monogenic when
`Dᵏf = 0`, the kernels `g_k(x) = (1/ω₄)(x̄/|x|⁴) x₀^{k−1}/(k−1)!` with `ω₄ = 2π²`
(`quaternionKernel`), and the flux `∫_{∂S} f dσ g` (`quaternionBallFlux`).  The library proves
these theorems for `Cl_{0,n}`-valued functions on `ℝ^{n+1}`
(`FunctionTheory/Polymonogenic/PolymonogenicFundamentalSolution.lean`, `FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`,
`FunctionTheory/Polymonogenic/PolymonogenicMeanValue.lean`, `FunctionTheory/Polymonogenic/PolymonogenicCKRegularity.lean`);
`FunctionTheory/Polymonogenic/PolymonogenicQuaternion.lean` reads them back in `ℍ` through the corner
`ℍ ⊂ Cl_{0,3}` of `Euclidean/QuaternionCorner.lean`; `FunctionTheory/Quaternion/QuaternionFueterPolynomial.lean`
proves Theorems 6.1 and 7.1 in `ℍ`, `FunctionTheory/Quaternion/QuaternionTaylor.lean` Theorem 9.1 (ii), and
`FunctionTheory/Quaternion/QuaternionFueterMonogenic.lean` Theorem 9.2, through the monogenicity of Fueter's
polynomials, `FunctionTheory/Quaternion/QuaternionFueterBasis.lean` Lemmas 7.2–7.3 and Theorem 7.2, 
`FunctionTheory/Quaternion/QuaternionTaylorUnique.lean` the remark after Theorem 9.2, and
`ClassicalAnalysis/Calculus/QuaternionAnalytic.lean` §8, Definition 8.1 and the first Taylor expansion.

Where the formal statement departs from the paper:

* the paper's 4-chains and compact manifolds-with-boundary are balls `|y − c| < R`;
* §3 (ii), stated in the paper off the origin, is stated so, pointwise, and also as an identity of
  distributions on all of `ℝ⁴`, the form in which §3 uses it;
* §3 (i) is stated for every `k`;
* Lemma 7.1, which the paper states for Fueter's homogeneous monogenic polynomials, is stated for
  every smooth left monogenic `P` on `ℝ⁴`;
* the names `f`, `g` follow the paper, `f` on the left of `dσ`;
* in Theorems 6.1 and 7.1 a homogeneous polynomial of degree `n` is a smooth `Q` with
  `Q(tx) = tⁿQ(x)`; Theorem 6.1 assumes `k ≤ n`, as the paper does tacitly, concludes in all of
  `ℝ⁴`, and writes `∑_{(l)} P_{l₁…l_{n−m}} ∂^{n−m}DᵐQ` as `(1/(n−m)!) ∑_{s} z_{s₁} ⋯ z_{s_{n−m}}
  ∂_{s_{n−m}} ⋯ ∂_{s₁}DᵐQ` over all sequences `s`, Fueter's symmetrized `P` unfolded, the
  derivatives being symmetric; Theorem 9.1 (ii) writes its series so too, with the sum over `m`
  running over `m < min(k, n + 1)`, the terms the paper's indices allow; Theorem 9.2 writes its
  series in the basic polynomials `(x₀ − a₀)ᵐ/m! · (n−m)! P_s(x − a)`, `fueterSym`, with a
  coefficient for every sequence `s`, the paper's coefficients absorbing the factorials;
* the remark of §6 that Fueter's polynomials are left monogenic, which the paper quotes from
  Fueter, is stated as `fueter_polynomial_monogenic`;
* in Lemmas 7.2–7.3 and Theorem 7.2 a combination with repetition `(l₁, …, l_{n−m})` is a monotone
  sequence `r : Fin (n − m) → Fin 3`, the basic polynomial is written `(x₀ᵐ/m!) (n−m)! P_r`,
  `fueterSym`, the factorial absorbed in the coefficients, and `k ≤ n + 1` is assumed, the paper's
  range, in which the basic set has `m ≤ n`; Theorem 7.2's basis is stated as generation together
  with uniqueness of the coefficients;
* the remark after Theorem 9.2, the uniqueness of the second Taylor expansion, is stated for
  expansions in the basic polynomials over combinations, written as in Lemmas 7.2–7.3, summing
  to `f` pointwise in an open neighbourhood of `a`, the sum over `m` running over
  `m < min(k, n + 1)`;
* in Definition 8.1 and the first Taylor expansion of §8, the partial `∂ⁿf/∂x_{l₁}⋯∂x_{lₙ}` is
  mathlib's `Dⁿf(x)(e_{l₁}, …, e_{lₙ})`, the components `f_α` are `quaternionTuple ∘ f`, and the
  estimates (ii) bound `|∂ⁿf|` in `ℍ` rather than each `|∂ⁿf_α|`, equivalent since
  `|q_α| ≤ |q| ≤ ∑_α |q_α|`; the uniform convergence on compact subsets is the locally uniform
  convergence of the sums over `n`, the absolute convergence that of the multiple series.

Each declaration's docstring gives the page. This file is [Bra76a]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis.Bra76a

local notation "ℍ" => Quaternion ℝ

/-- **[Bra76a, Theorem 1.1], p. 3**: a left-`(k)`-monogenic function of class `C^{2k}` is
polyharmonic, `Δᵏf = 0`, `Δ = ∑ⱼ ∂ⱼ²`. -/
theorem theorem_1_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (2 * k : ℕ) f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    EqOn ((fun g x => ∑ j : Fin 4, quaternionPartial j (quaternionPartial j g) x)^[k] f) 0 U :=
  quaternionLaplacian_iterate_eqOn_zero hU hf hD

/-- **[Bra76a, Theorem 2.1], p. 4**: Stokes' theorem,
`∫_{∂C} f dσ g = ∫_C (fD·g + f·Dg) dx⁴`, for `f`, `g` of class `C¹`. -/
theorem theorem_2_1 {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R) {f g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    quaternionBallFlux c R f g =
      ∫ y in euclideanBall c R, (quaternionRightDirac f y * g y + f y * quaternionDirac g y) :=
  quaternionBallFlux_eq_integral hR hU hsub hf hg

/-- **[Bra76a, Theorem 2.2], p. 5**: Green's identity, for `f`, `g` of class `Cᵏ`,
`∑_{j<k} (−1)ʲ ∫_{∂C} fD^{k−1−j} dσ Dʲg = ∫_C (fDᵏ·g + (−1)^{k−1} f·Dᵏg) dx⁴`. -/
theorem theorem_2_2 {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) =
      (∫ y in euclideanBall c R, quaternionRightDirac^[k] f y * g y) +
        (-1 : ℝ) ^ (k - 1) • ∫ y in euclideanBall c R, f y * quaternionDirac^[k] g y :=
  sum_quaternionBallFlux_eq_integral hk hR hU hsub hf hg

/-- **[Bra76a, Corollary 2.2], p. 5**: for `f` right- and `g` left-`(k)`-monogenic,
`∑_{j<k} (−1)ʲ ∫_{∂C} fD^{k−1−j} dσ Dʲg = 0`. -/
theorem corollary_2_2 {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (hfD : EqOn (quaternionRightDirac^[k] f) 0 U) (hgD : EqOn (quaternionDirac^[k] g) 0 U) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) = 0 :=
  sum_quaternionBallFlux_eq_zero hk hR hU hsub hf hg hfD hgD

/-- **[Bra76a, §3 (i)], p. 6**: `g_k` is real-analytic in `ℝ⁴ ∖ {0}`; for every `k`, the paper's
`k ≥ 1` not being needed. -/
theorem section_3_i (k : ℕ) :
    AnalyticOnNhd ℝ (quaternionKernel k) {x | x ≠ 0} :=
  analyticOnNhd_quaternionKernel k

/-- **[Bra76a, §3 (ii)], p. 6**, off the origin: `D g_k = g_{k−1}` in `ℝ⁴ ∖ {0}` for `k > 1`. -/
theorem section_3_ii_pointwise {k : ℕ} (hk : 1 < k) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionKernel k) x = quaternionKernel (k - 1) x :=
  quaternionDirac_quaternionKernel_of_one_lt hk hx

/-- **[Bra76a, §3 (ii)], p. 6**, off the origin: `g_k D = g_{k−1}` in `ℝ⁴ ∖ {0}` for `k > 1`. -/
theorem section_3_ii_pointwise_right {k : ℕ} (hk : 1 < k) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionRightDirac (quaternionKernel k) x = quaternionKernel (k - 1) x :=
  quaternionRightDirac_quaternionKernel_of_one_lt hk hx

/-- **[Bra76a, §3 (ii)], p. 6**: hence `Dᵏ g_k = 0` in `ℝ⁴ ∖ {0}`. -/
theorem section_3_ii_iterate {k : ℕ} (hk : 0 < k) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    (quaternionDirac^[k] (quaternionKernel k)) x = 0 :=
  quaternionDirac_iterate_quaternionKernel_eq_zero hk hx

/-- **[Bra76a, §3 (ii)], p. 6**: `D g_{k+1} = g_k` for `k ≥ 1`. -/
theorem section_3_ii {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac (quaternionOfFun (quaternionKernel (k + 1))) =
      quaternionOfFun (quaternionKernel k) :=
  quaternionDistributionalDirac_quaternionKernel_succ hk

/-- **[Bra76a, §3 (ii)], p. 6**: `g_{k+1} D = g_k` for `k ≥ 1`. -/
theorem section_3_ii_right {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalRightDirac (quaternionOfFun (quaternionKernel (k + 1))) =
      quaternionOfFun (quaternionKernel k) :=
  quaternionDistributionalRightDirac_quaternionKernel_succ hk

/-- **[Bra76a, §3 (iii)], p. 6**: `g_k ∈ L¹_loc(ℝ⁴; ℍ)` for `k ≥ 1`. -/
theorem section_3_iii {k : ℕ} (hk : 0 < k) : LocallyIntegrable (quaternionKernel k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact locallyIntegrable_quaternionKernel m

/-- **[Bra76a, §3], pp. 6–8**: `Dᵏ g_k = δ`, `g_k` a fundamental solution of `Dᵏ`. -/
theorem section_3_fundamental {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac^[k] (quaternionOfFun (quaternionKernel k)) = quaternionDelta :=
  quaternionDistributionalDirac_iterate_quaternionKernel hk

/-- **[Bra76a, §3], p. 8**: `g_k Dᵏ = δ`; with the above, `g_k` is a two-sided fundamental
solution of `Dᵏ`. -/
theorem section_3_fundamental_right {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalRightDirac^[k] (quaternionOfFun (quaternionKernel k)) =
      quaternionDelta :=
  quaternionDistributionalRightDirac_iterate_quaternionKernel hk

/-- **[Bra76a, Theorem 4.1], p. 9**: Cauchy's formula, for `f` left-`(k)`-monogenic and `x` inside
the ball, `f(x) = ∫_{∂S} ∑_{j<k} (−1)ʲ g_{j+1}(u − x) dσ_u Dʲf(u)`; on the sphere `|u − c| = R`,
`u = c + Rω` and `dσ_u = R³ ω dσ(ω)`. -/
theorem theorem_4_1 {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f x = ∫ ω, R ^ 3 • ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (quaternionKernel (j + 1) (c + R • euclideanSpaceEquiv 4 ω - x) *
        quaternionPoint (euclideanSpaceEquiv 4 ω) *
          quaternionDirac^[j] f (c + R • euclideanSpaceEquiv 4 ω)) ∂sphereMeasure 4 :=
  eq_integral_sum_quaternionBallFlux hk hx hU hsub hf hD

/-- **[Bra76a, Corollary 4.1], p. 11**: a left-`(k)`-monogenic function is of class `C^∞`. -/
theorem corollary_4_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U :=
  contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD

/-- **[Bra76a, Theorem 5.1], p. 12**: the mean value theorem, for `f` left-`(k)`-monogenic near
the closed ball `B(a, t)`, `f(a) = (4/(t⁴ω₄)) ∫_{B(a,t)} ∑_{j<k} (−1)ʲ ((u₀ − a₀)ʲ/j!) Dʲf(u) du`,
`ω₄ = 2π²`. -/
theorem theorem_5_1 {k : ℕ} (hk : 0 < k) {a : EuclideanPoint 4} {t : ℝ} (ht : 0 < t)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall a t ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f a = (4 / (t ^ 4 * (2 * Real.pi ^ 2))) • ∫ u in euclideanBall a t,
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • (((u 0 - a 0) ^ j / j.factorial) • quaternionDirac^[j] f u) :=
  eq_smul_integral_sum hk ht hU hsub hf hD

/-- **[Bra76a, Lemma 7.1], p. 16**: for `P` left monogenic, `x₀ᵐP/m!` is left-`(m + 1)`-monogenic;
the paper states it for Fueter's homogeneous monogenic polynomials. -/
theorem lemma_7_1 {m : ℕ} {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (hD : ∀ x, quaternionDirac P x = 0) :
    quaternionDirac^[m + 1] (fun x => (x 0 ^ m / m.factorial) • P x) = 0 :=
  quaternionDirac_iterate_smul_eq_zero m hP hD

/-- **[Bra76a, Theorem 6.1], p. 14**: if `Qₙ` is a homogeneous left-`(k)`-monogenic polynomial of
degree `n` in an open neighbourhood `Ω` of the origin, then
`Qₙ(x) = ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) ∂^{n−m}DᵐQₙ/∂x_{l₁}⋯∂x_{l_{n−m}}`, with
Fueter's polynomials in `z_l = x_l − x₀e_l`. -/
theorem theorem_6_1 {n k : ℕ} (hkn : k ≤ n) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (h0 : (0 : EuclideanPoint 4) ∈ U)
    (hD : EqOn (quaternionDirac^[k] Q) 0 U) (x : EuclideanPoint 4) :
    Q x = ∑ m ∈ Finset.range k, ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] Q) x) :=
  eq_sum_fueterProduct_quaternionDirac_iterate (hkn.trans n.le_succ) hQ hh
    (quaternionDirac_iterate_eq_zero_of_eqOn_nhds hQ hh (hU.mem_nhds h0) hD) x

/-- **[Bra76a, Theorem 7.1], p. 17**: a homogeneous polynomial left-`(k)`-monogenic in an open
neighbourhood of the origin is left-`(k)`-monogenic in `ℝ⁴`. -/
theorem theorem_7_1 {n k : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (h0 : (0 : EuclideanPoint 4) ∈ U)
    (hD : EqOn (quaternionDirac^[k] Q) 0 U) (x : EuclideanPoint 4) :
    (quaternionDirac^[k] Q) x = 0 :=
  quaternionDirac_iterate_eq_zero_of_eqOn_nhds hQ hh (hU.mem_nhds h0) hD x

/-- **[Bra76a, Lemma 7.2], p. 17**: the basic polynomials `(x₀ᵐ/m!) P_{l₁…l_{n−m}}`, `m < k`,
`(l)` a combination with repetition of `{1, 2, 3}`, generate the right `ℍ`-space of the
homogeneous polynomials of degree `n` left-`(k)`-monogenic in an open neighbourhood of the origin. -/
theorem lemma_7_2 {n k : ℕ} (hk : k ≤ n + 1) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (h0 : (0 : EuclideanPoint 4) ∈ U)
    (hD : EqOn (quaternionDirac^[k] Q) 0 U) :
    ∃ a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ, ∀ x, Q x =
      ∑ m ∈ Finset.range k, ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        (x 0 ^ m / (m.factorial : ℝ)) • (fueterSym r x * a m r) :=
  exists_eq_sum_basic hk hQ hh (quaternionDirac_iterate_eq_zero_of_eqOn_nhds hQ hh (hU.mem_nhds h0) hD)

/-- **[Bra76a, Lemma 7.3], p. 18**: the basic polynomials are right-`ℍ`-free: if
`∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a_{m,(l)} = 0` in `ℝ⁴`, every `a_{m,(l)}` is `0`. -/
theorem lemma_7_3 {n k : ℕ} (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (h : ∀ x : EuclideanPoint 4, ∑ m ∈ Finset.range k,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        (x 0 ^ m / (m.factorial : ℝ)) • (fueterSym r x * a m r) = 0) :
    ∀ m < k, ∀ r : Fin (n - m) → Fin 3, Monotone r → a m r = 0 :=
  eq_zero_of_sum_basic_eq_zero a h

/-- **[Bra76a, Theorem 7.2], p. 18**: the basic polynomials are a basis of the right `ℍ`-space of
the homogeneous polynomials of degree `n` left-`(k)`-monogenic in an open neighbourhood of the
origin: each is a combination of them, with unique coefficients. -/
theorem theorem_7_2 {n k : ℕ} (hk : k ≤ n + 1) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (h0 : (0 : EuclideanPoint 4) ∈ U)
    (hD : EqOn (quaternionDirac^[k] Q) 0 U) :
    (∃ a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ, ∀ x, Q x =
      ∑ m ∈ Finset.range k, ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        (x 0 ^ m / (m.factorial : ℝ)) • (fueterSym r x * a m r)) ∧
    ∀ a b : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ,
      (∀ x, Q x = ∑ m ∈ Finset.range k,
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
          (x 0 ^ m / (m.factorial : ℝ)) • (fueterSym r x * a m r)) →
      (∀ x, Q x = ∑ m ∈ Finset.range k,
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
          (x 0 ^ m / (m.factorial : ℝ)) • (fueterSym r x * b m r)) →
      ∀ m < k, ∀ r : Fin (n - m) → Fin 3, Monotone r → a m r = b m r :=
  exists_eq_sum_basic_unique hk hQ hh
    (quaternionDirac_iterate_eq_zero_of_eqOn_nhds hQ hh (hU.mem_nhds h0) hD)

/-- **[Bra76a, Definition 8.1], p. 19**: `f` is analytic in an open `Ω`, its four components
`f_α` real-analytic there, iff (i) `f ∈ C^∞(Ω)` and (ii) for each compact `K ⊆ Ω` there are
constants `C₁(K)`, `C₂(K)` with `sup_K |∂ⁿf/∂x_{l₁}⋯∂x_{lₙ}| ≤ n! C₁(K) C₂(K)ⁿ` for all `n`. -/
theorem definition_8_1 {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ α : Fin 4, AnalyticOnNhd ℝ (fun x => quaternionTuple (f x) α) Ω) ↔
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C₁ C₂ : ℝ,
        ∀ (n : ℕ) (l : Fin n → Fin 4), ∀ x ∈ K,
          ‖iteratedFDeriv ℝ n f x fun i => standardBasisVector (l i)‖ ≤
            n.factorial * C₁ * C₂ ^ n :=
  analyticOnNhd_iff_components.symm.trans (analyticOnNhd_iff_norm_partial_le hΩ)

/-- **[Bra76a, §8], pp. 19–20**, the first Taylor expansion: if `f` is analytic in an open `Ω`
containing the origin, there is an open neighbourhood `Ω₀ ⊆ Ω` of the origin in which
`f(x) = ∑ₙ (1/n!) ∑_{l₁,…,lₙ=0}^{3} x_{l₁} ⋯ x_{lₙ} ∂ⁿf(0)/∂x_{l₁}⋯∂x_{lₙ}`, the multiple series
converging absolutely, and uniformly on the compact subsets of `Ω₀`. -/
theorem section_8_first_taylor {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) (h0 : (0 : EuclideanPoint 4) ∈ Ω) :
    ∃ Ω₀ : Set (EuclideanPoint 4), IsOpen Ω₀ ∧ 0 ∈ Ω₀ ∧ Ω₀ ⊆ Ω ∧
      (∀ x ∈ Ω₀, HasSum (fun n => ∑ l : Fin n → Fin 4,
        ((n.factorial : ℝ)⁻¹ * ∏ i, x (l i)) •
          iteratedFDeriv ℝ n f 0 fun i => standardBasisVector (l i)) (f x)) ∧
      (∀ x ∈ Ω₀, Summable fun s : Σ n : ℕ, Fin n → Fin 4 =>
        ‖((s.1.factorial : ℝ)⁻¹ * ∏ i, x (s.2 i)) •
          iteratedFDeriv ℝ s.1 f 0 fun i => standardBasisVector (s.2 i)‖) ∧
      TendstoLocallyUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ l : Fin n → Fin 4,
        ((n.factorial : ℝ)⁻¹ * ∏ i, x (l i)) •
          iteratedFDeriv ℝ n f 0 fun i => standardBasisVector (l i)) f Filter.atTop Ω₀ := by
  obtain ⟨r, hr, hsub, h1, h2, h3⟩ := exists_first_taylor_expansion hΩ hf h0
  simp only [sub_zero] at h1 h2 h3
  exact ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr, hsub, h1, h2, h3⟩

/-- **[Bra76a, Theorem 9.1 (i)], p. 21**: a left-`(k)`-monogenic function is real-analytic. -/
theorem theorem_9_1_i {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    AnalyticOnNhd ℝ f U :=
  analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero hU hf hD

/-- **[Bra76a, Theorem 9.1 (ii)], p. 21**: if `f` is left-`(k)`-monogenic in `Ω`, then for each
`a ∈ Ω` there is an open neighbourhood `Ω_a` of `a` in which
`f(x) = ∑ₙ ∑_{m<k} ∑_{(l)} ((x₀ − a₀)ᵐ/m!) P_{l₁…l_{n−m}}(x − a) ∂^{n−m}Dᵐf(a)/∂x_{l₁}⋯∂x_{l_{n−m}}`. -/
theorem theorem_9_1_ii {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U)
    {a : EuclideanPoint 4} (ha : a ∈ U) :
    ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ ∀ x ∈ V,
      HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
        ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
          (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
        (f x) :=
  have ⟨V, hV, hVo, haV⟩ := eventually_nhds_iff.1 (eventually_hasSum_fueterSeries hU hf hD ha)
  ⟨V, hVo, haV, hV⟩

/-- **[Bra76a, §6, p. 13]**, after Fueter: Fueter's polynomials
`P_{l₁…lₙ} = (1/n!) ∑_σ z_{l_{σ1}} ⋯ z_{l_{σn}}` are left monogenic in `ℝ⁴`. -/
theorem fueter_polynomial_monogenic {n : ℕ} (l : Fin n → Fin 3) (x : EuclideanPoint 4) :
    quaternionDirac (fun y => (n.factorial : ℝ)⁻¹ • fueterSym l y) x = 0 := by
  rw [quaternionDirac_const_smul _ (((contDiff_fueterSym l).differentiable (by simp)) x),
    quaternionDirac_fueterSym, smul_zero]

/-- **[Bra76a, Theorem 9.2], p. 24**: if for each point `a` of an open `Ω` there is an open
neighbourhood `Ω_a ⊆ Ω` of `a` in which `f` is represented by a uniformly convergent series
`∑ₙ ∑_{m<k} ∑_{(l)} c (x₀ − a₀)ᵐ P_{l₁…l_{n−m}}(x − a)`, then `f` is left-`(k)`-monogenic in `Ω`. -/
theorem theorem_9_2 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)}
    (h : ∀ a ∈ Ω, ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧
      ∃ c : (n : ℕ) → (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ,
        TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range k,
          ∑ s : Fin (n - m) → Fin 3,
            ((x 0 - a 0) ^ m / m.factorial) • (fueterSym s (x - a) * c n m s)) f Filter.atTop V) :
    ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω :=
  have h' := quaternionDirac_iterate_eqOn_zero_of_basic_series h
  ⟨h'.1.of_le (by exact_mod_cast le_top), h'.2⟩

/-- **[Bra76a, Remark after Theorem 9.2], p. 24**: the second Taylor expansion is unique: two
expansions of `f` in an open neighbourhood `Ω_a` of `a` in the basic polynomials
`((x₀ − a₀)ᵐ/m!) P_{l₁…l_{n−m}}(x − a)` have the same coefficients. -/
theorem remark_9_2 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    {V : Set (EuclideanPoint 4)} (hV : IsOpen V) (ha : a ∈ V)
    (c c' : (n : ℕ) → (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (hc : ∀ x ∈ V, HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        ((x 0 - a 0) ^ m / (m.factorial : ℝ)) • (fueterSym r (x - a) * c n m r)) (f x))
    (hc' : ∀ x ∈ V, HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        ((x 0 - a 0) ^ m / (m.factorial : ℝ)) • (fueterSym r (x - a) * c' n m r)) (f x)) :
    ∀ n, ∀ m < min k (n + 1), ∀ r : Fin (n - m) → Fin 3, Monotone r → c n m r = c' n m r :=
  basic_series_coeff_unique (hV.mem_nhds ha) c c' hc hc'

end CliffordAnalysis.Bra76a
