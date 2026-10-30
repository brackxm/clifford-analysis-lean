/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicQuaternion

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
(`FunctionTheory/PolymonogenicFundamentalSolution.lean`, `FunctionTheory/PolymonogenicCauchy.lean`,
`FunctionTheory/PolymonogenicMeanValue.lean`, `FunctionTheory/PolymonogenicCKRegularity.lean`);
`FunctionTheory/PolymonogenicQuaternion.lean` reads them back in `ℍ` through the corner
`ℍ ⊂ Cl_{0,3}` of `Euclidean/QuaternionCorner.lean`.

Where the formal statement departs from the paper:

* the paper's 4-chains and compact manifolds-with-boundary are balls `|y − c| < R`;
* §3 (ii), stated in the paper off the origin, is stated so, pointwise, and also as an identity of
  distributions on all of `ℝ⁴`, the form in which §3 uses it;
* §3 (i) is stated for every `k`;
* Lemma 7.1, which the paper states for Fueter's homogeneous monogenic polynomials, is stated for
  every smooth left monogenic `P` on `ℝ⁴`;
* the names `f`, `g` follow the paper, `f` on the left of `dσ`;
* not stated, because the library cannot yet express them in the paper's terms: Theorem 6.1 and
  §7's Lemmas 7.2–7.3 and Theorems 7.1–7.2, on `ℍ`-valued homogeneous polynomials and Fueter's
  polynomials in `z_l = x_l − x₀e_l`; and the Taylor expansions of §§8–9 (Definition 8.1,
  Theorem 9.1 (ii), Theorem 9.2).

Each declaration's docstring gives the page. This file is [Bra76a]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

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

/-- **[Bra76a, Theorem 9.1 (i)], p. 21**: a left-`(k)`-monogenic function is real-analytic. -/
theorem theorem_9_1_i {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    AnalyticOnNhd ℝ f U :=
  analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero hU hf hD

end CliffordAnalysis.Bra76a
