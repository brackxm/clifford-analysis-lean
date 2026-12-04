/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicDomainCauchy
public import CliffordAnalysis.FunctionTheory.CK.CKCauchyTransformMonogenic
public import CliffordAnalysis.Polynomial.CliffordRieszRepresentation

/-!
# [DB79]: Regular solutions at infinity of a generalized Cauchy–Riemann operator

R. Delanghe and F. Brackx, "Regular solutions at infinity of a generalized Cauchy–Riemann
operator," *Simon Stevin* 53(1–2), 13–30, 1979.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `A = Cl_{0,n}` (`EuclideanCliffordAlgebra n`), with
the trace `τ(λ) = 2ⁿ[λ]₀` (`cliffordTrace`) and the basis `e_A` (`euclideanCliffordMonomial`);
`D = ∑_{i=0}^m eᵢ ∂/∂xᵢ`, `e₀ = 1`, on `ℝ^{m+1}` acting on the left (`ckPointDirac`) and on the right
(`ckPointRightDirac`) of `A`-valued functions, read in coordinates (`euclideanCliffordCoordinateEquiv`);
`E_k(x) = (1/ω_{m+1}) (x̄/|x|^{m+1}) x₀^{k−1}/(k−1)!` (`ckPolyFundamentalSolution n (k − 1)`);
`𝓓(Ω;A) = ∏_{A ∈ PN} 𝓓(Ω;ℝ)` (`CliffordFamily n 𝓓(Ω, ℝ)`); a left (right) `A`-distribution is
`⟨T, ψ⟩ = ∑_A e_A T(ψ_A)` (`ckLeftForm T`, on the right `ckRightForm T`) for a distribution `T`
with values in the coordinates of `A` (`CKDistribution` in `ℝ^{m+1}`), which Proposition 2.1
identifies with them (`definition_2_1`), with `D` and `·D` (`ckDistributionalDirac`,
`ckDistributionalRightDirac`, Definition 3.1); the convolution of left (right) `A`-distributions
`S ∗ T = ∑_B S_B ∗ e_B T` (`ckConvLeft`, on the right `ckConvRight`), through the convolution of
real distributions `distConv` (`ClassicalAnalysis/DistributionTheory/CompactConvolution.lean`);
the functions regular at infinity through their extensions (`IsCKRegularAtInfinityADist`) and
`M̃_k(Ω; A)` (`ckRegularAtInfinitySet (k − 1) Ω`).

Where the formal statement departs from the paper:

* `m = n`: the functions live on `ℝ^{n+1}` and `D` has all `n + 1` terms, as in the library's CK
  setting; the paper's `k ≥ 1` is `k + 1`, so `E_k` is `g_{k+1}` (`ckPolyFundamentalSolution n k`);
* in Proposition 1.1 the unitary left `A`-module `X` is a left `Cl_{0,n}`-module over `ℝ`; a
  proper system of seminorms is read through the bound `p(e_A f) ≤ K p(f)` it implies, and
  "bounded" for `T⁽ˡ⁾` is `|T⁽ˡ⁾f|₀² ≤ (C p(f))²` for one `p`, as in [BDS82, 2.9]
  (`Polynomial/CliffordFunctionals.lean`, where the library proves it as [BDS82, 2.8–2.9]);
* the `(m+1)`-chain `C` of Propositions 3.1–3.2 is a closed Euclidean ball, as in
  `FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`;
* (3.1) and (3.2) are one statement, a left and a right `A`-distribution being the same
  `CKDistribution`;
* in Definition 3.2 (i) a left `A`-distribution `T` in `ℝ^{m+1}` extends `f` when it coincides with
  `f` off a compact set containing `∁Ω` (`IsCKExtensionAtInfinity`), the reading the proofs of
  Theorems 3.1 and 4.2 use ("`(fψ)⁽ˡ⁾` … is an extension of `f` to `K₁`", p. 28, `fψ` being `f` only
  off `K₁`); read as `T = f` in all of `Ω`, the definition would hold vacuously for an `f` that has
  no such extension (one growing too fast at `∂Ω`), and when one exists the two readings agree
  (`isCKRegularAtInfinityADist_iff_of_isCKExtensionOn`); `E_k ∗ DᵏT = T` includes that `DᵏT` has
  compact support, as Definition 2.2 requires; both agree with the reading on the smooth extensions
  `ψf`, `ψ` smooth, vanishing near `∁Ω` and equal to `1` off a compact set, `ψf = g_{k+1} ∗ D^{k+1}(ψf)`
  pointwise (`definition_3_2_smooth`);
* `M_k(Ω; A)` is the set of the functions of class `C^{k+1}` in `Ω` with `D^{k+1}f = 0` there; "a
  right `A`-submodule" is read as containing `0` and closed under sums and right multiplication by
  constants;
* in Theorem 4.1 `f ∈ C_{k+1}(Ω)` is enough for the representation on `K`, and `x ∈ K` is a point
  where `ψ(x) = 1`; in Theorem 4.2 the condition `K ⊆ ω ⊆ K̊₁` is not needed;
* in the Corollaries of Theorems 4.1–4.2 the closed neighbourhood `K_η` of `K`, over whose boundary
  the paper integrates, is the closure `{ρ ≤ 0}` of the inner domain of a smooth domain
  (`SmoothDomain`, `domainInner`), with `K` inside it, so `∁K_η` is its outer domain
  (`domainOuter`); `dσ_t` is `ν̃ dS`, `ν̃ = ν₀ + ∑ νᵢ₊₁ eᵢ` the paravector of the outward unit normal
  and `dS` the surface measure (`ckBoundaryFlux`);
* the Cauchy transforms "considered as left and right `A`-distributions" (p. 28) are the
  convolutions `E_k ∗ μ⁽ˡ⁾` and `μ⁽ʳ⁾ ∗ E_k` of Definition 2.2;
* in Theorem 4.3 the `A`-valued measure `μ = ∑_B μ_B e_B` with compact support has real measures
  `μ_B = μ_B⁺ − μ_B⁻`, differences of finite measures carried by a compact set; `μ = 0` is
  `μ_B⁺ = μ_B⁻` for every `B`, and the left Cauchy transform is
  `E_k ∗ μ(x) = ∑_B ∫ E_k(x − t) e_B dμ_B(t)`, the right one
  `μ ∗ E_k(x) = ∑_B e_B ∫ E_k(x − t) dμ_B(t)`;
* Theorem 3.1 is stated for `m ≥ 1`, which the convergence of the derivatives uses; "closed" is
  closed under the uniform convergence on compact sets, and "hence a right Fréchet `A`-module" is
  read as completeness for it (`theorem_3_1_complete`), the topology being metrizable;
* in §2 the spaces `C₀(K;A)`, `𝓓(K;A)`, `𝓓(Ω;A)` are the products `∏_{A ∈ PN} Y` with the product
  topology, and a left (right) `A`-linear functional is bounded when its coordinates are continuous;
  Proposition 2.1 is stated for any real topological vector space `Y`; the support of an
  `A`-distribution is that of its coordinates, `[f]` is the complement of the largest open set on
  which `f = 0` a.e., and the real measures `μ_B` are differences `μ_B⁺ − μ_B⁻` of locally finite
  measures, `[μ_B]` their supports as distributions;
* Proposition 2.2 is stated on a compact metrizable `K` with `A`-valued signed measures, as
  [BDS82, 3.3] in `Polynomial/CliffordRieszRepresentation.lean`, for left `A`-linear functionals;
* the derivative `∂^α` of the Remark of §2 is taken along the directions of the multi-index,
  `αᵢ` times `eᵢ`;
* Definition 2.2 (i) is stated as `⟨S ∗ T, φ⟩ = ⟨T, G⟩` for the family of test functions `G`
  equal to `y ↦ ⟨S_x, φ(x + y)⟩` if `S` has compact support, and to `y ↦ χ(y)⟨S_x, φ(x + y)⟩`,
  `χ = 1` near `[T]`, if `T` has; Definition 2.2 (ii) is the definition of `ckConvRight` on the
  real test functions;
* Remark 1 of §2 is stated for `m ≥ 2`; Remark 4 for `g` integrable with compact support, so that
  Definition 2.2 applies, `f ∗ g ∈ L₁^{loc}` being proved;
* in Proposition 3.3 (iv) `T₁ ∗ T₂` is a solution off the compact set `K + [T₂]`; in
  Proposition 3.4 the convergence is in the topology of `𝓓'(ℝ^{m+1};A)` (compact convergence),
  weaker than the strong one;
* the Cauchy transforms of p. 28 are read in coordinates, with `μ` as in Theorem 4.3; "functions in
  `L₁^{loc}(ℝ^{m+1}; A)`" is local integrability of the coordinates together with the equality of
  the convolutions of Definition 2.2 with the distributions of these functions; "left (right)
  `(k)`-monogenic in `∁[μ]`" is read on the `L₁^{loc}` class, for `m ≥ 1` (Weyl's lemma for `Dᵏ`):
  the transform agrees a.e. in `∁[μ]` with a `C^∞` function `v` there with `Dᵏv = 0` (`vDᵏ = 0`)
  (`section_4_cauchy_transform_monogenic`) — pointwise, at a point of `∁[μ]` charged by `μ_B⁺` and
  `μ_B⁻` alike, the two integrals need not converge — and off any compact set carrying the `μ_B^±`
  the transform itself is `C^∞` and `(k)`-monogenic (`section_4_cauchy_transform_monogenic_compl`).

Each declaration's docstring gives the page. This file is [DB79]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Distributions Pointwise

open ClassicalAnalysis

namespace CliffordAnalysis.DB79

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[DB79, Proposition 1.1], p. 15**, first part: if `T⁽ˡ⁾` is a left `A`-linear functional on
`X`, then for each `A ∈ PN`, `τ_{e_A} T⁽ˡ⁾ = T_A` is a real linear functional on `X`. -/
theorem proposition_1_1_i {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X]
    [Module ℝ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (s : Finset (Fin n)) :
    ∃ T' : X →ₗ[ℝ] ℝ, ∀ f, T' f = cliffordTrace n (euclideanCliffordMonomial n s * T f) :=
  ⟨traceFunctional s T, traceFunctional_apply s T⟩

/-- **[DB79, Proposition 1.1], p. 15**, converse: if `T` is a real linear functional on `X`, there
exists a unique sequence `(T_A⁽ˡ⁾)_{A∈PN}` of left `A`-linear functionals on `X` such that for each
`A ∈ PN`, `τ_{e_A} T_A⁽ˡ⁾ = T`. -/
theorem proposition_1_1_ii {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X]
    [Module ℝ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (T : X →ₗ[ℝ] ℝ) (s : Finset (Fin n)) :
    ∃! T' : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
      ∀ f, cliffordTrace n (euclideanCliffordMonomial n s * T' f) = T f :=
  existsUnique_traceFunctional_eq s T

/-- **[DB79, Proposition 1.1], p. 15**: `T⁽ˡ⁾ = 0` iff `τ_{e_A} T⁽ˡ⁾ = 0` for some `A ∈ PN`. -/
theorem proposition_1_1_iii {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X]
    [Module ℝ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    T = 0 ↔ ∃ s : Finset (Fin n), traceFunctional s T = 0 :=
  eq_zero_iff_exists_traceFunctional_eq_zero T

/-- **[DB79, Proposition 1.1], p. 15**, last part: if `X` is provided with a proper system of
seminorms `P`, then `T⁽ˡ⁾` is bounded iff `τ_{e_A} T⁽ˡ⁾` is bounded for some `A ∈ PN`. -/
theorem proposition_1_1_iv {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X]
    [Module ℝ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] (P : Set (Seminorm ℝ X))
    {K : ℝ} (hK : 0 ≤ K) (hP : ∀ p ∈ P, ∀ s f, p (euclideanCliffordMonomial n s • f) ≤ K * p f)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    (∃ p ∈ P, ∃ C : ℝ, ∀ f, cliffordInnerZero n (T f) (T f) ≤ (C * p f) ^ 2) ↔
      ∃ s : Finset (Fin n), ∃ p ∈ P, ∃ C : ℝ, ∀ f, |traceFunctional s T f| ≤ C * p f :=
  exists_bounded_iff_exists_traceFunctional_bounded P hK hP T

/-- **[DB79, §3 (i)], p. 21**: `E_k ∈ C_∞(ℝ^{m+1} ∖ {0}; A)`. -/
theorem section_3_i (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckPolyFundamentalSolution n k x)) {x | x ≠ 0} :=
  contDiffOn_ckPolyFundamentalSolution k

/-- **[DB79, §3 (ii)], p. 21**: in `ℝ^{m+1} ∖ {0}`, `DʲE_k = E_kDʲ = E_{k−j}` (`0 < j < k`). -/
theorem section_3_ii (k j : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[j] (ckPolyFundamentalSolution n (k + j))) x = ckPolyFundamentalSolution n k x ∧
      (ckPointRightDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x :=
  ⟨ckPointDirac_iterate_ckPolyFundamentalSolution j k hx,
    ckPointRightDirac_iterate_ckPolyFundamentalSolution j k hx⟩

/-- **[DB79, §3 (ii)], p. 21**: in `ℝ^{m+1} ∖ {0}`, `DᵏE_k = E_kDᵏ = 0`. -/
theorem section_3_ii_self (k : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 ∧
      (ckPointRightDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 :=
  ⟨ckPointDirac_iterate_ckPolyFundamentalSolution_self k hx,
    ckPointRightDirac_iterate_ckPolyFundamentalSolution_self k hx⟩

/-- **[DB79, §3 (iii)], p. 21**: `E_k ∈ L₁^{loc}(ℝ^{m+1}; A)`. -/
theorem section_3_iii (k : ℕ) :
    LocallyIntegrable (fun x => 𝔈 n (ckPolyFundamentalSolution n k x)) :=
  locallyIntegrable_ckPolyFundamentalSolution k

/-- **[DB79, Definition 3.1], p. 22**: for a left `A`-distribution `T`,
`⟨DT, φ⟩ = −⟨T, ∂φ/∂x₀⟩ − ∑ᵢ eᵢ⟨T, ∂φ/∂xᵢ⟩`. -/
theorem definition_3_1 (T : CKDistribution n) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckDistributionalDirac n T φ =
      -T (TestFunction.lineDerivCLM ℝ (standardBasisVector 0) φ) +
        ∑ i : Fin n, cliffordGeneratorCoordinateMap n i
          (-T (TestFunction.lineDerivCLM ℝ (standardBasisVector i.succ) φ)) :=
  ckDistributionalDiracWith_apply _ T φ

/-- **[DB79, (3.1)–(3.2)], p. 23**: `DᵏE_k = δ` and `E_kDᵏ = δ`: `E_k` is a fundamental solution
of `Dᵏ`, on the left and on the right. -/
theorem equation_3_1 (k : ℕ) :
    (ckDistributionalDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) = ckDelta n ∧
      (ckDistributionalRightDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) =
        ckDelta n :=
  ⟨ckDistributionalDirac_iterate_ckPolyFundamentalSolution k,
    ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution k⟩

/-- **[DB79, Proposition 3.1], p. 23** (Stokes), on a ball: for `f`, `g ∈ C₁(Ω; A)`,
`∫_{∂C} f dσ g = ∫_C (fD·g + f·Dg) dx^{m+1}`. -/
theorem proposition_3_1 {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) Ω) (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) Ω) :
    ckBallFlux c R f g = ∫ y in euclideanBall c R,
      𝔈 n (ckPointRightDirac f y * g y + f y * ckPointDirac g y) :=
  ckBallFlux_eq_integral hR hΩ hsub hf hg

/-- **[DB79, Proposition 3.2], p. 23** (Green's identity), on a ball: for `f`, `g ∈ C_k(Ω; A)`,
`∫_{∂C} ∑_{j<k} (−1)ʲ fD^{k−1−j} dσ Dʲg = ∫_C (fDᵏ·g + (−1)^{k−1} f·Dᵏg) dx^{m+1}`. -/
theorem proposition_3_2 (k : ℕ) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)) Ω) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (ckPointRightDirac^[k - j] f) (ckPointDirac^[j] g) =
      (∫ y in euclideanBall c R, 𝔈 n (ckPointRightDirac^[k + 1] f y * g y)) +
        (-1 : ℝ) ^ k • ∫ y in euclideanBall c R, 𝔈 n (f y * ckPointDirac^[k + 1] g y) :=
  sum_ckBallFlux_eq_integral k hR hΩ hsub hf hg

/-- **[DB79, Definition 3.2 (i)], p. 24**: `f`, left `(k)`-monogenic in `Ω` with `∁Ω` compact, is
regular at infinity with respect to `E_k` iff `E_k ∗ DᵏT = T` for each left `A`-distribution `T`
in `ℝ^{m+1}` which extends `f`. -/
theorem definition_3_2 (k : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKRegularAtInfinityADist k f Ω ↔ ∀ T : CKDistribution n,
      (∃ K, IsCompact K ∧ Ωᶜ ⊆ K ∧ ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Kᶜ →
        T φ = ∫ x, φ x • 𝔈 n (f x)) →
      IsCompact (Distribution.dsupport ((ckDistributionalDirac n)^[k + 1] T)) ∧
        ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k))
          ((ckDistributionalDirac n)^[k + 1] T) = T :=
  Iff.rfl

/-- **[DB79, Definition 3.2 (i)], p. 24**, on the smooth extensions: for `f` left `(k)`-monogenic in
the open `Ω` with `∁Ω` compact, `E_k ∗ DᵏT = T` for each extension `T` iff `fψ = E_k ∗ Dᵏ(fψ)` for
each smooth `ψ` vanishing near `∁Ω` and equal to `1` off a compact set. -/
theorem definition_3_2_smooth {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) :
    IsCKRegularAtInfinityADist k f Ω ↔
      ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω →
        HasCompactSupport (fun y => 1 - ψ y) → ∀ x, 𝔈 n (ψ x • f x) =
          ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
            ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  isCKRegularAtInfinityADist_iff hΩ hΩc hf hD

/-- **[DB79, Definition 3.3], p. 25**: `M̃_k(Ω; A)` is the set of all left `(k)`-monogenic functions
in `Ω` which are regular at infinity with respect to `E_k`. -/
theorem definition_3_3 (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    ckRegularAtInfinitySet k Ω = {f | ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧
      EqOn (ckPointDirac^[k + 1] f) 0 Ω ∧ IsCKRegularAtInfinityADist k f Ω} :=
  rfl

/-- **[DB79, §3], p. 25**: `M̃_k(Ω; A)` is a right `A`-submodule of `M_k(Ω; A)`. -/
theorem section_3_submodule {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsCompact Ωᶜ) :
    ckRegularAtInfinitySet k Ω ⊆ {f | ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧
      EqOn (ckPointDirac^[k + 1] f) 0 Ω} ∧ 0 ∈ ckRegularAtInfinitySet k Ω ∧
      (∀ f ∈ ckRegularAtInfinitySet k Ω, ∀ g ∈ ckRegularAtInfinitySet k Ω,
        f + g ∈ ckRegularAtInfinitySet k Ω) ∧
      ∀ f ∈ ckRegularAtInfinitySet k Ω, ∀ c : EuclideanCliffordAlgebra n,
        (fun y => f y * c) ∈ ckRegularAtInfinitySet k Ω :=
  ckRegularAtInfinitySet_rightSubmodule hΩ hΩc

/-- **[DB79, §3, Remark], p. 26**: the only left `(k)`-monogenic function in `ℝ^{m+1}` which is
regular at infinity with respect to `E_k` is the zero function, i.e. `M̃_k(ℝ^{m+1}; A) = {0}`. -/
theorem remark_3 (k : ℕ) :
    ckRegularAtInfinitySet k (univ : Set (EuclideanPoint (n + 1))) = {0} :=
  ckRegularAtInfinitySet_univ

/-- **[DB79, Theorem 3.1], p. 25**: `M̃_k(Ω; A)` is a closed submodule of `M_k(Ω; A)`: a limit,
uniformly on the compact subsets of `Ω`, of elements of `M̃_k(Ω; A)`, in `M_k(Ω; A)`, is in
`M̃_k(Ω; A)`. -/
theorem theorem_3_1 (hn : 1 ≤ n) {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsCompact Ωᶜ) {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, F j ∈ ckRegularAtInfinitySet k Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω) :
    f ∈ ckRegularAtInfinitySet k Ω :=
  mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn hn hΩ hΩc hF hf hlim

/-- **[DB79, Theorem 3.1], p. 25**, "and hence a right Fréchet `A`-module": `M̃_k(Ω; A)` is complete,
a sequence in it, uniformly Cauchy on the compact subsets of `Ω`, converging uniformly on them to an
element of `M̃_k(Ω; A)`. -/
theorem theorem_3_1_complete (hn : 1 ≤ n) {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, F j ∈ ckRegularAtInfinitySet k Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun j y => 𝔈 n (F j y)) atTop K) :
    ∃ f ∈ ckRegularAtInfinitySet k Ω,
      TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω :=
  exists_limit_mem_ckRegularAtInfinitySet hn hΩ hΩc hF hC

/-- **[DB79, Theorem 4.1], p. 27** (representation formula on a compact set): for `f` left
`(k)`-monogenic in `Ω` and `ψ ∈ D(Ω; ℝ)` equal to `1` at `x ∈ K`,
`f(x) = ∫_Ω E_k(x − t) Dᵏ(fψ)(t) dt^{m+1}`. -/
theorem theorem_4_1 (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) {ψ : EuclideanPoint (n + 1) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  ckCoords_eq_integral_smul_cutoff k hΩ hf hψ hψc hψΩ hx

/-- **[DB79, Corollary of Theorem 4.1], p. 27** (Cauchy's formula on compact sets): for `f`
left `(k)`-monogenic in `Ω`, `K ⊆ Ω` compact and `K_η` a closed neighbourhood of `K` with
`K ⊆ K̊_η ⊆ K_η ⊆ Ω`, for `x ∈ K`,
`f(x) = ∫_{∂K_η} ∑_{j<k} (−1)ʲ E_{j+1}(t − x) dσ_t Dʲf(t)`. -/
theorem corollary_4_1 (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) {K : Set (EuclideanPoint (n + 1))}
    (_hK : IsCompact K) (D : SmoothDomain (n + 1)) (hKD : K ⊆ domainInner D)
    (hDΩ : closure (domainInner D) ⊆ Ω) {x : EuclideanPoint (n + 1)} (hx : x ∈ K) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
      ckBoundaryFlux D (fun t => ckPolyFundamentalSolution n j (t - x)) (ckPointDirac^[j] f) :=
  ckCoords_eq_sum_ckBoundaryFlux D k (hKD hx) hΩ hDΩ hf hD

/-- **[DB79, Theorem 4.2], pp. 27–28** (representation formula outside a compact set): for `K`
compact, `f ∈ M̃_k(∁K; A)` and `ψ` smooth, `0` in an open neighbourhood `ω` of `K` (`W`) and `1` in `∁K₁`,
`K₁` compact, `f(x) = ∫ E_k(x − t) Dᵏ(fψ)(t) dt^{m+1}` for `x ∈ ∁K₁`. -/
theorem theorem_4_2 {k : ℕ} {K K₁ W : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hW : IsOpen W) (hKW : K ⊆ W)
    (hψW : EqOn ψ 0 W) (hK₁ : IsCompact K₁) (hψK₁ : EqOn ψ 1 K₁ᶜ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ K₁ᶜ) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl hK hf hψ hW hKW hψW hK₁ hψK₁ hx

/-- **[DB79, Corollary of Theorem 4.2], p. 28** (Cauchy's formula outside a compact set): for `K`
compact, `f ∈ M̃_k(∁K; A)` and `K_η` a closed neighbourhood of `K`, for `x ∈ ∁K_η`,
`f(x) = ∫_{∂K_η} ∑_{j<k} (−1)^{j+1} E_{j+1}(t − x) dσ_t Dʲf(t)`. -/
theorem corollary_4_2 (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    (D : SmoothDomain (n + 1)) (hKD : K ⊆ domainInner D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) •
      ckBoundaryFlux D (fun t => ckPolyFundamentalSolution n j (t - x)) (ckPointDirac^[j] f) :=
  ckCoords_eq_sum_ckBoundaryFlux_of_mem_ckRegularAtInfinitySet D k hK hKD hf hx

/-- **[DB79, §4], p. 28**: for an `A`-valued measure `μ` with compact support, `E_k ∗ μ` and
`μ ∗ E_k`, considered as left and right `A`-distributions, are regular at infinity with respect to
`E_k`. -/
theorem section_4_cauchy_transform_regular (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    (hc : ∃ K, IsCompact K ∧ ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    IsCKRegularAtInfinityDist k
        (ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k))
          (ckOfMeasures (euclideanOpens (n + 1)) μp μm)) ∧
      IsCKRegularAtInfinityDistRight k
        (ckConvRight (ckOfMeasures (euclideanOpens (n + 1)) μp μm)
          (ckOfFun (ckPolyFundamentalSolution n k))) :=
  let h := isCKRegularAtInfinityDist_ckCauchyTransform k μp μm hc.choose_spec.1 hc.choose_spec.2
  ⟨h.1.2, h.2⟩

/-- **[DB79, §4], p. 28**: for an `A`-valued measure `μ` with compact support, the convolution
`E_k ∗ μ` is a function in `L₁^{loc}(ℝ^{m+1}; A)`, namely `E_k ∗ μ(x) = ∫ E_k(x − t) dμ(t)`. -/
theorem section_4_cauchy_transform_locallyIntegrable (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    (hc : ∃ K, IsCompact K ∧ ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    LocallyIntegrable (fun x => ∑ B, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n B) ∂μp B) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μm B)) ∧
    ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k))
        (ckOfMeasures (euclideanOpens (n + 1)) μp μm) =
      ckOfFun (fun x => (𝔈 n).symm (∑ B, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n B) ∂μp B) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μm B))) := by
  obtain ⟨K, hK, hKs⟩ := hc
  exact ckConvLeft_ckFundDist_ckOfMeasures μp μm k hK hKs

/-- **[DB79, §4], p. 28**: for an `A`-valued measure `μ` with compact support, the convolution
`μ ∗ E_k` is a function in `L₁^{loc}(ℝ^{m+1}; A)`, namely `μ ∗ E_k(x) = ∫ dμ(t) E_k(x − t)`. -/
theorem section_4_cauchy_transform_right_locallyIntegrable (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    (hc : ∃ K, IsCompact K ∧ ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    LocallyIntegrable (fun x => ∑ B, ((∫ t, 𝔈 n (euclideanCliffordMonomial n B *
        ckPolyFundamentalSolution n k (x - t)) ∂μp B) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μm B)) ∧
    ckConvRight (ckOfMeasures (euclideanOpens (n + 1)) μp μm)
        (ckOfFun (ckPolyFundamentalSolution n k)) =
      ckOfFun (fun x => (𝔈 n).symm (∑ B, ((∫ t, 𝔈 n (euclideanCliffordMonomial n B *
        ckPolyFundamentalSolution n k (x - t)) ∂μp B) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μm B))) := by
  obtain ⟨K, hK, hKs⟩ := hc
  exact ckConvRight_ckOfMeasures_ckFundDist μp μm k hK hKs

/-- **[DB79, §4], pp. 28–29**: `E_k ∗ μ` is left `(k)`-monogenic in `∁[μ]`: it agrees a.e. in
`∁[μ]` with a function `v` of class `C^∞` there with `Dᵏv = 0`. -/
theorem section_4_cauchy_transform_monogenic (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    (hc : ∃ K, IsCompact K ∧ ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x))
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      EqOn (ckPointDirac^[k + 1] v) 0
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      (fun x => ∑ B, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n B) ∂μp B) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μm B)) =ᵐ[
        volume.restrict (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ]
        fun x => 𝔈 n (v x) := by
  obtain ⟨K, hK, hKs⟩ := hc
  exact exists_ae_eq_ckCauchyTransform μp μm hn k hK hKs

/-- **[DB79, §4], pp. 28–29**: `μ ∗ E_k` is right `(k)`-monogenic in `∁[μ]`: it agrees a.e. in
`∁[μ]` with a function `v` of class `C^∞` there with `vDᵏ = 0`. -/
theorem section_4_cauchy_transform_right_monogenic (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    (hc : ∃ K, IsCompact K ∧ ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x))
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] v) 0
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      (fun x => ∑ B, ((∫ t, 𝔈 n (euclideanCliffordMonomial n B *
        ckPolyFundamentalSolution n k (x - t)) ∂μp B) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μm B)) =ᵐ[
        volume.restrict (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ]
        fun x => 𝔈 n (v x) := by
  obtain ⟨K, hK, hKs⟩ := hc
  exact exists_ae_eq_ckCauchyTransformRight μp μm hn k hK hKs

/-- **[DB79, §4], pp. 28–29**, off a compact set `K` carrying `μ`: there `E_k ∗ μ` itself is
of class `C^∞` and left `(k)`-monogenic. -/
theorem section_4_cauchy_transform_monogenic_compl (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    ContDiffOn ℝ ∞ (fun x => ∑ B, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n B) ∂μp B) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μm B)) Kᶜ ∧
    EqOn (ckPointDirac^[k + 1] fun x => (𝔈 n).symm (∑ B, ((∫ t, 𝔈 n
        (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μp B) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n B) ∂μm B)))
      0 Kᶜ :=
  ckCauchyTransform_monogenic_compl μp μm hn k hK hKs

/-- **[DB79, §4], pp. 28–29**, off a compact set `K` carrying `μ`: there `μ ∗ E_k` itself is
of class `C^∞` and right `(k)`-monogenic. -/
theorem section_4_cauchy_transform_right_monogenic_compl (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    ContDiffOn ℝ ∞ (fun x => ∑ B, ((∫ t, 𝔈 n (euclideanCliffordMonomial n B *
        ckPolyFundamentalSolution n k (x - t)) ∂μp B) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μm B)) Kᶜ ∧
    EqOn (ckPointRightDirac^[k + 1] fun x => (𝔈 n).symm (∑ B, ((∫ t, 𝔈 n
        (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μp B) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n B * ckPolyFundamentalSolution n k (x - t)) ∂μm B)))
      0 Kᶜ :=
  ckCauchyTransformRight_monogenic_compl μp μm hn k hK hKs

/-- **[DB79, Theorem 4.3], p. 29**: an `A`-valued measure `μ` with compact support is `0` iff its
left Cauchy transform `E_k ∗ μ` is `0` almost everywhere in `ℝ^{m+1}`. -/
theorem theorem_4_3 (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    (hc : ∃ K, IsCompact K ∧ ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ s, μp s = μm s) ↔ ∀ᵐ x, ∑ s, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n s) ∂μp s) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂μm s) = 0 :=
  eq_iff_ae_ckCauchyTransform_eq_zero k μp μm hc

/-- **[DB79, Theorem 4.3], p. 29**, on the right: `μ = 0` iff its right Cauchy transform
`μ ∗ E_k(x) = ∑_B e_B ∫ E_k(x − t) dμ_B(t)` is `0` almost everywhere in `ℝ^{m+1}`. -/
theorem theorem_4_3_right (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    (hc : ∃ K, IsCompact K ∧ ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ s, μp s = μm s) ↔ ∀ᵐ x, ∑ s, ((∫ t, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂μp s) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) ∂μm s) = 0 :=
  eq_iff_ae_ckCauchyTransformRight_eq_zero k μp μm hc


/-! ## §2: `A`-distributions -/

/-- **[DB79, Proposition 2.1], p. 17**: a bounded left `A`-linear functional `T⁽ˡ⁾` on
`X = ∏_{A ∈ PN} Y` is `T⁽ˡ⁾(φ) = ∑_{A,B} e_A e_B T_B(φ_A)` for a unique sequence `(T_B)_{B ∈ PN}`
of bounded real linear functionals on `Y`. -/
theorem proposition_2_1 {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (T : CliffordFamily n Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT : ∀ C, Continuous fun ψ => (euclideanCliffordBasis n).repr (T ψ) C) :
    ∃! Tb : Finset (Fin n) → Y →L[ℝ] ℝ, ∀ φ, T φ = ∑ A, ∑ B,
      Tb B (CliffordFamily.comp φ A) • (euclideanCliffordBasis n A * euclideanCliffordBasis n B) :=
  existsUnique_eq_sum_of_leftLinear T hT

/-- **[DB79, Proposition 2.1], p. 17**, converse: for a sequence `(T_B)_{B ∈ PN}` of bounded real
linear functionals on `Y`, `T⁽ˡ⁾(φ) = ∑_{A,B} e_A e_B T_B(φ_A)` is a bounded left `A`-linear
functional on `X`. -/
theorem proposition_2_1_converse {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (Tb : Finset (Fin n) → Y →L[ℝ] ℝ) :
    ∃ T : CliffordFamily n Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
      (∀ C, Continuous fun ψ => (euclideanCliffordBasis n).repr (T ψ) C) ∧
      ∀ φ, T φ = ∑ A, ∑ B,
        Tb B (CliffordFamily.comp φ A) • (euclideanCliffordBasis n A * euclideanCliffordBasis n B) :=
  exists_leftLinear_eq_sum Tb

/-- **[DB79, Proposition 2.1], p. 17**, for right `A`-linear functionals:
`T⁽ʳ⁾(φ) = ∑_{A,B} T_B(φ_A) e_B e_A` for a unique `(T_B)_{B ∈ PN}`. -/
theorem proposition_2_1_right {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (T : CliffordFamily n Y →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (hT : ∀ C, Continuous fun ψ => (euclideanCliffordBasis n).repr (T ψ) C) :
    ∃! Tb : Finset (Fin n) → Y →L[ℝ] ℝ, ∀ φ, T φ = ∑ A, ∑ B,
      Tb B (CliffordFamily.comp φ A) • (euclideanCliffordBasis n B * euclideanCliffordBasis n A) :=
  existsUnique_eq_sum_of_rightLinear T hT

/-- **[DB79, Proposition 2.1], p. 17**, converse, on the right. -/
theorem proposition_2_1_right_converse {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] (Tb : Finset (Fin n) → Y →L[ℝ] ℝ) :
    ∃ T : CliffordFamily n Y →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n,
      (∀ C, Continuous fun ψ => (euclideanCliffordBasis n).repr (T ψ) C) ∧
      ∀ φ, T φ = ∑ A, ∑ B,
        Tb B (CliffordFamily.comp φ A) • (euclideanCliffordBasis n B * euclideanCliffordBasis n A) :=
  exists_rightLinear_eq_sum Tb

/-- **[DB79, Definition 2.1], p. 18**: a left `A`-distribution in `Ω` (a bounded left `A`-linear
functional on `𝓓(Ω;A)`) is `⟨T, ·⟩` for exactly one distribution `T` with values in `A`. -/
theorem definition_2_1 {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (T' : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT' : IsLeftADistribution T') :
    ∃! T : 𝓓'(Ω, EuclideanCliffordCoordinates n), ckLeftForm T = T' :=
  existsUnique_ckLeftForm_eq T' hT'

/-- **[DB79, Definition 2.1], p. 18**, right `A`-distributions. -/
theorem definition_2_1_right {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (T' : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      EuclideanCliffordAlgebra n) (hT' : IsRightADistribution T') :
    ∃! T : 𝓓'(Ω, EuclideanCliffordCoordinates n), ckRightForm T = T' :=
  existsUnique_ckRightForm_eq T' hT'

/-- **[DB79, §2], p. 18**: for `ψ = ∑_A e_A ψ_A ∈ 𝓓(Ω;A)`, `[ψ] = ⋃_A [ψ_A]`. -/
theorem section_2_support {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    tsupport (familyFun ψ) = ⋃ A, tsupport ⇑(CliffordFamily.comp ψ A : 𝓓(Ω, ℝ)) :=
  tsupport_familyFun ψ

/-- **[DB79, §2], p. 18**: `[T⁽ˡ⁾] = ⋃_B [τ_{e_B} T⁽ˡ⁾]`. -/
theorem section_2_support_trace {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    Distribution.dsupport T = ⋃ B, Distribution.dsupport (fun φ : 𝓓(Ω, ℝ) =>
      traceFunctional B (ckLeftForm T) (CliffordFamily.scalar φ)) :=
  dsupport_eq_iUnion_traceFunctional T

/-- **[DB79, §2], p. 18**: `f ∈ L₁^{loc}(Ω;A)` as a left `A`-distribution,
`f⁽ˡ⁾(φ) = ∫ φ f dx^{m+1} = ∑_{A,B} e_A e_B ∫ φ_A f_B dx^{m+1}`. -/
theorem section_2_function_left {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (φ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm (ckOfFunOn Ω f) φ = ∑ A, ∑ B,
      (∫ x, CliffordFamily.comp φ A x * 𝔈 n (f x) B) •
        (euclideanCliffordBasis n A * euclideanCliffordBasis n B) :=
  ckLeftForm_ofFun hf φ

/-- **[DB79, §2], p. 18**: `f⁽ʳ⁾(φ) = ∫ f φ dx^{m+1} = ∑_{A,B} e_B e_A ∫ f_B φ_A dx^{m+1}`. -/
theorem section_2_function_right {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (φ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckRightForm (ckOfFunOn Ω f) φ = ∑ A, ∑ B,
      (∫ x, CliffordFamily.comp φ A x * 𝔈 n (f x) B) •
        (euclideanCliffordBasis n B * euclideanCliffordBasis n A) :=
  ckRightForm_ofFun hf φ

/-- **[DB79, §2], p. 18**: `f = g` l.a.e. in `Ω` iff `f⁽ˡ⁾ = g⁽ˡ⁾`. -/
theorem section_2_function_eq_iff {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hg : LocallyIntegrableOn (fun x => 𝔈 n (g x)) Ω) :
    (ckLeftForm (ckOfFunOn Ω f) = ckLeftForm (ckOfFunOn Ω g) ↔ f =ᵐ[volume.restrict Ω] g) ∧
      (ckRightForm (ckOfFunOn Ω f) = ckRightForm (ckOfFunOn Ω g) ↔
        f =ᵐ[volume.restrict Ω] g) :=
  ⟨ckLeftForm_ofFun_eq_iff hf hg, ckRightForm_ofFun_eq_iff hf hg⟩

/-- **[DB79, §2], p. 18**: `[f] = [f⁽ˡ⁾] = [f⁽ʳ⁾]`: a point of `Ω` is outside the support exactly
when `f = 0` a.e. near it. -/
theorem section_2_function_support {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω) :
    x ∉ Distribution.dsupport (ckOfFunOn Ω f) ↔
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ∀ᵐ y ∂(volume.restrict U), f y = 0 :=
  notMem_dsupport_ckOfFunOn_iff hf hx

/-- **[DB79, §2], pp. 18–19**: the `A`-valued measure `μ = ∑_B μ_B e_B` as a left and a right
`A`-distribution, `μ⁽ˡ⁾(φ) = ∑_{A,B} e_A e_B ∫ φ_A dμ_B`, `μ⁽ʳ⁾(φ) = ∑_{A,B} e_B e_A ∫ φ_A dμ_B`. -/
theorem section_2_measure {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)]
    (φ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm (ckOfMeasures Ω μp μm) φ = ∑ A, ∑ B, (∫ x, CliffordFamily.comp φ A x ∂(μp B) -
        ∫ x, CliffordFamily.comp φ A x ∂(μm B)) •
        (euclideanCliffordBasis n A * euclideanCliffordBasis n B) ∧
      ckRightForm (ckOfMeasures Ω μp μm) φ = ∑ A, ∑ B, (∫ x, CliffordFamily.comp φ A x ∂(μp B) -
        ∫ x, CliffordFamily.comp φ A x ∂(μm B)) •
        (euclideanCliffordBasis n B * euclideanCliffordBasis n A) :=
  ⟨ckLeftForm_ofMeasures μp μm φ, ckRightForm_ofMeasures μp μm φ⟩

/-- **[DB79, §2], p. 19**: `[μ] = ⋃_B [μ_B] = [μ⁽ˡ⁾] = [μ⁽ʳ⁾]`. -/
theorem section_2_measure_support {Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1))}
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)] :
    Distribution.dsupport (ckOfMeasures Ω μp μm) = ⋃ B, Distribution.dsupport
      (Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μp B) ⊤ -
        Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μm B) ⊤) :=
  dsupport_ckOfMeasures μp μm

/-- **[DB79, Proposition 2.2] (Riesz), p. 19**: a bounded left `A`-linear functional on `C₀(K;A)`
is `∫ f dμ` for a unique `A`-valued measure `μ` on `K`. -/
theorem proposition_2_2 {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.PseudoMetrizableSpace K]
    {T : cliffordContinuousFunctions n K →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n}
    (hT : IsBoundedCliffordContinuousFunctional n K T) :
    ∃! μ : Finset (Fin n) → SignedMeasure K, ∀ f : cliffordContinuousFunctions n K,
      T f = cliffordMeasureIntegral μ f :=
  existsUnique_cliffordMeasureIntegral_eq hT

/-- **[DB79, §2, Remark], p. 19**: `⟨∂^α T, φ⟩ = (−1)^{|α|} ⟨T, ∂^α φ⟩`, on the left and on the
right, `∂^α` along the directions of the multi-index `α`. -/
theorem section_2_remark_derivative (α : Fin (n + 1) → ℕ) (T : CKDistribution n)
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (distIterDeriv (multiIndexDirections α) T) φ = (-1 : ℝ) ^ (∑ i, α i) •
        ckLeftForm T (CliffordFamily.mk fun A =>
          testIterDeriv (multiIndexDirections α) (CliffordFamily.comp φ A)) ∧
      ckRightForm (distIterDeriv (multiIndexDirections α) T) φ = (-1 : ℝ) ^ (∑ i, α i) •
        ckRightForm T (CliffordFamily.mk fun A =>
          testIterDeriv (multiIndexDirections α) (CliffordFamily.comp φ A)) := by
  rw [← length_multiIndexDirections]
  exact ⟨ckLeftForm_distIterDeriv _ T φ, ckRightForm_distIterDeriv _ T φ⟩

/-- **[DB79, Definition 2.2 (i)], p. 19**, `S` with compact support:
`⟨S ∗ T, φ⟩ = ⟨T_y, ⟨S_x, φ(x + y)⟩⟩`, the family `y ↦ ⟨S_x, φ(x + y)⟩` being `convFamily`. -/
theorem definition_2_2_i {S T : CKDistribution n} (hS : IsCompact (Distribution.dsupport S))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (ckConvLeft S T) φ =
        ckLeftForm T (convFamily (fun B => convTest _ (isCompact_dsupport_ckDistCoord hS B)) φ) ∧
      ∀ y, familyFun (convFamily (fun B => convTest _ (isCompact_dsupport_ckDistCoord hS B)) φ)
        y = ckLeftForm S (familyTranslate y φ) :=
  ⟨ckLeftForm_ckConvLeft_of_isCompact_left hS φ, familyFun_convFamily hS φ⟩

/-- **[DB79, Definition 2.2 (i)], p. 19**, `T` with compact support:
`⟨S ∗ T, φ⟩ = ⟨T_y, χ(y)⟨S_x, φ(x + y)⟩⟩`, `χ = 1` near `[T]`. -/
theorem definition_2_2_i_of_isCompact_right {S T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (ckConvLeft S T) φ = ckLeftForm T
        (convFamily (fun B => cutoffConvTest (ckDistCoord B S) (compactCutoff hT)) φ) ∧
      ∀ y, familyFun (convFamily (fun B => cutoffConvTest (ckDistCoord B S) (compactCutoff hT)) φ)
        y = compactCutoff hT y • ckLeftForm S (familyTranslate y φ) :=
  ⟨ckLeftForm_ckConvLeft_of_isCompact_right hT φ, familyFun_cutoffConvFamily _ φ⟩

/-- **[DB79, §2, Remark 1], p. 20**: the convolution of left `A`-distributions is not commutative
(`m ≥ 2`). -/
theorem remark_2_1 (hn : 2 ≤ n) :
    ∃ S T : CKDistribution n, IsCompact (Distribution.dsupport S) ∧
      IsCompact (Distribution.dsupport T) ∧ ckConvLeft S T ≠ ckConvLeft T S :=
  exists_ckConvLeft_ne hn

/-- **[DB79, §2, Remark 2], p. 20**: the associative law, when two of `S`, `T`, `U` have compact
support. -/
theorem remark_2_2_assoc {S T U : CKDistribution n}
    (h : (IsCompact (Distribution.dsupport T) ∧ IsCompact (Distribution.dsupport U)) ∨
      (IsCompact (Distribution.dsupport S) ∧ IsCompact (Distribution.dsupport T)) ∨
      (IsCompact (Distribution.dsupport S) ∧ IsCompact (Distribution.dsupport U))) :
    ckConvLeft (ckConvLeft S T) U = ckConvLeft S (ckConvLeft T U) :=
  ckConvLeft_assoc h

/-- **[DB79, §2, Remark 2], p. 20**: the distributive law. -/
theorem remark_2_2_distrib {S S₁ S₂ T T₁ T₂ : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T)) (h₁ : IsCompact (Distribution.dsupport T₁))
    (h₂ : IsCompact (Distribution.dsupport T₂)) :
    ckConvLeft (S₁ + S₂) T = ckConvLeft S₁ T + ckConvLeft S₂ T ∧
      ckConvLeft S (T₁ + T₂) = ckConvLeft S T₁ + ckConvLeft S T₂ :=
  ⟨ckConvLeft_add_left S₁ S₂ hT, ckConvLeft_add_right h₁ h₂⟩

/-- **[DB79, §2, Remark 3], p. 20**: `δ ∗ T = T ∗ δ = T` for left and for right `A`-distributions;
the compactly supported left `A`-distributions form a (non-commutative) convolution algebra with
identity. -/
theorem remark_2_3 (T : CKDistribution n) :
    (ckConvLeft (ckDelta n) T = T ∧ ckConvLeft T (ckDelta n) = T ∧
      ckConvRight T (ckDelta n) = T ∧ ckConvRight (ckDelta n) T = T) ∧
    ∀ S U : CKDistribution n, IsCompact (Distribution.dsupport S) →
      IsCompact (Distribution.dsupport U) → IsCompact (Distribution.dsupport (ckConvLeft S U)) :=
  ⟨ckConv_delta T, fun _ _ hS hU => isCompact_dsupport_ckConvLeft hS hU⟩

/-- **[DB79, §2, Remark 4], p. 20**: `f ∗ g(x) = ∑_{A,B} e_A e_B ∫ f_A(x − y) g_B(y) dy` and
`(f ∗ g)⁽ˡ⁾ = f⁽ˡ⁾ ∗ g⁽ˡ⁾`, `g` integrable with compact support. -/
theorem remark_2_4 {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (hg : Integrable (fun x => 𝔈 n (g x)))
    (hgc : HasCompactSupport g) :
    LocallyIntegrable (fun x => 𝔈 n (∑ A, ∑ B, (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) B) •
        (euclideanCliffordBasis n A * euclideanCliffordBasis n B))) ∧
      ckConvLeft (ckOfFun f) (ckOfFun g) = ckOfFun (fun x => ∑ A, ∑ B,
        (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) B) •
          (euclideanCliffordBasis n A * euclideanCliffordBasis n B)) :=
  ckConvLeft_ckOfFun hf hg hgc

/-! ## §3: `A`-distributions regular at infinity -/

/-- **[DB79, §3, Remark 2 after Definition 3.1], p. 22**: `Dʲ(S ∗ T) = (DʲS) ∗ T` for left and
`(S ∗ T)Dʲ = S ∗ (TDʲ)` for right `A`-distributions. -/
theorem section_3_remark_2 (j : ℕ) {S T : CKDistribution n}
    (h : IsCompact (Distribution.dsupport S) ∨ IsCompact (Distribution.dsupport T)) :
    (ckDistributionalDirac n)^[j] (ckConvLeft S T) =
        ckConvLeft ((ckDistributionalDirac n)^[j] S) T ∧
      (ckDistributionalRightDirac n)^[j] (ckConvRight S T) =
        ckConvRight S ((ckDistributionalRightDirac n)^[j] T) :=
  ⟨ckDistributionalDirac_iterate_ckConvLeft j h,
    ckDistributionalRightDirac_iterate_ckConvRight j h.symm⟩

/-- **[DB79, Definition 3.2 (ii)], p. 24**: `T`, with `DᵏT` of compact support, is regular at
infinity with respect to `E_k` iff `E_k ∗ DᵏT = T`. -/
theorem definition_3_2_ii (k : ℕ) (T : CKDistribution n) :
    IsCKRegularAtInfinityDist k T ↔
      IsCompact (Distribution.dsupport ((ckDistributionalDirac n)^[k + 1] T)) ∧
        ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k))
          ((ckDistributionalDirac n)^[k + 1] T) = T :=
  Iff.rfl

/-- **[DB79, Definition 3.2 (iii)], p. 24**: `T` is a solution of `Dᵏ` in `Ω` iff `DᵏT = 0` in
`Ω`. -/
theorem definition_3_2_iii (k : ℕ) (T : CKDistribution n) (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKSolutionOn k T Ω ↔
      Distribution.IsVanishingOn ((ckDistributionalDirac n)^[k + 1] T) Ω :=
  Iff.rfl

/-- **[DB79, Proposition 3.3 (i)], p. 24**. -/
theorem proposition_3_3_i (k : ℕ) {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T)) :
    IsCKSolutionOn k T (Distribution.dsupport T)ᶜ ∧ IsCKRegularAtInfinityDist k T :=
  isCKSolutionOn_and_isCKRegularAtInfinityDist_of_isCompact k hT

/-- **[DB79, Proposition 3.3 (ii)], p. 24**. -/
theorem proposition_3_3_ii (k : ℕ) :
    IsCKRegularAtInfinityDist k (ckOfFun (ckPolyFundamentalSolution n k)) :=
  isCKRegularAtInfinityDist_ckFundDist k

/-- **[DB79, Proposition 3.3 (iii)], p. 24**. -/
theorem proposition_3_3_iii {k : ℕ} {T₁ T₂ : CKDistribution n} {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (h₁ : IsCKSolutionOn k T₁ Kᶜ) (h₂ : IsCKSolutionOn k T₂ Kᶜ)
    (heq : Distribution.IsVanishingOn (T₁ - T₂) Kᶜ) (hreg : IsCKRegularAtInfinityDist k T₁) :
    IsCKRegularAtInfinityDist k T₂ :=
  hreg.of_eqOn_compl hK h₁ h₂ heq

/-- **[DB79, Proposition 3.3 (iv)], pp. 24–25**. -/
theorem proposition_3_3_iv {k : ℕ} {T₁ T₂ : CKDistribution n} {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (h₁ : IsCKSolutionOn k T₁ Kᶜ) (hreg : IsCKRegularAtInfinityDist k T₁)
    (hT₂ : IsCompact (Distribution.dsupport T₂)) :
    IsCKSolutionOn k (ckConvLeft T₁ T₂) (K + Distribution.dsupport T₂)ᶜ ∧
      IsCKRegularAtInfinityDist k (ckConvLeft T₁ T₂) :=
  hreg.convLeft hK h₁ hT₂

/-- **[DB79, Proposition 3.3], p. 25**, "in particular": `E_k ∗ T`, `T` with compact support. -/
theorem proposition_3_3_particular (k : ℕ) {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T)) :
    IsCKSolutionOn k (ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k)) T)
        (Distribution.dsupport T)ᶜ ∧
      IsCKRegularAtInfinityDist k (ckConvLeft (ckOfFun (ckPolyFundamentalSolution n k)) T) :=
  isCKRegularAtInfinityDist_ckConvLeft_ckFundDist k hT

/-- **[DB79, Proposition 3.4], p. 25**. -/
theorem proposition_3_4 {k : ℕ} {T' : ℕ → CKDistribution n} {T : CKDistribution n}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hsol : ∀ j, IsCKSolutionOn k (T' j) Kᶜ) (hreg : ∀ j, IsCKRegularAtInfinityDist k (T' j))
    (hlim : Tendsto T' atTop (𝓝 T)) :
    IsCKSolutionOn k T Kᶜ ∧ IsCKRegularAtInfinityDist k T :=
  isCKRegularAtInfinityDist_of_tendsto hK hsol hreg hlim

end CliffordAnalysis.DB79
