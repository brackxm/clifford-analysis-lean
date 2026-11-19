/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKRegularAtInfinityLimit

/-!
# [DB79]: Regular solutions at infinity of a generalized Cauchy–Riemann operator

R. Delanghe and F. Brackx, "Regular solutions at infinity of a generalized Cauchy–Riemann
operator," *Simon Stevin* 53(1–2), 13–30, 1979.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `A = Cl_{0,n}` (`EuclideanCliffordAlgebra n`), with
the trace `τ(λ) = 2ⁿ[λ]₀` (`cliffordTrace`) and the basis `e_A` (`euclideanCliffordMonomial`);
`D = ∑_{i=0}^m eᵢ ∂/∂xᵢ`, `e₀ = 1`, on `ℝ^{m+1}` acting on the left (`ckPointDirac`) and on the right
(`ckPointRightDirac`) of `A`-valued functions, read in coordinates (`euclideanCliffordCoordinateEquiv`);
`E_k(x) = (1/ω_{m+1}) (x̄/|x|^{m+1}) x₀^{k−1}/(k−1)!` (`ckPolyFundamentalSolution n (k − 1)`); left
`A`-distributions in `ℝ^{m+1}` are `A`-valued real distributions (`CKDistribution`, which
Proposition 2.1 identifies with them), with `D` and `·D` (`ckDistributionalDirac`,
`ckDistributionalRightDirac`, Definition 3.1).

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
* in Definition 3.2 (i) the left `A`-distributions extending `f` are the smooth extensions `ψf`, `ψ`
  smooth, vanishing near `∁Ω` and equal to `1` off a compact set (`IsCKRegularAtInfinity`), and
  `E_k ∗ DᵏT = T` is `ψf = g_{k+1} ∗ D^{k+1}(ψf)` pointwise;
* in Theorems 4.1–4.2 `f ∈ C_{k+1}(Ω)` is enough for the representation on `K`, and `x ∈ K` is a
  point where `ψ(x) = 1`; in Theorem 4.2 `f` regular at infinity is given on `Ω ⊇ ∁K`;
* in Theorem 4.3 the `A`-valued measure `μ = ∑_B μ_B e_B` with compact support has real measures
  `μ_B = μ_B⁺ − μ_B⁻`, differences of finite measures carried by a compact set; `μ = 0` is
  `μ_B⁺ = μ_B⁻` for every `B`, and the left Cauchy transform is
  `E_k ∗ μ(x) = ∑_B ∫ E_k(x − t) e_B dμ_B(t)`, the right one
  `μ ∗ E_k(x) = ∑_B e_B ∫ E_k(x − t) dμ_B(t)`;
* Theorem 3.1 is stated for `m ≥ 1`, which the convergence of the derivatives uses, and without
  `∁Ω` compact, which the proof does not use;
* not stated, because the library has no `A`-modules of `A`-valued test functions and no convolution of distributions: Propositions
  2.1–2.2, Definitions 2.1–2.2, the Remarks of §2, Propositions 3.3–3.4, Definition 3.2 (ii)–(iii)
  and Definition 3.3 in terms of `A`-distributions; nor the two Corollaries of §4 (Cauchy's formula
  on and off a compact set), whose boundaries `∂K_η` are not balls.

Each declaration's docstring gives the page. This file is [DB79]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Distributions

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
in `ℝ^{m+1}` extending `f`, the extensions being `ψf`. -/
theorem definition_3_2 (k : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKRegularAtInfinity k f Ω ↔
      ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω →
        HasCompactSupport (fun y => 1 - ψ y) → ∀ x, 𝔈 n (ψ x • f x) =
          ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
            ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  Iff.rfl

/-- **[DB79, §3, Remark], p. 26**: the only left `(k)`-monogenic function in `ℝ^{m+1}` which is
regular at infinity with respect to `E_k` is the zero function. -/
theorem remark_3 {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hD : ∀ x, (ckPointDirac^[k + 1] f) x = 0) (hf : IsCKRegularAtInfinity k f univ) : f = 0 :=
  eq_zero_of_isCKRegularAtInfinity_univ hD hf

/-- **[DB79, Theorem 3.1], p. 25**: `M̃_k(Ω; A)` is a closed submodule of `M_k(Ω; A)`: a limit,
uniformly on the compact subsets of `Ω`, of left `(k)`-monogenic functions regular at infinity with
respect to `E_k` is regular at infinity. -/
theorem theorem_3_1 (hn : 1 ≤ n) {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (F j y)) Ω ∧
      EqOn (ckPointDirac^[k + 1] (F j)) 0 Ω ∧ IsCKRegularAtInfinity k (F j) Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω) :
    IsCKRegularAtInfinity k f Ω :=
  isCKRegularAtInfinity_of_tendstoLocallyUniformlyOn hn hΩ hF hf hlim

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

/-- **[DB79, Theorem 4.2], pp. 27–28** (representation formula outside a compact set): for `f`
left `(k)`-monogenic off `K` and regular at infinity, and `ψ` smooth, `0` near `K` and `1` off a
compact `K₁`, `f(x) = ∫ E_k(x − t) Dᵏ(fψ)(t) dt^{m+1}` for `x ∈ ∁K₁`. -/
theorem theorem_4_2 {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint (n + 1))} (hf : IsCKRegularAtInfinity k f Ω)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψc : HasCompactSupport (fun y => 1 - ψ y)) {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  hf.ckCoords_eq_integral hψ hψΩ hψc hx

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

end CliffordAnalysis.DB79
