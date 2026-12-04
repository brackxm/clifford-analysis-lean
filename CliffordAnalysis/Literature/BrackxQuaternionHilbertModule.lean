/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFantappie

/-!
# [BraHM]: Left-(k)-monogenic functions and a quaternion Hilbert space with reproducing kernel

F. Brackx, "On the space of left-(k)-monogenic functions of a quaternion variable and an associated
quaternion Hilbert space with reproducing kernel," typescript, Seminarie voor Wiskundige Analyse,
Rijksuniversiteit te Gent; undated and, as far as zbMATH and Crossref show, unpublished. Written
in 1976: it cites [Bra76a] (1976) as published, and [Bra76b] (1976) cites it as to appear.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting is [Bra76a]'s: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃`
acting on the left (`quaternionDirac`) and on the right (`quaternionRightDirac`); `F_k(Ω, ℍ)` is the
set of `f` left-`(k)`-monogenic in `Ω` (`f ∈ C_k(Ω)` and `Dᵏf = 0` there), `g_k` is
`quaternionKernel k`; `A_k(Ω, ℍ)` is `IsQuaternionBergman k Ω`, with `⟨f, g⟩_k`
(`quaternionBergmanInner`) and `‖f‖_k` (`quaternionBergmanNorm`).

Where the formal statement departs from the paper:

* in Theorem 4.1 "Cauchy sequence in `F_k(Ω, ℍ)`" is: uniformly Cauchy on each compact subset of
  `Ω`, and "converge in `F_k(Ω, ℍ)`" is uniform convergence on the compact subsets of `Ω`
  (`TendstoLocallyUniformlyOn`), the topology of the seminorms `p_m`; the convergence of the partial
  derivatives `∂ⁿfᵢ` is that of the derivatives of order `n` (`iteratedFDeriv`), uniformly on the
  compact subsets of `Ω`;
* in Corollary 4.2 `φ` equal to `1` in an open set containing `K` and `x ∈ K` is read at the point:
  `φ(x) = 1`, and `k ≥ 1`;
* in Lemma 5.1 "subspace" is: closed under addition and right multiplication by quaternions, and
  contained in `F_k(Ω, ℍ)`; the paper's `Ω` is bounded, which the statements of §5 do not need;
* in Lemma 5.2 (v) `f = 0` is `f = 0` in `Ω`, and `k ≥ 1`;
* in Theorem 5.1 `R(t) = d(t, ∂Ω)` is read through the closed balls `B(t, r) ⊆ Ω`: the bound holds
  for every such `r` (the paper's `r < R(t)` before its last step), and `max_j` through any `M`
  bounding the terms;
* in Corollary 5.1 the compact `K` is any compact subset of `Ω`;
* in Theorem 5.2 "complete" is: a Cauchy sequence for `‖·‖_k` converges in `‖·‖_k` to an element of
  `A_k(Ω, ℍ)`;
* the reproducing kernel of §5 is stated by its properties, `K(·, t) ∈ A_k(Ω, ℍ)`,
  `conj K(x, t) = K(t, x)` and `f(t) = ⟨K(·, t), f⟩_k`, for every open `Ω`, bounded or not;
* Lemma 4.1 (F. Riesz' theorem for `ℍ`-measures), Definitions 2.1–2.2 and 4.1 and Lemma 4.2 (on
  `ℍ`-distributions, their convolution and regularity at infinity) are not stated: the library has
  no `ℍ`-measures or `ℍ`-distributions as `ℍ`-linear functionals;
* in Theorem 4.2 a right-`ℍ`-functional on `F_k(Ω, ℍ)` is a map `T` with `T(fλ + g) = T(f)λ + T(g)`
  on `F_k(Ω, ℍ)`, bounded by `C sup_K |f|`, `k ≥ 1`; the theorem states the existence of the locally
  integrable `t_T`, not the typescript's formula `t_T(t) = ∫ dμ(x) g_k(x − t)` through an
  `ℍ`-measure;
* the complete orthonormal system of §6 (pp. 19–20) is stated for `Ω` bounded and connected, as the
  typescript assumes; the system is indexed by `ℕ`, the typescript's double index `(j, i)` being
  countable;
* in Lemma 6.4 "closed subspace" is: `A_i(Ω, ℍ) ⊆ A_k(Ω, ℍ)` with the same norm, and a
  `‖·‖_k`-limit of functions of `A_i(Ω, ℍ)` belongs to `A_i(Ω, ℍ)`; Lemmas 6.1–6.3, Corollary 6.3 and Theorems 6.1–6.2, steps of the construction
  of that system by minimal-norm functions, are not stated.

Each declaration's docstring gives the page of the typescript. This file is [BraHM]'s reference
key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BraHM

local notation "ℍ" => Quaternion ℝ

/-- **[BraHM, §3 (i)], p. 4**: for each `k`, `g_k` is analytic in `co{0}`. -/
theorem section_3_i (k : ℕ) : AnalyticOnNhd ℝ (quaternionKernel k) {x | x ≠ 0} :=
  analyticOnNhd_quaternionKernel k

/-- **[BraHM, §3 (ii)], p. 4**: for `k > 1`, `Dg_k = g_kD = g_{k−1}` in `co{0}`. -/
theorem section_3_ii {k : ℕ} (hk : 1 < k) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionKernel k) x = quaternionKernel (k - 1) x ∧
      quaternionRightDirac (quaternionKernel k) x = quaternionKernel (k - 1) x :=
  ⟨quaternionDirac_quaternionKernel_of_one_lt hk hx,
    quaternionRightDirac_quaternionKernel_of_one_lt hk hx⟩

/-- **[BraHM, §3 (iii)], p. 5**: for each `k`, `g_k ∈ L¹_loc(ℝ⁴; ℍ)`. -/
theorem section_3_iii (k : ℕ) : LocallyIntegrable (quaternionKernel (k + 1)) :=
  locallyIntegrable_quaternionKernel k

/-- **[BraHM, §3], p. 5**: `Dᵏg_k = g_kDᵏ = δ`: `g_k` is a two-sided fundamental solution of
`Dᵏ`. -/
theorem section_3_fundamental {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac^[k] (quaternionOfFun (quaternionKernel k)) = quaternionDelta ∧
      quaternionDistributionalRightDirac^[k] (quaternionOfFun (quaternionKernel k)) =
        quaternionDelta :=
  ⟨quaternionDistributionalDirac_iterate_quaternionKernel hk,
    quaternionDistributionalRightDirac_iterate_quaternionKernel hk⟩

/-- **[BraHM, Theorem 4.1], p. 6** (Weierstrass): if `(fᵢ)` is a Cauchy sequence in `F_k(Ω, ℍ)`,
then it converges to a function `f ∈ F_k(Ω, ℍ)`, and the sequences `(Dʲfᵢ)` converge to `Dʲf`. -/
theorem theorem_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ i, ContDiffOn ℝ k (F i) Ω ∧ EqOn (quaternionDirac^[k] (F i)) 0 Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn F atTop K) :
    ∃ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ∧
      ∀ j, TendstoLocallyUniformlyOn (fun i => quaternionDirac^[j] (F i))
        (quaternionDirac^[j] f) atTop Ω :=
  exists_limit_of_uniformCauchySeqOn hΩ hF hC

/-- **[BraHM, Theorem 4.1], p. 6**, the derivatives: if `(fᵢ)` is a Cauchy sequence in
`F_k(Ω, ℍ)` converging to `f`, the sequences of the partial derivatives `∂ⁿfᵢ` converge to `∂ⁿf`. -/
theorem theorem_4_1_derivatives {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} {f : EuclideanPoint 4 → ℍ}
    (hF : ∀ i, ContDiffOn ℝ k (F i) Ω ∧ EqOn (quaternionDirac^[k] (F i)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn F f atTop Ω) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ n (F i)) (iteratedFDeriv ℝ n f) atTop Ω :=
  tendstoLocallyUniformlyOn_iteratedFDeriv_of_quaternionDirac_iterate' hΩ n hF hlim

/-- **[BraHM, Corollary 4.2], p. 8**: for `K ⊆ Ω` compact and `φ ∈ D(Ω, ℝ)` identically `1` in
an open set containing `K`, `f(x) = ∫ g_k(x − t) Dᵏ(fφ)(t) dt⁴` for all `x ∈ K` and all
`f ∈ F_k(Ω, ℍ)`. -/
theorem corollary_4_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) {φ : EuclideanPoint 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    {x : EuclideanPoint 4} (hx : φ x = 1) :
    f x = ∫ t, quaternionKernel k (x - t) * (quaternionDirac^[k] fun y => φ y • f y) t :=
  eq_integral_smul_cutoff hk hΩ hf hφ hφc hφΩ hx

/-- **[BraHM, Theorem 4.2], p. 8**: let `T` be a right-`ℍ`-functional on `F_k(Ω, ℍ)` with
`|T(f)| ≤ C sup_{x∈K} |f(x)|`, `K ⊆ Ω` compact. Then there exists a locally integrable function
`t_T` (the indicator of Fantappié) with `T(f) = ∫ t_T(t) Dᵏ(fφ)(t) dt⁴` for all `f ∈ F_k(Ω, ℍ)`,
where `φ ∈ D(Ω, ℝ)` equals `1` in an open set containing `K`. -/
theorem theorem_4_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (T : (EuclideanPoint 4 → ℍ) → ℍ)
    (hT : ∀ f g : EuclideanPoint 4 → ℍ, ∀ c : ℍ,
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      (ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) →
      T (fun x => f x * c + g x) = T f * c + T g)
    {K : Set (EuclideanPoint 4)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {C : ℝ}
    (hC : ∀ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      ∀ M : ℝ, (∀ x ∈ K, ‖f x‖ ≤ M) → ‖T f‖ ≤ C * M)
    {φ : EuclideanPoint 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) (hφK : ∃ U, IsOpen U ∧ K ⊆ U ∧ EqOn φ 1 U) :
    ∃ t : EuclideanPoint 4 → ℍ, LocallyIntegrable t ∧
      ∀ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
        T f = ∫ x, t x * (quaternionDirac^[k] fun y => φ y • f y) x :=
  exists_quaternion_fantappie hk hΩ T hT hK hKΩ hC hφ hφc hφΩ hφK

/-- **[BraHM, §5], p. 10**: `A_k(Ω, ℍ) = {f ∈ F_k(Ω, ℍ) : |Dʲf|, j = 0, 1, …, k − 1, are square
integrable over Ω}`. -/
theorem definition_A_k (k : ℕ) (Ω : Set (EuclideanPoint 4)) (f : EuclideanPoint 4 → ℍ) :
    IsQuaternionBergman k Ω f ↔
      ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω ∧
        ∀ j < k, Integrable (fun x => ‖(quaternionDirac^[j] f) x‖ ^ 2) (volume.restrict Ω) :=
  Iff.rfl

/-- **[BraHM, Lemma 5.1], p. 10**: `A_k(Ω, ℍ)` is a subspace of `F_k(Ω, ℍ)`. -/
theorem lemma_5_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    IsQuaternionBergman k Ω (fun x => f x + g x) ∧ IsQuaternionBergman k Ω (fun x => f x * c) ∧
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) :=
  ⟨hf.add hΩ hg, hf.mul_const hΩ c, hf.1, hf.2.1⟩

/-- **[BraHM, Definition 5.1], p. 10**: `⟨f, g⟩_k = ∫_Ω ∑_{j<k} conj(Dʲf(x)) Dʲg(x) dx⁴` and
`‖f‖_k² = ⟨f, f⟩_k = ∫_Ω ∑_{j<k} |Dʲf|² dx⁴`. -/
theorem definition_5_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) :
    quaternionBergmanInner k Ω f g = ∫ x in Ω, ∑ j ∈ Finset.range k,
        star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x ∧
      quaternionBergmanInner k Ω f f = ((quaternionBergmanNorm k Ω f ^ 2 : ℝ) : ℍ) :=
  ⟨rfl, quaternionBergmanInner_self hf⟩

/-- **[BraHM, Lemma 5.2 (i)], p. 11**: `⟨f, g + h⟩_k = ⟨f, g⟩_k + ⟨f, h⟩_k`. -/
theorem lemma_5_2_i {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g h : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (hh : IsQuaternionBergman k Ω h) :
    quaternionBergmanInner k Ω f (fun x => g x + h x) =
      quaternionBergmanInner k Ω f g + quaternionBergmanInner k Ω f h :=
  quaternionBergmanInner_add_right hΩ hf hg hh

/-- **[BraHM, Lemma 5.2 (ii)], p. 11**: `⟨f, g⟩_k = conj ⟨g, f⟩_k`. -/
theorem lemma_5_2_ii {k : ℕ} {Ω : Set (EuclideanPoint 4)} (f g : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner k Ω f g = star (quaternionBergmanInner k Ω g f) :=
  quaternionBergmanInner_comm f g

/-- **[BraHM, Lemma 5.2 (iii)], p. 11**: `⟨f, gλ⟩_k = ⟨f, g⟩_k λ`. -/
theorem lemma_5_2_iii {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    quaternionBergmanInner k Ω f (fun x => g x * c) = quaternionBergmanInner k Ω f g * c :=
  quaternionBergmanInner_mul_const hΩ hf hg c

/-- **[BraHM, Lemma 5.2 (iv)], p. 11**: `|⟨f, g⟩_k| ≤ ‖f‖_k ‖g‖_k`. -/
theorem lemma_5_2_iv {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) :
    ‖quaternionBergmanInner k Ω f g‖ ≤ quaternionBergmanNorm k Ω f * quaternionBergmanNorm k Ω g :=
  norm_quaternionBergmanInner_le hΩ hf hg

/-- **[BraHM, Lemma 5.2 (v)], p. 11**: `‖f‖_k ≥ 0` and `‖f‖_k = 0 ⇔ f = 0`. -/
theorem lemma_5_2_v {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    0 ≤ quaternionBergmanNorm k Ω f ∧ (quaternionBergmanNorm k Ω f = 0 ↔ EqOn f 0 Ω) :=
  ⟨quaternionBergmanNorm_nonneg f, quaternionBergmanNorm_eq_zero_iff hk hΩ hf⟩

/-- **[BraHM, Lemma 5.2 (vi)], p. 11**: `‖f + g‖_k ≤ ‖f‖_k + ‖g‖_k`. -/
theorem lemma_5_2_vi {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x + g x) ≤
      quaternionBergmanNorm k Ω f + quaternionBergmanNorm k Ω g :=
  quaternionBergmanNorm_add_le hΩ hf hg

/-- **[BraHM, Theorem 5.1], p. 11**: if `f ∈ A_k(Ω, ℍ)` and `t ∈ Ω`, then
`|f(t)| ≤ (√(2k)/π) max_{0≤j≤k−1} |R(t)^{j−2}/√(j!)| ‖f‖_k`, `R(t) = d(t, ∂Ω)`. -/
theorem theorem_5_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) {t : EuclideanPoint 4} {r : ℝ}
    (hr : 0 < r) (hsub : euclideanClosedBall t r ⊆ Ω) {M : ℝ}
    (hM : ∀ j < k, r ^ ((j : ℤ) - 2) / √(j.factorial : ℝ) ≤ M) :
    ‖f t‖ ≤ √(2 * k) / Real.pi * M * quaternionBergmanNorm k Ω f :=
  norm_le_quaternionBergmanNorm hk hΩ hf hr hsub hM

/-- **[BraHM, Corollary 5.1], p. 12**: the system of seminorms `{p_m}` of `F_k(Ω, ℍ)` is weaker on
`A_k(Ω, ℍ)` than the norm `‖·‖_k`: `p_m(f) ≤ C ‖f‖_k`. -/
theorem corollary_5_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {K : Set (EuclideanPoint 4)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
      ∀ t ∈ K, ‖f t‖ ≤ C * quaternionBergmanNorm k Ω f :=
  exists_norm_le_quaternionBergmanNorm hk hΩ hK hKΩ

/-- **[BraHM, Theorem 5.2], p. 13**: `A_k(Ω, ℍ)` is complete. -/
theorem theorem_5_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ i, IsQuaternionBergman k Ω (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, quaternionBergmanNorm k Ω (fun x => F r x - F s x) < ε) :
    ∃ f, IsQuaternionBergman k Ω f ∧
      Tendsto (fun i => quaternionBergmanNorm k Ω (fun x => f x - F i x)) atTop (𝓝 0) :=
  exists_tendsto_quaternionBergmanNorm hk hΩ hF hC

/-- **[BraHM, §5], p. 15**, the reproducing kernel: `A_k(Ω, ℍ)` is a right-Hilbert space over `ℍ`;
for `t ∈ Ω` the bounded right-`ℍ`-functional `T_t(f) = f(t)` is represented by `g_t ∈ A_k(Ω, ℍ)`, and
`K(x, t) = g_t(x)` satisfies `conj K(x, t) = K(t, x)` and `f(t) = ⟨K(x, t), f(x)⟩_k` for all
`f ∈ A_k(Ω, ℍ)`. -/
theorem reproducing_kernel {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    ∃ K : EuclideanPoint 4 → EuclideanPoint 4 → ℍ,
      (∀ t ∈ Ω, IsQuaternionBergman k Ω (fun x => K x t)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ω, star (K x t) = K t x) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ t ∈ Ω,
        f t = quaternionBergmanInner k Ω (fun x => K x t) f :=
  exists_quaternionBergmanKernel hk hΩ

/-- **[BraHM, Lemma 6.4], p. 18**: for each `i < k`, `A_i(Ω, ℍ)` is a closed subspace of
`A_k(Ω, ℍ)`, with the norm of `A_i(Ω, ℍ)`. -/
theorem lemma_6_4 {i k : ℕ} (hik : i < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman i Ω f →
      IsQuaternionBergman k Ω f ∧ quaternionBergmanNorm k Ω f = quaternionBergmanNorm i Ω f) ∧
    ∀ (F : ℕ → EuclideanPoint 4 → ℍ) (f : EuclideanPoint 4 → ℍ),
      (∀ n, IsQuaternionBergman i Ω (F n)) → IsQuaternionBergman k Ω f →
      Tendsto (fun n => quaternionBergmanNorm k Ω (fun x => f x - F n x)) atTop (𝓝 0) →
      IsQuaternionBergman i Ω f :=
  ⟨fun _ hf => ⟨hf.mono hΩ hik.le, quaternionBergmanNorm_eq_of_le hΩ hik.le hf⟩,
    fun _ _ hF hf hlim => isQuaternionBergman_of_tendsto hik hΩ hF hf hlim⟩

/-- **[BraHM, §6], pp. 19–20**: for `Ω` bounded and connected, `A_k(Ω, ℍ)` has a denumerable
complete orthonormal system `(ψ_i)`: `⟨ψ_i, ψ_j⟩_k = δ_{ij}` and `f = ∑_i ψ_i ⟨ψ_i, f⟩_k` in
`‖·‖_k` for every `f ∈ A_k(Ω, ℍ)`; so `A_k(Ω, ℍ)` is separable. -/
theorem section_6_basis {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) :
    ∃ ψ : ℕ → EuclideanPoint 4 → ℍ, (∀ i, IsQuaternionBergman k Ω (ψ i)) ∧
      (∀ i j, quaternionBergmanInner k Ω (ψ i) (ψ j) = if i = j then 1 else 0) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
        Tendsto (fun N => quaternionBergmanNorm k Ω (fun x => f x -
          ∑ i ∈ Finset.range N, ψ i x * quaternionBergmanInner k Ω (ψ i) f)) atTop (𝓝 0) :=
  exists_quaternionBergman_orthonormal_basis hk hΩ hb hc

end CliffordAnalysis.BraHM
