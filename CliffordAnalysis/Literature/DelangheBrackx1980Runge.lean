/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungeLaurent

/-!
# [DB80b]: Runge's theorem in hypercomplex function theory

R. Delanghe and F. Brackx, "Runge's theorem in hypercomplex function theory," *J. Approx. Theory*
29, 200–211, 1980, doi:10.1016/0021-9045(80)90124-0.

The paper's numbered results and claim-making displays, each stated as the paper states it and
proved by one declaration of the library. The setting is [DB80]'s
(`Literature/DelangheBrackx1980Duality.lean`): `A = Cl_{0,n}` (`EuclideanCliffordAlgebra n`),
`D = ∑_{i=0}^m eᵢ ∂/∂xᵢ`, `e₀ = 1`, on `ℝ^{m+1}` (`ckPointDirac`, `ckPointRightDirac`), functions
read in coordinates (`euclideanCliffordCoordinateEquiv`); `E_k` is `ckPolyFundamentalSolution n
(k − 1)`, `M_k(Ω; A)` is `ckPolymonogenicSet (k − 1) Ω`, `M_k(K; A)` (Definition 3.1) is
`ckPolymonogenicNhdSet (k − 1) K` and `M̃_k(∁K; A)` is `ckRegularAtInfinitySet (k − 1) Kᶜ` [DB79];
an `A`-valued measure carried by a compact set is a pair of families of finite measures as in
[DB80], `∫ dμ(x) f(x)` is `ckMeasureIntegralRightCoords` and `μ ∗ E_k` is
`ckCauchyTransformRightCoords`; `X_{l₁…l_q}` is `ckRungeX`, `𝓡(a)` is `ckRungePoles`,
`𝓡*(a)` is `ckRungePoleSpan` and `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is `ckRungeApproximants`; Fueter's
`V_{l₁…l_q}` is [DB78]'s `ckFueterV`, `𝒬` is `ckFueterPolys`, `𝒫` is `ckFueterPolySpan` and
`𝒫 ⊕ 𝓡*(a)` is `ckFueterPolyApproximants`.

Where the formal statement departs from the paper:

* `m = n ≥ 1` and the paper's `k ≥ 1` is `k + 1`, as in [DB79] and [DB80];
* in Proposition 2.1 the matrices are those of the left regular representation in the basis
  `(e_A)` (`cliffordLeftRegular`) and `Θ(D)` is read at the symbol `ξ = ξ₀ + ∑ ξⱼ eⱼ`;
* `sup |f − g|₀` is the sup norm of the coordinates (an equivalent norm); "uniformly dense in
  `M_k(K; A)`" is: within every `ε > 0` on `K`; "dense for the topology of uniform compact
  convergence" is: within every `ε > 0` on every compact subset;
* "`a` having one point in each bounded component of `∁K`" is `a ⊆ ∁K` meeting every bounded
  component, and likewise for `α` in Theorems 3.1 and 4.1;
* `𝓡(a)` is indexed by `s ≤ k − 1` and the length `q = p − s` of `(l₁, …, l_q)`, which is the
  paper's `p ∈ ℕ, 0 ≤ s ≤ min(p, k − 1)`;
* Lemma 3.2 is proved through the decomposition `f = ∑_{s<k} (x₀ˢ/s!) f_s` and Runge's theorem
  in the CK model (`FunctionTheory/CK/CKRunge.lean`) instead of the paper's balls and the Fréchet
  property of `M_k(B_i; A)`;
* in Lemma 4.1 `ω` need not be bounded and `μ` is carried by a compact set off `ω`; for "if" the
  Cauchy formula on `∂K_η` is replaced by [DB79, Theorem 4.2] and Fubini's theorem, and "only if"
  uses all the derivatives at the points `aᵢ` — the functions of `𝓡(aᵢ)`, regular at infinity
  (`theorem_4_1_submodule`) — where the paper writes `μ ∗ E_k(aᵢ) = 0`;
* in Remark 1 the inner sum runs over the combinations `l₁ ≤ ⋯ ≤ l_{p−s}` and `V` carries the factor
  `1/(p−s)!` of [DB78, §2.3]; as printed, without it, the display is false (`remark_1_printed`);
  "a suitable neighbourhood `Ω_a`" is an open neighbourhood, and the development converges in
  coordinates;
* in Remark 3 the "suitable open annular domain `G`" is an open set containing the closed annulus
  `r ≤ |x| ≤ R`, `0 < r`, and its "Laurent domain `G*`" the open annulus `r < |x| < R`; the inner sum
  runs over the combinations, and the two series are shown to converge separately;
* in the proof of Theorem 4.1 the functional "on `C₀(K; A)`" annihilating `𝓡*(α)` is read as a
  measure on a compact subset of `∁K`;
* the display of p. 206 is stated with `X(−x)`: as printed, with `X(x)`, it is false
  (`display_p206_printed`); "each of these functions thus has a `(k)`-pole in `0`" is read as: it is,
  up to a real factor, a derivative `∂^{p−s}D^{k−1−s}E_k` at `−x` (`section_3_pole`).

Each declaration's docstring gives the page. This file is [DB80b]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.DB80b

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-! ## §2: preliminaries -/

/-- **[DB80b, Proposition 2.1], p. 201**: the system of differential equations associated with
`Dᵏ` is strongly elliptic: `Θ(eⱼ)ᵀ = −Θ(eⱼ)`, `Θ(e₀) = I`, and at the symbol `ξ` of `D`,
`Θ(D)ᵀΘ(D) = Θ(D̄D) = ΔI` and `(det Θ(D))² = Δ^{2ⁿ}`. -/
theorem proposition_2_1 :
    (∀ j : Fin n, (cliffordLeftRegular (CliffordAlgebra.ι (euclideanQuadraticForm n)
      (standardBasisVector j))).transpose = -cliffordLeftRegular (CliffordAlgebra.ι
        (euclideanQuadraticForm n) (standardBasisVector j))) ∧
    cliffordLeftRegular (1 : EuclideanCliffordAlgebra n) = 1 ∧
    ∀ ξ : EuclideanPoint (n + 1),
      (cliffordLeftRegular (ckParavectorPoint ξ)).transpose *
        cliffordLeftRegular (ckParavectorPoint ξ) = euclideanNormSq ξ • 1 ∧
      (cliffordLeftRegular (ckParavectorPoint ξ)).det ^ 2 = euclideanNormSq ξ ^ (2 ^ n) :=
  cliffordLeftRegular_strongly_elliptic

/-- **[DB80b, §2], p. 202**: for an `A`-valued measure `μ` carried by the compact `K`, `μ ∗ E_k` is
of class `C^∞` and right `(k)`-monogenic in `∁[μ]`, and analytic there. -/
theorem section_2_cauchy_transform (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContDiffOn ℝ ∞ (ckCauchyTransformRightCoords k μp μm) Kᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x))
        0 Kᶜ ∧ AnalyticOnNhd ℝ (ckCauchyTransformRightCoords k μp μm) Kᶜ :=
  ⟨(ckCauchyTransformRight_monogenic_compl μp μm hn k hK hKs).1,
    (ckCauchyTransformRight_monogenic_compl μp μm hn k hK hKs).2,
    analyticOnNhd_ckCauchyTransformRightCoords hn k μp μm hK hKs⟩

/-! ## §3: Runge's theorem -/

/-- **[DB80b, Definition 3.1], p. 202**: `M_k(K; A)`, the functions `f` with an open neighbourhood
`ω` of `K` such that `f ∈ M_k(ω; A)`. -/
theorem definition_3_1 (k : ℕ) (K : Set (EuclideanPoint (n + 1))) :
    ckPolymonogenicNhdSet k K = {f | ∃ W, IsOpen W ∧ K ⊆ W ∧ f ∈ ckPolymonogenicSet k W} :=
  rfl

/-- **[DB80b, §3], p. 202**: `M_k(K; A)` is a right `A`-module. -/
theorem section_3_right_module (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    (hg : g ∈ ckPolymonogenicNhdSet k K) (c : EuclideanCliffordAlgebra n) :
    (fun x => f x + g x) ∈ ckPolymonogenicNhdSet k K ∧
      (fun x => f x * c) ∈ ckPolymonogenicNhdSet k K :=
  add_mul_const_mem_ckPolymonogenicNhdSet hf hg c

/-- **[DB80b, Lemma 3.1], p. 202**: let `μ` be an `A`-valued measure carried by the compact `K`.
Then `∫ dμ(x) f(x) = 0` for all `f ∈ M_k(K; A)` iff `μ ∗ E_k = 0` in `∁K`. -/
theorem lemma_3_1 (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0) ↔
      ∀ a ∉ K, ckCauchyTransformRightCoords k μp μm a = 0 :=
  forall_ckMeasureIntegralRightCoords_eq_zero_iff μp μm k hK hKs

/-- **[DB80b, §3], p. 203**, "generalizations of the Hahn–Banach and Riesz representation
theorems": a right `A`-module `S` of functions continuous on the compact `K` is uniformly dense in
`f` on `K` once every `A`-valued measure on `K` annihilating `S` annihilates `f`. -/
theorem section_3_hahn_banach {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {S : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hS0 : (fun _ => 0) ∈ S) (hSadd : ∀ f ∈ S, ∀ g ∈ S, (fun x => f x + g x) ∈ S)
    (hSmul : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S)
    (hScont : ∀ g ∈ S, ContinuousOn (fun x => 𝔈 n (g x)) K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K)
    (hann : ∀ μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (μp s)) → (∀ s, IsFiniteMeasure (μm s)) →
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) → (∀ g ∈ S, ckMeasureIntegralRightCoords μp μm g = 0) →
      ckMeasureIntegralRightCoords μp μm f = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ g ∈ S, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_of_forall_ckMeasure hK hS0 hSadd hSmul hScont hf hann hε

/-- **[DB80b, Lemma 3.2], p. 203**: let `K ⊆ ℝ^{m+1}` be compact with connected complement,
`f ∈ M_k(K; A)` and `ε > 0`; then there exists `g ∈ M_k(ℝ^{m+1}; A)` with
`sup_{x∈K} |f(x) − g(x)| < ε`, i.e. `M_k(ℝ^{m+1}; A)` is uniformly dense in `M_k(K; A)`. -/
theorem lemma_3_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicNhdSet k K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_of_isPreconnected_compl hn k hK hKc hf hε

/-- **[DB80b, Remark 1], p. 205**: for `f ∈ M_k(Ω; A)` and `a ∈ Ω` there is a neighbourhood `Ω_a` of
`a` in which `f(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l₁,…,l_{p−s})} ((x₀ − a₀)ˢ/s!) V_{l₁…l_{p−s}}(x − a)
∂^{p−s}Dˢf/∂x_{l₁}⋯∂x_{l_{p−s}}(a)`, the sum over `l₁ ≤ ⋯ ≤ l_{p−s}` and `V` with the factor
`1/(p−s)!` of [DB78] (`ckFueterV`). -/
theorem remark_1 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {a : EuclideanPoint (n + 1)} (ha : a ∈ Ω) :
    ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
      HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
          ckAxisMonomial s (x - a) •
            (ckFueterV c (x - a) * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a)))
        (𝔈 n (f x)) :=
  exists_isOpen_hasSum_ckFueterVSeries hn hΩ hf ha

/-- **[DB80b, Remark 1], p. 205**, the display as printed, `V_{l₁…l_{p−s}}` the plain sum over the
distinguishable permutations: false (`k = 1`, `f = V_{11}`, `a = 0`). -/
theorem remark_1_printed (hn : 1 ≤ n) :
    ¬ ∀ (Ω : Set (EuclideanPoint (n + 1))), IsOpen Ω → ∀ (k : ℕ)
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), f ∈ ckPolymonogenicSet k Ω →
      ∀ a ∈ Ω, ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s (x - a) • ((∑ c' ∈ ckDistPerms c, ckFueterProduct c' (x - a)) *
              ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a))) (𝔈 n (f x)) :=
  not_forall_hasSum_ckFueterVSeries_printed hn

/-- **[DB80b, Remark 1], p. 205**: each of the homogeneous polynomials
`((x₀ − a₀)ˢ/s!) V_{l₁…l_{p−s}}(x − a)`, `s ≤ k − 1`, is in `M_k(ℝ^{m+1}; A)`. -/
theorem remark_1_mem (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (c : Fin q → Fin n)
    (a : EuclideanPoint (n + 1)) :
    (fun x => ckAxisMonomial s (x - a) • ckFueterV c (x - a)) ∈ ckPolymonogenicSet k univ :=
  ckAxisMonomial_smul_ckFueterV_mem hn hs c a

/-- **[DB80b, Remark 1], p. 205**: if `f ∈ M_k(ℝ^{m+1}; A)`, its Taylor development in `0` holds in
the whole of `ℝ^{m+1}`. -/
theorem remark_1_entire (hn : 1 ≤ n) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k univ)
    (x : EuclideanPoint (n + 1)) :
    HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
        ckAxisMonomial s x • (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) 0)))
      (𝔈 n (f x)) :=
  hasSum_ckFueterVSeries_of_univ hn hf x

/-- **[DB80b, Remark 2], p. 205**: `𝒬 = {(x₀ˢ/s!) V_{l₁…l_{p−s}}(x)}`, `𝒫 = sp_A 𝒬`, and for
`K ⊆ ℝ^{m+1}` compact with connected complement, `𝒫` is uniformly dense in `M_k(K; A)`. -/
theorem remark_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicNhdSet k K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ ckFueterPolySpan k, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (P x)‖ < ε :=
  exists_norm_sub_lt_ckFueterPolySpan hn k hK hKc hf hε

/-- **[DB80b, Remark 3], p. 205**: let `f` be `(k)`-monogenic near the closed annulus `r ≤ |x| ≤ R`;
then in `r < |x| < R`, `f(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l)} (x₀ˢ/s!) V_{l₁…l_{p−s}}(x) λ^{(s)}_{l}
− ∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l)} (x₀ˢ/s!) X_{l₁…l_{p−s}}(x) μ^{(s)}_{l}`, `λ, μ ∈ A`. -/
theorem remark_3 (hn : 1 ≤ n) (k : ℕ) {r R : ℝ} (hr : 0 < r) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus 0 r R ⊆ U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k U) :
    ∃ (lam mu : ℕ → (q : ℕ) → (Fin q → Fin n) → EuclideanCliffordAlgebra n)
      (F₂ F₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      ∀ x ∈ euclideanAnnulus 0 r R, f x = F₂ x - F₁ x ∧
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s x • (ckFueterV c x * lam s (p - s) c))) (𝔈 n (F₂ x)) ∧
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s x • (ckRungeX c x * mu s (p - s) c))) (𝔈 n (F₁ x)) :=
  exists_hasSum_ckLaurent hn k hr hU hsub hf

/-- **[DB80b, Remark 3], p. 205**: the functions `((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)` of `𝓡(a)`
belong to `M_k(ℝ^{m+1} ∖ {a}; A)`. -/
theorem remark_3_mem (hn : 1 ≤ n) {k : ℕ} {a : EuclideanPoint (n + 1)}
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hh : h ∈ ckRungePoles k a) :
    h ∈ ckPolymonogenicSet k {a}ᶜ :=
  (mem_ckPolymonogenicSet_of_mem_ckRungePoles hn hh).1

/-- **[DB80b, p. 206]**, the display, read with `X(−x)`: in `ℝ^{m+1} ∖ {0}`, for `s < k`,
`∂^{p−s}DˢE_k/∂x_{l₁}⋯∂x_{l_{p−s}} = (1/ω_{m+1}) (x₀^{k−s−1}/(k−s−1)!) X_{l₁…l_{p−s}}(−x)`. -/
theorem display_p206 (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (l : Fin q → Fin n)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l (-x)) :=
  ckPartialWord_succ_ckPointDirac_iterate_ckPolyFundamentalSolution hn hs l hx

/-- **[DB80b, p. 206]**, the display as printed, with `X(x)`: false (`k = 1`, `p = s = 0`,
`x = e₀`). -/
theorem display_p206_printed (hn : 1 ≤ n) :
    ¬ ∀ (k s : ℕ), s ≤ k → ∀ (q : ℕ) (l : Fin q → Fin n) (x : EuclideanPoint (n + 1)), x ≠ 0 →
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
        ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l x) :=
  not_forall_ckPartialWord_ckPolyFundamentalSolution_printed hn

/-- **[DB80b, p. 206]**: each function `(x₀ˢ/s!) X_{l₁…l_q}` of `𝓡(0)` has a `(k)`-pole in `0`:
off `0` it is `(−1)ˢ ω_{m+1} ∂^qD^{k−1−s}E_k/∂x_{l₁}⋯∂x_{l_q}(−x)`, `s ≤ k − 1`. -/
theorem section_3_pole (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (l : Fin q → Fin n)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckAxisMonomial s x • ckRungeX l x = ((-1 : ℝ) ^ s * (sphereMeasure (n + 1)).real univ) •
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[k - s] (ckPolyFundamentalSolution n k)) (-x) :=
  ckAxisMonomial_smul_ckRungeX_eq hn hs l hx

/-- **[DB80b, p. 206]**: `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` consists of functions having their
singularities (`(k)`-poles) in `a`: they are `(k)`-monogenic off the closed set `a`. -/
theorem section_3_singularities (hn : 1 ≤ n) {k : ℕ} {a : Set (EuclideanPoint (n + 1))}
    (ha : IsClosed a) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : g ∈ ckRungeApproximants k a) : g ∈ ckPolymonogenicSet k aᶜ :=
  (mem_ckPolymonogenicSet_of_mem_ckRungeApproximants hn ha hg).1

/-- **[DB80b, Lemma 3.3], p. 206**: if `K ⊆ ℝ^{m+1}` is compact and `a ⊆ ∁K` has a point in each
bounded component of `∁K`, then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `M_k(K; A)`. -/
theorem lemma_3_3 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckRunge hn k hK haK ha hf hε

/-- **[DB80b, Lemma 3.3], p. 206**, the annihilator form its proof establishes: an `A`-valued
measure carried by `K` with `∫ dμ h = 0` for each `h ∈ M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` has
`∫ dμ f = 0` for all `f ∈ M_k(K; A)`. -/
theorem lemma_3_3_annihilator (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {a : Set (EuclideanPoint (n + 1))}
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    (hann : ∀ h ∈ ckRungeApproximants k a, ckMeasureIntegralRightCoords μp μm h = 0) :
    ∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0 :=
  forall_ckMeasureIntegralRightCoords_eq_zero_of_ckRungeApproximants hn k hK hKs ha hann

/-- **[DB80b, Theorem 3.1] (Runge), p. 207**: let `Ω ⊆ ℝ^{m+1}` be open and `α ⊆ ∁Ω` have one point
in each component of `∁Ω`. Then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)` for the topology
of uniform compact convergence. -/
theorem theorem_3_1 (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {α : Set (EuclideanPoint (n + 1))} (hαΩ : α ⊆ Ωᶜ)
    (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckRunge_of_isOpen hn k hΩ hαΩ hα hf hL hLΩ hε

/-- **[DB80b, Theorem 3.1], p. 207**, "in particular": if `∁Ω` is connected and unbounded,
`M_k(ℝ^{m+1}; A)` is dense in `M_k(Ω; A)`. -/
theorem theorem_3_1_particular (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ωᶜ) (hΩu : ¬ Bornology.IsBounded Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_of_isOpen_isPreconnected_compl hn k hΩ hΩc hΩu hf hL hLΩ hε

/-- **[DB80b, Remark after Theorem 3.1], p. 207**: in fact `𝒫 ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)`. -/
theorem theorem_3_1_remark (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {α : Set (EuclideanPoint (n + 1))} (hαΩ : α ⊆ Ωᶜ)
    (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckFueterPolyApproximants_of_isOpen hn k hΩ hαΩ hα hf hL hLΩ hε

/-- **[DB80b, Theorem 3.2] (Hartogs–Rosenthal), p. 207**: let `K ⊆ ℝ^{m+1}` be compact of Lebesgue
measure zero and `a ⊆ ∁K` have one point in each bounded component of `∁K`. Then
`M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `C₀(K; A)`. -/
theorem theorem_3_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hK0 : volume K = 0) {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckRunge_of_volume_eq_zero hn k hK hK0 haK ha hf hε

/-- **[DB80b, Remark after Theorem 3.2], p. 207**: if `K` has Lebesgue measure zero, in fact
`𝒫 ⊕ 𝓡*(a)` is uniformly dense in `C₀(K; A)`. -/
theorem theorem_3_2_remark (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hK0 : volume K = 0) {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckFueterPolyApproximants_of_volume_eq_zero hn k hK hK0 haK ha hf hε

/-! ## §4: Runge's theorem for regular solutions at infinity -/

/-- **[DB80b, Lemma 4.1], p. 208**: let `K` be compact, `ω ⊇ K` open with each component meeting
`K`, and `μ` an `A`-valued measure carried by a compact subset of `∁ω`. Then `∫ dμ(x) f(x) = 0` for
all `f ∈ M̃_k(∁K; A)` iff `μ ∗ E_k = 0` in `ω`. -/
theorem lemma_4_1 (hn : 1 ≤ n) (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W) (hKW : K ⊆ W)
    (hWK : ∀ x ∈ W, ∃ a ∈ K, a ∈ connectedComponentIn W x) {Q : Set (EuclideanPoint (n + 1))}
    (hQ : IsCompact Q) (hQs : ∀ s, μp s Qᶜ = 0 ∧ μm s Qᶜ = 0) (hQW : Disjoint Q W) :
    (∀ f ∈ ckRegularAtInfinitySet k Kᶜ, ckMeasureIntegralRightCoords μp μm f = 0) ↔
      EqOn (ckCauchyTransformRightCoords k μp μm) 0 W :=
  forall_ckMeasureIntegralRightCoords_eq_zero_iff_eqOn hn k hK hW hKW hWK hQ hQs hQW

/-- **[DB80b, proof of Theorem 4.1], p. 209**: for `α ⊆ K` compact, `𝓡*(α)` is a submodule of
`M̃_k(∁K; A)`: each of its elements is a right `A`-linear combination of `∂^{p−s}E_{k−s}(x − a)`,
regular at infinity. -/
theorem theorem_4_1_submodule (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {α : Set (EuclideanPoint (n + 1))} (hαK : α ⊆ K) :
    ckRungePoleSpan k α ⊆ ckRegularAtInfinitySet k Kᶜ :=
  ckRungePoleSpan_subset_ckRegularAtInfinitySet hn k hK hαK

/-- **[DB80b, Theorem 4.1], p. 209**: let `K ⊆ ℝ^{m+1}` be compact and `α ⊆ K` have one point in
each component of `K`. Then `𝓡*(α)` is dense in `M̃_k(∁K; A)` for the topology of uniform compact
convergence. -/
theorem theorem_4_1 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {α : Set (EuclideanPoint (n + 1))} (hαK : α ⊆ K)
    (hα : ∀ κ ∈ K, ∃ a ∈ α, a ∈ connectedComponentIn K κ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLK : Disjoint L K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g ∈ ckRungePoleSpan k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_ckRungePoleSpan hn k hK hαK hα hf hL hLK hε

end CliffordAnalysis.DB80b
