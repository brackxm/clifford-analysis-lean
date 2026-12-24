/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungeLaurent

/-!
# The comparator challenge: [DB80b]

Generated from `CliffordAnalysis/Literature/DelangheBrackx1980Runge.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.DB80b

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
      (cliffordLeftRegular (ckParavectorPoint ξ)).det ^ 2 = euclideanNormSq ξ ^ (2 ^ n) := sorry

/-- **[DB80b, §2], p. 202**: for an `A`-valued measure `μ` carried by the compact `K`, `μ ∗ E_k` is
of class `C^∞` and right `(k)`-monogenic in `∁[μ]`, and analytic there. -/
theorem section_2_cauchy_transform (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContDiffOn ℝ ∞ (ckCauchyTransformRightCoords k μp μm) Kᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x))
        0 Kᶜ ∧ AnalyticOnNhd ℝ (ckCauchyTransformRightCoords k μp μm) Kᶜ := sorry

/-! ## §3: Runge's theorem -/

/-- **[DB80b, Definition 3.1], p. 202**: `M_k(K; A)`, the functions `f` with an open neighbourhood
`ω` of `K` such that `f ∈ M_k(ω; A)`. -/
theorem definition_3_1 (k : ℕ) (K : Set (EuclideanPoint (n + 1))) :
    ckPolymonogenicNhdSet k K = {f | ∃ W, IsOpen W ∧ K ⊆ W ∧ f ∈ ckPolymonogenicSet k W} := sorry

/-- **[DB80b, §3], p. 202**: `M_k(K; A)` is a right `A`-module. -/
theorem section_3_right_module (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    (hg : g ∈ ckPolymonogenicNhdSet k K) (c : EuclideanCliffordAlgebra n) :
    (fun x => f x + g x) ∈ ckPolymonogenicNhdSet k K ∧
      (fun x => f x * c) ∈ ckPolymonogenicNhdSet k K := sorry

/-- **[DB80b, Lemma 3.1], p. 202**: let `μ` be an `A`-valued measure carried by the compact `K`.
Then `∫ dμ(x) f(x) = 0` for all `f ∈ M_k(K; A)` iff `μ ∗ E_k = 0` in `∁K`. -/
theorem lemma_3_1 (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0) ↔
      ∀ a ∉ K, ckCauchyTransformRightCoords k μp μm a = 0 := sorry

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
    {ε : ℝ} (hε : 0 < ε) : ∃ g ∈ S, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

/-- **[DB80b, Lemma 3.2], p. 203**: let `K ⊆ ℝ^{m+1}` be compact with connected complement,
`f ∈ M_k(K; A)` and `ε > 0`; then there exists `g ∈ M_k(ℝ^{m+1}; A)` with
`sup_{x∈K} |f(x) − g(x)| < ε`, i.e. `M_k(ℝ^{m+1}; A)` is uniformly dense in `M_k(K; A)`. -/
theorem lemma_3_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicNhdSet k K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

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
        (𝔈 n (f x)) := sorry

/-- **[DB80b, Remark 1], p. 205**, the display as printed, `V_{l₁…l_{p−s}}` the plain sum over the
distinguishable permutations: false (`k = 1`, `f = V_{11}`, `a = 0`). -/
theorem remark_1_printed (hn : 1 ≤ n) :
    ¬ ∀ (Ω : Set (EuclideanPoint (n + 1))), IsOpen Ω → ∀ (k : ℕ)
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), f ∈ ckPolymonogenicSet k Ω →
      ∀ a ∈ Ω, ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s (x - a) • ((∑ c' ∈ ckDistPerms c, ckFueterProduct c' (x - a)) *
              ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a))) (𝔈 n (f x)) := sorry

/-- **[DB80b, Remark 1], p. 205**: each of the homogeneous polynomials
`((x₀ − a₀)ˢ/s!) V_{l₁…l_{p−s}}(x − a)`, `s ≤ k − 1`, is in `M_k(ℝ^{m+1}; A)`. -/
theorem remark_1_mem (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (c : Fin q → Fin n)
    (a : EuclideanPoint (n + 1)) :
    (fun x => ckAxisMonomial s (x - a) • ckFueterV c (x - a)) ∈ ckPolymonogenicSet k univ := sorry

/-- **[DB80b, Remark 1], p. 205**: if `f ∈ M_k(ℝ^{m+1}; A)`, its Taylor development in `0` holds in
the whole of `ℝ^{m+1}`. -/
theorem remark_1_entire (hn : 1 ≤ n) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k univ)
    (x : EuclideanPoint (n + 1)) :
    HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
        ckAxisMonomial s x • (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) 0)))
      (𝔈 n (f x)) := sorry

/-- **[DB80b, Remark 2], p. 205**: `𝒬 = {(x₀ˢ/s!) V_{l₁…l_{p−s}}(x)}`, `𝒫 = sp_A 𝒬`, and for
`K ⊆ ℝ^{m+1}` compact with connected complement, `𝒫` is uniformly dense in `M_k(K; A)`. -/
theorem remark_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicNhdSet k K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ ckFueterPolySpan k, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (P x)‖ < ε := sorry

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
            ckAxisMonomial s x • (ckRungeX c x * mu s (p - s) c))) (𝔈 n (F₁ x)) := sorry

/-- **[DB80b, Remark 3], p. 205**: the functions `((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)` of `𝓡(a)`
belong to `M_k(ℝ^{m+1} ∖ {a}; A)`. -/
theorem remark_3_mem (hn : 1 ≤ n) {k : ℕ} {a : EuclideanPoint (n + 1)}
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hh : h ∈ ckRungePoles k a) :
    h ∈ ckPolymonogenicSet k {a}ᶜ := sorry

/-- **[DB80b, p. 206]**, the display, read with `X(−x)`: in `ℝ^{m+1} ∖ {0}`, for `s < k`,
`∂^{p−s}DˢE_k/∂x_{l₁}⋯∂x_{l_{p−s}} = (1/ω_{m+1}) (x₀^{k−s−1}/(k−s−1)!) X_{l₁…l_{p−s}}(−x)`. -/
theorem display_p206 (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (l : Fin q → Fin n)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l (-x)) := sorry

/-- **[DB80b, p. 206]**, the display as printed, with `X(x)`: false (`k = 1`, `p = s = 0`,
`x = e₀`). -/
theorem display_p206_printed (hn : 1 ≤ n) :
    ¬ ∀ (k s : ℕ), s ≤ k → ∀ (q : ℕ) (l : Fin q → Fin n) (x : EuclideanPoint (n + 1)), x ≠ 0 →
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
        ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l x) := sorry

/-- **[DB80b, p. 206]**: each function `(x₀ˢ/s!) X_{l₁…l_q}` of `𝓡(0)` has a `(k)`-pole in `0`:
off `0` it is `(−1)ˢ ω_{m+1} ∂^qD^{k−1−s}E_k/∂x_{l₁}⋯∂x_{l_q}(−x)`, `s ≤ k − 1`. -/
theorem section_3_pole (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ} (l : Fin q → Fin n)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckAxisMonomial s x • ckRungeX l x = ((-1 : ℝ) ^ s * (sphereMeasure (n + 1)).real univ) •
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[k - s] (ckPolyFundamentalSolution n k)) (-x) := sorry

/-- **[DB80b, p. 206]**: `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` consists of functions having their
singularities (`(k)`-poles) in `a`: they are `(k)`-monogenic off the closed set `a`. -/
theorem section_3_singularities (hn : 1 ≤ n) {k : ℕ} {a : Set (EuclideanPoint (n + 1))}
    (ha : IsClosed a) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : g ∈ ckRungeApproximants k a) : g ∈ ckPolymonogenicSet k aᶜ := sorry

/-- **[DB80b, Lemma 3.3], p. 206**: if `K ⊆ ℝ^{m+1}` is compact and `a ⊆ ∁K` has a point in each
bounded component of `∁K`, then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `M_k(K; A)`. -/
theorem lemma_3_3 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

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
    ∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0 := sorry

/-- **[DB80b, Theorem 3.1] (Runge), p. 207**: let `Ω ⊆ ℝ^{m+1}` be open and `α ⊆ ∁Ω` have one point
in each component of `∁Ω`. Then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)` for the topology
of uniform compact convergence. -/
theorem theorem_3_1 (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {α : Set (EuclideanPoint (n + 1))} (hαΩ : α ⊆ Ωᶜ)
    (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

/-- **[DB80b, Theorem 3.1], p. 207**, "in particular": if `∁Ω` is connected and unbounded,
`M_k(ℝ^{m+1}; A)` is dense in `M_k(Ω; A)`. -/
theorem theorem_3_1_particular (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ωᶜ) (hΩu : ¬ Bornology.IsBounded Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

/-- **[DB80b, Remark after Theorem 3.1], p. 207**: in fact `𝒫 ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)`. -/
theorem theorem_3_1_remark (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {α : Set (EuclideanPoint (n + 1))} (hαΩ : α ⊆ Ωᶜ)
    (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

/-- **[DB80b, Theorem 3.2] (Hartogs–Rosenthal), p. 207**: let `K ⊆ ℝ^{m+1}` be compact of Lebesgue
measure zero and `a ⊆ ∁K` have one point in each bounded component of `∁K`. Then
`M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `C₀(K; A)`. -/
theorem theorem_3_2 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hK0 : volume K = 0) {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

/-- **[DB80b, Remark after Theorem 3.2], p. 207**: if `K` has Lebesgue measure zero, in fact
`𝒫 ⊕ 𝓡*(a)` is uniformly dense in `C₀(K; A)`. -/
theorem theorem_3_2_remark (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hK0 : volume K = 0) {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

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
      EqOn (ckCauchyTransformRightCoords k μp μm) 0 W := sorry

/-- **[DB80b, proof of Theorem 4.1], p. 209**: for `α ⊆ K` compact, `𝓡*(α)` is a submodule of
`M̃_k(∁K; A)`: each of its elements is a right `A`-linear combination of `∂^{p−s}E_{k−s}(x − a)`,
regular at infinity. -/
theorem theorem_4_1_submodule (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {α : Set (EuclideanPoint (n + 1))} (hαK : α ⊆ K) :
    ckRungePoleSpan k α ⊆ ckRegularAtInfinitySet k Kᶜ := sorry

/-- **[DB80b, Theorem 4.1], p. 209**: let `K ⊆ ℝ^{m+1}` be compact and `α ⊆ K` have one point in
each component of `K`. Then `𝓡*(α)` is dense in `M̃_k(∁K; A)` for the topology of uniform compact
convergence. -/
theorem theorem_4_1 (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {α : Set (EuclideanPoint (n + 1))} (hαK : α ⊆ K)
    (hα : ∀ κ ∈ K, ∃ a ∈ α, a ∈ connectedComponentIn K κ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLK : Disjoint L K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g ∈ ckRungePoleSpan k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := sorry

end CliffordAnalysis.Comparator.DB80b
