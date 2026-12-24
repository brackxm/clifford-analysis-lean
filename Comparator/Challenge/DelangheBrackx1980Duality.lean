/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsRepresentation

/-!
# The comparator challenge: [DB80]

Generated from `CliffordAnalysis/Literature/DelangheBrackx1980Duality.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.DB80

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-! ## §2: preliminaries -/

/-- **[DB80, §2], pp. 165–166**: `M_k(Ω; A)` is a right `A`-module. -/
theorem section_2_right_module (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    (hg : g ∈ ckPolymonogenicSet k Ω) (c : EuclideanCliffordAlgebra n) :
    (fun y => f y + g y) ∈ ckPolymonogenicSet k Ω ∧ (fun y => f y * c) ∈ ckPolymonogenicSet k Ω := sorry

/-- **[DB80, §2 (ii)], p. 166**, the instance used in §3 ([DB80b, Lemma 3.3]): for `K'`
compact whose bounded holes meet `∁Ω` and `a ∉ K'`, `E_k(· − a)` is, uniformly on `K'`, a limit of
elements of `M_k(Ω; A)`. -/
theorem section_2_runge (hn : 1 ≤ n) (k : ℕ) {Ω K' : Set (EuclideanPoint (n + 1))}
    (hK' : IsCompact K')
    (hholes : ∀ b ∉ K', Bornology.IsBounded (connectedComponentIn K'ᶜ b) →
      ∃ p ∉ Ω, p ∈ connectedComponentIn K'ᶜ b)
    {a : EuclideanPoint (n + 1)} (ha : a ∉ K') {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, h ∈ ckPolymonogenicSet k Ω ∧
      ∀ x ∈ K', ‖𝔈 n (ckPolyFundamentalSolution n k (x - a)) - 𝔈 n (h x)‖ < ε := sorry

/-! ## §3: the indicatrix of Fantappiè -/

/-- **[DB80, §3], p. 167**: the indicatrix of Fantappiè `t_μ(t) = ∫ dμ(x) E_k(x − t)` is
`(−1)ᵏ μ ∗ E_k`. -/
theorem section_3_indicatrix (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (t : EuclideanPoint (n + 1)) :
    ckMeasureIndicatrix k μp μm t =
      (-1 : ℝ) ^ (k + 1) • (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm t) := sorry

/-- **[DB80, §3], p. 167**: for an `A`-valued measure `μ` carried by `K`,
`t_μ ∈ M̃^{(k)}(co K; A)`. -/
theorem section_3_indicatrix_mem (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ckMeasureIndicatrix k μp μm ∈ ckRightRegularAtInfinitySet k Kᶜ := sorry

/-- **[DB80, §3], p. 167**, the display before Proposition 3.1: `∫ dμ(x) f(x) = ∫ t_μ Dᵏ(fφ)`. -/
theorem section_3_fubini (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) :
    ckMeasureIntegralRightCoords μp μm f = ckFantappiePairing k (ckMeasureIndicatrix k μp μm) φ f := sorry

/-- **[DB80, Proposition 3.1], p. 167**: a right `A`-linear functional `T` on `M_k(Ω; A)` bounded
by `p_K` is `T(f) = ∫ dμ(x) f(x) = ∫ t_T(t) Dᵏ(fφ)(t) dt` for an `A`-valued measure `μ` carried by
`K`, its indicatrix of Fantappiè `t_T ∈ M̃^{(k)}(co K; A)` and every `φ ∈ Φ_j`. -/
theorem proposition_3_1 (hn : 1 ≤ n) (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ g ∈ ckPolymonogenicSet k Ω,
      T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ, (∀ x ∈ K, ‖𝔈 n (f x)‖ ≤ M) →
      ‖𝔈 n (T f)‖ ≤ C * M) :
    ∃ μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (μp s)) ∧ (∀ s, IsFiniteMeasure (μm s)) ∧
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) ∧
      (∀ f ∈ ckPolymonogenicSet k Ω, 𝔈 n (T f) = ckMeasureIntegralRightCoords μp μm f) ∧
      ckMeasureIndicatrix k μp μm ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      ∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω,
        𝔈 n (T f) = ckFantappiePairing k (ckMeasureIndicatrix k μp μm) φ f := sorry

/-- **[DB80, (3.1)], p. 168**: `T` does not depend on the choice of `φ ∈ Φ_j`. -/
theorem equation_3_1 (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ₁ φ₂ : EuclideanPoint (n + 1) → ℝ} (h₁ : φ₁ ∈ fantappieCutoffs K Ω)
    (h₂ : φ₂ ∈ fantappieCutoffs K Ω) :
    ckFantappiePairing k u φ₁ f = ckFantappiePairing k u φ₂ f := sorry

/-- **[DB80, §3], pp. 168–169**, `⟨U D^k, fφ⟩ = (−1)ᵏ T(f)`: with `U` the function `(1 − χ)u`,
equal to `u` off a neighbourhood of `K` inside `ω_φ` (`χ = 1` near `K`),
`T(f) = (−1)ᵏ ∫ (U Dᵏ)(t) f(t) dt`. -/
theorem section_3_distribution (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hφV : ∀ y ∈ V, φ y = 1)
    {χ : EuclideanPoint (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχV : tsupport χ ⊆ V)
    {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W) (hKW : K ⊆ W) (hχW : ∀ y ∈ W, χ y = 1) :
    ckFantappiePairing k u φ f = (-1 : ℝ) ^ (k + 1) •
      ∫ t, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t * f t) := sorry

/-- **[DB80, Proposition 3.2 and its Remark], pp. 168–169**: for `u ∈ M̃^{(k)}(co K; A)` and
`φ ∈ Φ_j`, equal to `1` on the open `ω_φ ⊇ K`, `T(f) = ∫ u Dᵏ(fφ)` is right `A`-linear and
bounded by `p_{K₀}` for a compact neighbourhood `K₀ ⊆ ω_φ` of `K`. -/
theorem proposition_3_2 (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    (∀ f ∈ ckPolymonogenicSet k Ω, ∀ g ∈ ckPolymonogenicSet k Ω,
      ckFantappiePairing k u φ (fun y => f y + g y) =
        ckFantappiePairing k u φ f + ckFantappiePairing k u φ g) ∧
    (∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, ckFantappiePairing k u φ (fun y => f y * c) =
      cliffordCoordMulRight c (ckFantappiePairing k u φ f)) ∧
    ∃ Q, IsCompact Q ∧ K ⊆ Q ∧ Q ⊆ V ∧ ∃ C, 0 ≤ C ∧ ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ,
      (∀ x ∈ Q, ‖𝔈 n (f x)‖ ≤ M) → ‖ckFantappiePairing k u φ f‖ ≤ C * M := sorry

/-- **[DB80, (3.2)], p. 169**, with `K₀` a closed ball:
`T(f) = ∫_{∂K₀} ∑_{j<k} (−1)^{j+k} u D^{k−1−j} dσ Dʲf`. -/
theorem equation_3_2 (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hφV : ∀ y ∈ V, φ y = 1)
    {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) (hKB : K ⊆ euclideanBall c R)
    (hBV : euclideanClosedBall c R ⊆ V) :
    ckFantappiePairing k u φ f = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + k + 1) •
      ckBallFlux c R (ckPointRightDirac^[k - j] u) (ckPointDirac^[j] f) := sorry

/-- **[DB80, (3.3)], p. 170**, first equality, with `K` a closed ball: for `T` with indicatrix
`t_T`, `T(f) = ∫_{∂K} ∑_{j<k} (−1)^{j+k} t_T D^{k−1−j} dσ Dʲf`. -/
theorem equation_3_3 (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    (hΩ : IsOpen Ω) (hn : 1 ≤ n) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicSet k Ω) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hφV : ∀ y ∈ V, φ y = 1) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hKB : K ⊆ euclideanBall c R) (hBV : euclideanClosedBall c R ⊆ V) :
    ckMeasureIntegralRightCoords μp μm f = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + k + 1) •
      ckBallFlux c R (ckPointRightDirac^[k - j] (ckMeasureIndicatrix k μp μm))
        (ckPointDirac^[j] f) := sorry

/-- **[DB80, Definition 3.1], p. 170**: `L_j`, the `u ∈ M̃^{(k)}(co K_j; A)` with
`∫ u Dᵏ(fφ) = 0` for some `φ ∈ Φ_j` and all `f ∈ M_k(Ω; A)`. -/
theorem definition_3_1 (k : ℕ) (K Ω : Set (EuclideanPoint (n + 1))) :
    ckFantappieZeroSet k K Ω = {u | u ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      ∃ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω, ckFantappiePairing k u φ f = 0} := sorry

/-- **[DB80, §3], p. 170**: `L_j` is a (left) submodule of `M̃^{(k)}(co K_j; A)`. -/
theorem section_3_submodule (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckFantappieZeroSet k K Ω) (hv : v ∈ ckFantappieZeroSet k K Ω)
    (c : EuclideanCliffordAlgebra n) :
    0 ∈ ckFantappieZeroSet k K Ω ∧ (fun y => u y + v y) ∈ ckFantappieZeroSet k K Ω ∧
      (fun y => c * u y) ∈ ckFantappieZeroSet k K Ω := sorry

/-- **[DB80, §3], p. 170**: if `u ∈ L_j`, then `∫ u Dᵏ(fφ*) = 0` for each `φ* ∈ Φ_j`. -/
theorem section_3_every_cutoff (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckFantappieZeroSet k K Ω) :
    ∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω, ckFantappiePairing k u φ f = 0 := sorry

/-- **[DB80, Proposition 3.3], p. 170**: `u ∈ L_j` iff `u` vanishes outside a compact subset of
`Ω` containing `K_j` (the source's `co K_{i₀}`, `i₀ > j`). -/
theorem proposition_3_3 (hn : 1 ≤ n) (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} :
    u ∈ ckFantappieZeroSet k K Ω ↔ u ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ y ∉ K', u y = 0 := sorry

/-- **[DB80, §3], p. 172**: two indicatrices determine the same functional iff their difference
is in `L_j`. -/
theorem section_3_same_functional (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    (∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω,
      ckFantappiePairing k u φ f = ckFantappiePairing k v φ f) ↔
      (fun y => u y - v y) ∈ ckFantappieZeroSet k K Ω := sorry

/-! ## §4: the dual of `M_k(Ω; A)` -/

/-- **[DB80, §4], pp. 172–173**: `L_j` is closed in `M̃^{(k)}(co K_j; A)` for the topology of
uniform compact convergence. -/
theorem section_4_closed (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {U : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hU : ∀ s, U s ∈ ckFantappieZeroSet k K Ω) (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ)
    (hlim : TendstoLocallyUniformlyOn (fun s y => 𝔈 n (U s y)) (fun y => 𝔈 n (u y)) atTop Kᶜ) :
    u ∈ ckFantappieZeroSet k K Ω := sorry

/-- **[DB80, §4], p. 173**: `L_j ⊆ L_{j+1}`, and `ι_j : [u] ↦ u + L_{j+1}` is injective,
`L_{j+1} ∩ M̃^{(k)}(co K_j; A) = L_j`. -/
theorem section_4_embedding (k : ℕ) {K K' Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hK' : IsCompact K') (hΩ : IsOpen Ω) (hKK' : K ⊆ K') (hK'Ω : K' ⊆ Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} :
    (u ∈ ckFantappieZeroSet k K Ω → u ∈ ckFantappieZeroSet k K' Ω) ∧
      (u ∈ ckRightRegularAtInfinitySet k Kᶜ → u ∈ ckFantappieZeroSet k K' Ω →
        u ∈ ckFantappieZeroSet k K Ω) := sorry

/-- **[DB80, Theorem 4.1], p. 174**, `J` left `A`-linear: `T_{cu} = c T_u`. -/
theorem theorem_4_1_linear (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (c : EuclideanCliffordAlgebra n) :
    ckFantappiePairing k (fun y => c * u y) φ f =
      cliffordCoordMulLeft c (ckFantappiePairing k u φ f) := sorry

/-- **[DB80, Proposition 4.1], p. 175**, `θ⁻¹`: a right `A`-linear `T` is
`T(f) = 2⁻ⁿ ∑_A θT(f e_A) ē_A`, `θT = τ ∘ T`, `τ = 2ⁿ[·]₀`. -/
theorem proposition_4_1_inverse (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hT : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, T (fun y => f y * c) = T f * c)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω) :
    T f = ∑ s, (((2 : ℝ) ^ n)⁻¹ *
      cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)) •
        cliffordConj (euclideanCliffordMonomial n s) := sorry

/-- **[DB80, Proposition 4.1 (i)], p. 175**: `|θT(f)| ≤ C |T f|₀`, hence `p_B(θT) ≤ C p_B(T)`. -/
theorem proposition_4_1_i : ∃ C, 0 ≤ C ∧
    ∀ (T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n) f,
      |cliffordTrace n (T f)| ≤ C * ‖𝔈 n (T f)‖ := sorry

/-- **[DB80, Proposition 4.1 (ii)], pp. 175–176**: `|T f|₀ ≤ C ∑_A |θT(f e_A)|`, hence
`p_B(T) ≤ C' p_{B*}(θT)`, `B* = ⋃_A B e_A`. -/
theorem proposition_4_1_ii (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    ∃ C, 0 ≤ C ∧ ∀ (T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) →
      EuclideanCliffordAlgebra n),
      (∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, T (fun y => f y * c) = T f * c) →
      ∀ f ∈ ckPolymonogenicSet k Ω, ‖𝔈 n (T f)‖ ≤
        C * ∑ s, |cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)| := sorry

/-- **[DB80, Theorem 4.2], pp. 176–177**, the estimate behind the continuity of `J`: the
indicatrix of `T ∈ M_k(Ω; A)*_{‖j}` is bounded on `X ⊆ co K_j` by `C₀ sup |E_k(y − x)|`. -/
theorem theorem_4_2 (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x : EuclideanPoint (n + 1)) (M : ℝ), 0 ≤ M →
      (∀ y ∈ K, ‖𝔈 n (ckPolyFundamentalSolution n k (y - x))‖ ≤ M) →
        ‖𝔈 n (ckMeasureIndicatrix k μp μm x)‖ ≤ C₀ * M := sorry

/-! ## §5: the dual of `M̃^{(k)}(co Ω; A)` -/

/-- **[DB80, (5.1)], p. 177**: for fixed `f` and `φ`, `|T_f([u])| ≤ C sup_{[φ]∖ω_φ} |u|`. -/
theorem equation_5_1 (k : ℕ) {K Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hφV : ∀ y ∈ V, φ y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (M : ℝ),
      (∀ x ∈ tsupport φ \ V, ‖𝔈 n (u x)‖ ≤ M) → ‖ckFantappiePairing k u φ f‖ ≤ C * M := sorry

/-- **[DB80, Theorem 5.1], p. 180**, the continuity of `I⁻¹`: `p_K(f) = sup_{a∈K} |f(a)|` is the
supremum over the point evaluations `f(a) = ∫ E_k(a − t) Dᵏ(fφ)(t) dt`, `φ = 1` on `K`, and
these indicatrices are uniformly bounded on every compact `X ⊆ co K`. -/
theorem theorem_5_1_point_evaluation (k : ℕ) {K X Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hX : IsCompact X) (hKX : Disjoint K X) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) :
    (∀ a ∈ K, 𝔈 n (f a) =
      ckFantappiePairing k (fun t => ckPolyFundamentalSolution n k (a - t)) φ f) ∧
    ∃ M, ∀ a ∈ K, ∀ x ∈ X, ‖𝔈 n (ckPolyFundamentalSolution n k (a - x))‖ ≤ M := sorry

/-- **[DB80, §5], p. 178**: for `a ∈ K_j`, `E_k(a − x) ∈ M̃^{(k)}(co K_j; A)`. -/
theorem section_5_kernel_mem (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {a : EuclideanPoint (n + 1)} (ha : a ∈ K) :
    (fun t => ckPolyFundamentalSolution n k (a - t)) ∈ ckRightRegularAtInfinitySet k Kᶜ := sorry

/-- **[DB80, Theorem 5.1], p. 178**, `I` injective: if `T(f) = 0` for all `T`, then `f = 0` in
`Ω`. -/
theorem theorem_5_1_injective (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicSet k Ω)
    (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
      ∀ φ ∈ fantappieCutoffs K Ω, ckFantappiePairing k u φ f = 0) :
    EqOn f 0 Ω := sorry

/-- **[DB80, §5], pp. 178–179**: for `T` on `M̃^{(k)}(co Ω; A)`, `f(a) = T([E_k(a − x)])` is
smooth in `Ω`, `∂^α f(a) = T([∂^α E_k(a − x)])`, and `Dᵏf = 0`. -/
theorem section_5_monogenic (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n}
    (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    ContDiffOn ℝ ∞ (fun a => 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) Ω ∧
      EqOn (ckPointDirac^[k + 1]
        fun a => (𝔈 n).symm (𝕋 fun t => ckPolyFundamentalSolution n k (a - t))) 0 Ω := sorry

/-- **[DB80, Theorem 5.1 and (5.2)], pp. 178–179**, `I` onto: every `T` on `M̃^{(k)}(co Ω; A)` is
`T_f`, `f(a) = T([E_k(a − x)])`, `f ∈ M_k(Ω; A)`. -/
theorem theorem_5_1_surjective (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n}
    (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, f ∈ ckPolymonogenicSet k Ω ∧
      (∀ a, 𝔈 n (f a) = 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
        ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = ckFantappiePairing k u φ f := sorry

end CliffordAnalysis.Comparator.DB80
