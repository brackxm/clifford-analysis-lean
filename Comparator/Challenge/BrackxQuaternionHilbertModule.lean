/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFantappie

/-!
# The comparator challenge: [BraHM]

Generated from `CliffordAnalysis/Literature/BrackxQuaternionHilbertModule.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BraHM

local notation "ℍ" => Quaternion ℝ

/-- **[BraHM, §3 (i)], p. 4**: for each `k`, `g_k` is analytic in `co{0}`. -/
theorem section_3_i (k : ℕ) : AnalyticOnNhd ℝ (quaternionKernel k) {x | x ≠ 0} := sorry

/-- **[BraHM, §3 (ii)], p. 4**: for `k > 1`, `Dg_k = g_kD = g_{k−1}` in `co{0}`. -/
theorem section_3_ii {k : ℕ} (hk : 1 < k) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionKernel k) x = quaternionKernel (k - 1) x ∧
      quaternionRightDirac (quaternionKernel k) x = quaternionKernel (k - 1) x := sorry

/-- **[BraHM, §3 (iii)], p. 5**: for each `k`, `g_k ∈ L¹_loc(ℝ⁴; ℍ)`. -/
theorem section_3_iii (k : ℕ) : LocallyIntegrable (quaternionKernel (k + 1)) := sorry

/-- **[BraHM, §3], p. 5**: `Dᵏg_k = g_kDᵏ = δ`: `g_k` is a two-sided fundamental solution of
`Dᵏ`. -/
theorem section_3_fundamental {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac^[k] (quaternionOfFun (quaternionKernel k)) = quaternionDelta ∧
      quaternionDistributionalRightDirac^[k] (quaternionOfFun (quaternionKernel k)) =
        quaternionDelta := sorry

/-- **[BraHM, Theorem 4.1], p. 6** (Weierstrass): if `(fᵢ)` is a Cauchy sequence in `F_k(Ω, ℍ)`,
then it converges to a function `f ∈ F_k(Ω, ℍ)`, and the sequences `(Dʲfᵢ)` converge to `Dʲf`. -/
theorem theorem_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ i, ContDiffOn ℝ k (F i) Ω ∧ EqOn (quaternionDirac^[k] (F i)) 0 Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn F atTop K) :
    ∃ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ∧
      ∀ j, TendstoLocallyUniformlyOn (fun i => quaternionDirac^[j] (F i))
        (quaternionDirac^[j] f) atTop Ω := sorry

/-- **[BraHM, Theorem 4.1], p. 6**, the derivatives: if `(fᵢ)` is a Cauchy sequence in
`F_k(Ω, ℍ)` converging to `f`, the sequences of the partial derivatives `∂ⁿfᵢ` converge to `∂ⁿf`. -/
theorem theorem_4_1_derivatives {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} {f : EuclideanPoint 4 → ℍ}
    (hF : ∀ i, ContDiffOn ℝ k (F i) Ω ∧ EqOn (quaternionDirac^[k] (F i)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn F f atTop Ω) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ n (F i)) (iteratedFDeriv ℝ n f) atTop Ω := sorry

/-- **[BraHM, Corollary 4.2], p. 8**: for `K ⊆ Ω` compact and `φ ∈ D(Ω, ℝ)` identically `1` in
an open set containing `K`, `f(x) = ∫ g_k(x − t) Dᵏ(fφ)(t) dt⁴` for all `x ∈ K` and all
`f ∈ F_k(Ω, ℍ)`. -/
theorem corollary_4_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) {φ : EuclideanPoint 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    {x : EuclideanPoint 4} (hx : φ x = 1) :
    f x = ∫ t, quaternionKernel k (x - t) * (quaternionDirac^[k] fun y => φ y • f y) t := sorry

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
        T f = ∫ x, t x * (quaternionDirac^[k] fun y => φ y • f y) x := sorry

/-- **[BraHM, §5], p. 10**: `A_k(Ω, ℍ) = {f ∈ F_k(Ω, ℍ) : |Dʲf|, j = 0, 1, …, k − 1, are square
integrable over Ω}`. -/
theorem definition_A_k (k : ℕ) (Ω : Set (EuclideanPoint 4)) (f : EuclideanPoint 4 → ℍ) :
    IsQuaternionBergman k Ω f ↔
      ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω ∧
        ∀ j < k, Integrable (fun x => ‖(quaternionDirac^[j] f) x‖ ^ 2) (volume.restrict Ω) := sorry

/-- **[BraHM, Lemma 5.1], p. 10**: `A_k(Ω, ℍ)` is a subspace of `F_k(Ω, ℍ)`. -/
theorem lemma_5_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    IsQuaternionBergman k Ω (fun x => f x + g x) ∧ IsQuaternionBergman k Ω (fun x => f x * c) ∧
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) := sorry

/-- **[BraHM, Definition 5.1], p. 10**: `⟨f, g⟩_k = ∫_Ω ∑_{j<k} conj(Dʲf(x)) Dʲg(x) dx⁴` and
`‖f‖_k² = ⟨f, f⟩_k = ∫_Ω ∑_{j<k} |Dʲf|² dx⁴`. -/
theorem definition_5_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) :
    quaternionBergmanInner k Ω f g = ∫ x in Ω, ∑ j ∈ Finset.range k,
        star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x ∧
      quaternionBergmanInner k Ω f f = ((quaternionBergmanNorm k Ω f ^ 2 : ℝ) : ℍ) := sorry

/-- **[BraHM, Lemma 5.2 (i)], p. 11**: `⟨f, g + h⟩_k = ⟨f, g⟩_k + ⟨f, h⟩_k`. -/
theorem lemma_5_2_i {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g h : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (hh : IsQuaternionBergman k Ω h) :
    quaternionBergmanInner k Ω f (fun x => g x + h x) =
      quaternionBergmanInner k Ω f g + quaternionBergmanInner k Ω f h := sorry

/-- **[BraHM, Lemma 5.2 (ii)], p. 11**: `⟨f, g⟩_k = conj ⟨g, f⟩_k`. -/
theorem lemma_5_2_ii {k : ℕ} {Ω : Set (EuclideanPoint 4)} (f g : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner k Ω f g = star (quaternionBergmanInner k Ω g f) := sorry

/-- **[BraHM, Lemma 5.2 (iii)], p. 11**: `⟨f, gλ⟩_k = ⟨f, g⟩_k λ`. -/
theorem lemma_5_2_iii {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    quaternionBergmanInner k Ω f (fun x => g x * c) = quaternionBergmanInner k Ω f g * c := sorry

/-- **[BraHM, Lemma 5.2 (iv)], p. 11**: `|⟨f, g⟩_k| ≤ ‖f‖_k ‖g‖_k`. -/
theorem lemma_5_2_iv {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) :
    ‖quaternionBergmanInner k Ω f g‖ ≤ quaternionBergmanNorm k Ω f * quaternionBergmanNorm k Ω g := sorry

/-- **[BraHM, Lemma 5.2 (v)], p. 11**: `‖f‖_k ≥ 0` and `‖f‖_k = 0 ⇔ f = 0`. -/
theorem lemma_5_2_v {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    0 ≤ quaternionBergmanNorm k Ω f ∧ (quaternionBergmanNorm k Ω f = 0 ↔ EqOn f 0 Ω) := sorry

/-- **[BraHM, Lemma 5.2 (vi)], p. 11**: `‖f + g‖_k ≤ ‖f‖_k + ‖g‖_k`. -/
theorem lemma_5_2_vi {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x + g x) ≤
      quaternionBergmanNorm k Ω f + quaternionBergmanNorm k Ω g := sorry

/-- **[BraHM, Theorem 5.1], p. 11**: if `f ∈ A_k(Ω, ℍ)` and `t ∈ Ω`, then
`|f(t)| ≤ (√(2k)/π) max_{0≤j≤k−1} |R(t)^{j−2}/√(j!)| ‖f‖_k`, `R(t) = d(t, ∂Ω)`. -/
theorem theorem_5_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) {t : EuclideanPoint 4} {r : ℝ}
    (hr : 0 < r) (hsub : euclideanClosedBall t r ⊆ Ω) {M : ℝ}
    (hM : ∀ j < k, r ^ ((j : ℤ) - 2) / √(j.factorial : ℝ) ≤ M) :
    ‖f t‖ ≤ √(2 * k) / Real.pi * M * quaternionBergmanNorm k Ω f := sorry

/-- **[BraHM, Corollary 5.1], p. 12**: the system of seminorms `{p_m}` of `F_k(Ω, ℍ)` is weaker on
`A_k(Ω, ℍ)` than the norm `‖·‖_k`: `p_m(f) ≤ C ‖f‖_k`. -/
theorem corollary_5_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {K : Set (EuclideanPoint 4)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
      ∀ t ∈ K, ‖f t‖ ≤ C * quaternionBergmanNorm k Ω f := sorry

/-- **[BraHM, Theorem 5.2], p. 13**: `A_k(Ω, ℍ)` is complete. -/
theorem theorem_5_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ i, IsQuaternionBergman k Ω (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, quaternionBergmanNorm k Ω (fun x => F r x - F s x) < ε) :
    ∃ f, IsQuaternionBergman k Ω f ∧
      Tendsto (fun i => quaternionBergmanNorm k Ω (fun x => f x - F i x)) atTop (𝓝 0) := sorry

/-- **[BraHM, §5], p. 15**, the reproducing kernel: `A_k(Ω, ℍ)` is a right-Hilbert space over `ℍ`;
for `t ∈ Ω` the bounded right-`ℍ`-functional `T_t(f) = f(t)` is represented by `g_t ∈ A_k(Ω, ℍ)`, and
`K(x, t) = g_t(x)` satisfies `conj K(x, t) = K(t, x)` and `f(t) = ⟨K(x, t), f(x)⟩_k` for all
`f ∈ A_k(Ω, ℍ)`. -/
theorem reproducing_kernel {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    ∃ K : EuclideanPoint 4 → EuclideanPoint 4 → ℍ,
      (∀ t ∈ Ω, IsQuaternionBergman k Ω (fun x => K x t)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ω, star (K x t) = K t x) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ t ∈ Ω,
        f t = quaternionBergmanInner k Ω (fun x => K x t) f := sorry

/-- **[BraHM, Lemma 6.4], p. 18**: for each `i < k`, `A_i(Ω, ℍ)` is a closed subspace of
`A_k(Ω, ℍ)`, with the norm of `A_i(Ω, ℍ)`. -/
theorem lemma_6_4 {i k : ℕ} (hik : i < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman i Ω f →
      IsQuaternionBergman k Ω f ∧ quaternionBergmanNorm k Ω f = quaternionBergmanNorm i Ω f) ∧
    ∀ (F : ℕ → EuclideanPoint 4 → ℍ) (f : EuclideanPoint 4 → ℍ),
      (∀ n, IsQuaternionBergman i Ω (F n)) → IsQuaternionBergman k Ω f →
      Tendsto (fun n => quaternionBergmanNorm k Ω (fun x => f x - F n x)) atTop (𝓝 0) →
      IsQuaternionBergman i Ω f := sorry

/-- **[BraHM, §6], pp. 19–20**: for `Ω` bounded and connected, `A_k(Ω, ℍ)` has a denumerable
complete orthonormal system `(ψ_i)`: `⟨ψ_i, ψ_j⟩_k = δ_{ij}` and `f = ∑_i ψ_i ⟨ψ_i, f⟩_k` in
`‖·‖_k` for every `f ∈ A_k(Ω, ℍ)`; so `A_k(Ω, ℍ)` is separable. -/
theorem section_6_basis {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) :
    ∃ ψ : ℕ → EuclideanPoint 4 → ℍ, (∀ i, IsQuaternionBergman k Ω (ψ i)) ∧
      (∀ i j, quaternionBergmanInner k Ω (ψ i) (ψ j) = if i = j then 1 else 0) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
        Tendsto (fun N => quaternionBergmanNorm k Ω (fun x => f x -
          ∑ i ∈ Finset.range N, ψ i x * quaternionBergmanInner k Ω (ψ i) f)) atTop (𝓝 0) := sorry

end CliffordAnalysis.Comparator.BraHM
