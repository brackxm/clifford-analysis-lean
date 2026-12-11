/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanFunctionalCompletion

/-!
# [Bra74]: On the inductive limit of quaternion Hilbert spaces with reproducing kernel

F. Brackx, "On the inductive limit of quaternion Hilbert spaces with reproducing kernel,"
*Bulletin de la Société Royale des Sciences de Liège* 43(11–12), 568–574, 1974.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting is [BraHM]'s: `f : ℝ⁴ → ℍ`, `A_k(Ω, ℍ)`
(`IsQuaternionBergman k Ω`) with `⟨·, ·⟩_k` and `‖·‖_k`, and its reproducing kernel `K_k(x, t)`
(`quaternionBergmanKernel k Ω`); `A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)`.

Where the formal statement departs from the paper:

* `Ω` is open; the paper's `Ω` is also bounded and connected, which the statements do not need;
* in Lemma 2.1 "closed subspace" is: `A_k ⊆ A_{k+1}`, and a `‖·‖_{k+1}`-limit of functions of `A_k`
  belongs to `A_k`;
* the seminorms `p_γ` of Definition 2.1 are not defined: Lemma 3.1, `‖f‖ ≤ C p_γ(f)` with `C = 1`,
  `γ = (1, 1, …)`, is stated as `‖f‖ ≤ ∑ᵢ ‖fᵢ‖_{kᵢ}` for every finite decomposition `f = ∑ᵢ fᵢ`,
  `fᵢ ∈ A_{kᵢ}`, `p_γ(f)` being the infimum of these sums; the norm of `A(Ω, ℍ)` is `‖·‖_N` for any
  `N` with `f ∈ A_N`, which §3's finite sum is;
* `t ∈ Ω₀`, `lim_k K_k(t, t) = C_t² < ∞`, is `K_k(t, t) → c`, `C_t = √c`; a Cauchy sequence of
  `A(Ω, ℍ)` is a sequence `fₙ ∈ A_{kₙ}`, `kₙ ≥ 1`, Cauchy for the norms `‖fₘ − fₙ‖_{max(kₘ, kₙ)}`;
* in Lemma 4.5 and Definition 4.3 the kernels are indexed from `k = 1`;
* in Corollary 3.1 "separable" is a sequence `Sᵢ ∈ A_{kᵢ}` within any `ε` of each `f ∈ A_k` in the
  norm of `A_{max(k, kᵢ)}`;
* the completion `Â(Ω, ℍ)` of §4, classes of Cauchy sequences, is mathlib's
  `UniformSpace.Completion` of the real pre-Hilbert space `A(Ω, ℍ)` (`QuaternionBergmanUnion`,
  its functions taken to vanish off `Ω`, with `Re ⟨·, ·⟩`); a Cauchy sequence `f = (fₙ)` is
  represented by its limit `f̂` there, and the paper's `L` (the Cauchy sequences with `fₙ(t) → 0` on
  `Ω₀`) by the subspace of the limits generating `0` (`FunctionalCompletion.nullSpace`); the
  quaternion inner product `⟨f̂, ĝ⟩ = lim ⟨fₙ, gₙ⟩` is
  `Re ⟨f̂, ĝ⟩ + Re ⟨f̂i, ĝ⟩ i + Re ⟨f̂j, ĝ⟩ j + Re ⟨f̂k, ĝ⟩ k` (`completionQuaternionInner`);
* `A_r(Ω, ℍ)` (Definitions 4.1–4.2) is the type `QuaternionFunctionalCompletion`: the orthogonal
  complement `L^⊥ = P Â`, each element read as the function `Ω₀ → ℍ` it generates; its real inner
  product is `Re ⟨·, ·⟩_r`, its quaternion one `⟨f_r, g_r⟩_r = ⟨Pf̂, Pĝ⟩`
  (`QuaternionFunctionalCompletion.quaternionInner`);
* in Lemma 4.4 "generate the same function" is `fₙ(y) − gₙ(y) → 0` on `Ω₀`;
* in Theorem 4.2, `K_∞(·, t)` belongs to `A_r(Ω, ℍ)` and reproduces, and the uniqueness the
  proof invokes is stated on its own (`theorem_4_2_unique`); in Theorem 4.3 "`A₀` a dense subspace of `A_r`" is: each restriction to `Ω₀`
  of an `f ∈ A_k(Ω, ℍ)` is a function of `A_r(Ω, ℍ)`, and they come within any `ε` of every
  `g ∈ A_r(Ω, ℍ)`.

Each declaration's docstring gives the page. This file is [Bra74]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology UniformSpace

open ClassicalAnalysis

namespace CliffordAnalysis.Bra74

local notation "ℍ" => Quaternion ℝ

/-- **[Bra74, Lemma 2.1], p. 568**: `A_k` is a closed subspace of `A_{k+1}`, for all `k ∈ ℕ`. -/
theorem lemma_2_1 (k : ℕ) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → IsQuaternionBergman (k + 1) Ω f) ∧
    ∀ (F : ℕ → EuclideanPoint 4 → ℍ) (f : EuclideanPoint 4 → ℍ),
      (∀ n, IsQuaternionBergman k Ω (F n)) → IsQuaternionBergman (k + 1) Ω f →
      Tendsto (fun n => quaternionBergmanNorm (k + 1) Ω (fun x => f x - F n x)) atTop (𝓝 0) →
      IsQuaternionBergman k Ω f :=
  ⟨fun _ hf => hf.mono hΩ (Nat.le_succ k),
    fun _ _ hF hf hlim => isQuaternionBergman_of_tendsto (Nat.lt_succ_self k) hΩ hF hf hlim⟩

/-- **[Bra74, Lemma 2.2], p. 568**: the norm induced by `A_{k+1}` on `A_k` is the same as the norm
of `A_k` itself. -/
theorem lemma_2_2 (k : ℕ) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    quaternionBergmanNorm (k + 1) Ω f = quaternionBergmanNorm k Ω f :=
  quaternionBergmanNorm_eq_of_le hΩ (Nat.le_succ k) hf

/-- **[Bra74, §3], p. 569**: for `f, g ∈ A(Ω, ℍ)`, `⟨f, g⟩ = ∫_Ω ∑_j conj(Dʲf) Dʲg dx⁴`, the sum in
the integrand reducing to a finite one: for `f ∈ A_k`, `⟨f, g⟩_n = ⟨f, g⟩_k` for every `n ≥ k`. -/
theorem section_3_inner {k n : ℕ} (hkn : k ≤ n) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    quaternionBergmanInner n Ω f g = quaternionBergmanInner k Ω f g :=
  quaternionBergmanInner_eq_of_le hΩ hkn hf

/-- **[Bra74, Lemma 3.1], p. 569**: there exist a constant `C > 0` and a seminorm `p_γ` with
`‖f‖ ≤ C p_γ(f)` for all `f ∈ A`; namely `C = 1`, `γ = (1, 1, …)`:
`‖f‖ ≤ ∑ᵢ ‖fᵢ‖_{kᵢ}` for every finite decomposition `f = ∑ᵢ fᵢ`, `fᵢ ∈ A_{kᵢ}`. -/
theorem lemma_3_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {N : ℕ} (m : ℕ) {kk : ℕ → ℕ}
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ i < m, IsQuaternionBergman (kk i) Ω (F i))
    (hN : ∀ i < m, kk i ≤ N) :
    IsQuaternionBergman N Ω (fun x => ∑ i ∈ Finset.range m, F i x) ∧
      quaternionBergmanNorm N Ω (fun x => ∑ i ∈ Finset.range m, F i x) ≤
        ∑ i ∈ Finset.range m, quaternionBergmanNorm (kk i) Ω (F i) :=
  quaternionBergmanNorm_sum_le hΩ m hF hN

/-- **[Bra74, Corollary 3.1], p. 570**: `A(Ω, ℍ)` is separable for the norm `‖·‖`: there are
`Sᵢ ∈ A_{kᵢ}` with every `f ∈ A_k` within any `ε` of some `Sᵢ` in the norm of `A_{max(k, kᵢ)}`. -/
theorem corollary_3_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    ∃ (kk : ℕ → ℕ) (S : ℕ → EuclideanPoint 4 → ℍ), (∀ i, IsQuaternionBergman (kk i) Ω (S i)) ∧
      ∀ (k : ℕ) (f : EuclideanPoint 4 → ℍ), IsQuaternionBergman k Ω f → ∀ ε > 0, ∃ i,
        quaternionBergmanNorm (max k (kk i)) Ω (fun x => f x - S i x) < ε :=
  exists_seq_dense_quaternionBergman hΩ

/-- **[Bra74, Lemma 4.1], p. 570**: for all `f ∈ A` and all `t ∈ Ω₀`, `|f(t)| ≤ C_t ‖f‖`. -/
theorem lemma_4_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {t : EuclideanPoint 4} (ht : t ∈ Ω) {c : ℝ}
    (hc : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 c))
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    ‖f t‖ ≤ √c * quaternionBergmanNorm k Ω f :=
  norm_le_sqrt_mul_of_tendsto hΩ ht hc hk hf

/-- **[Bra74, Lemma 4.2], p. 570**: the sequence `(fₙ(y))` of values taken by the functions `fₙ` of
a Cauchy sequence `f = (fₙ)` of `A` at the fixed point `y ∈ Ω₀` converges in `ℍ`. -/
theorem lemma_4_2 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {y : EuclideanPoint 4}
    (hy : y ∈ Ω) {c : ℝ}
    (hc : Tendsto (fun k => (quaternionBergmanKernel k Ω y y).re) atTop (𝓝 c))
    {kk : ℕ → ℕ} (hkk : ∀ n, 0 < kk n) {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) :
    ∃ L : ℍ, Tendsto (fun n => F n y) atTop (𝓝 L) :=
  exists_tendsto_apply_of_cauchy hΩ hy hc hkk hF hC

/-- **[Bra74, Lemma 4.5], pp. 572–573**: for fixed `t ∈ Ω₀`, the sequence of reproducing kernels
`K(x, t) = (K_k(x, t))` is a Cauchy sequence in `A(Ω, ℍ)`:
`‖K_m(x, t) − K_n(x, t)‖² = K_m(t, t) − K_n(t, t)`, `m > n`. -/
theorem lemma_4_5 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {t : EuclideanPoint 4}
    (ht : t ∈ Ω) {d : ℝ} (hct : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 d)) :
    (∀ n m : ℕ, 0 < n → n ≤ m → quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t -
        quaternionBergmanKernel n Ω x t) ^ 2 =
      quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t) ^ 2 -
        quaternionBergmanNorm n Ω (fun x => quaternionBergmanKernel n Ω x t) ^ 2) ∧
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, quaternionBergmanNorm (max (m + 1) (n + 1)) Ω
      (fun y => quaternionBergmanKernel (m + 1) Ω y t - quaternionBergmanKernel (n + 1) Ω y t) < ε :=
  ⟨fun _ _ hn hnm => quaternionBergmanNorm_kernel_sub_sq hn hnm hΩ ht,
    cauchy_quaternionBergmanKernel hΩ ht hct⟩

/-- **[Bra74, Definition 4.3], p. 573**: for each `(x, t) ∈ Ω₀ × Ω₀`,
`K_∞(x, t) = lim_k K_k(x, t)` exists. -/
theorem definition_4_3 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {x t : EuclideanPoint 4}
    (hx : x ∈ Ω) (ht : t ∈ Ω) {c d : ℝ}
    (hcx : Tendsto (fun k => (quaternionBergmanKernel k Ω x x).re) atTop (𝓝 c))
    (hct : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 d)) :
    ∃ L : ℍ, Tendsto (fun k => quaternionBergmanKernel (k + 1) Ω x t) atTop (𝓝 L) :=
  exists_tendsto_quaternionBergmanKernel hΩ hx ht hcx hct

/-- **[Bra74, §4], p. 570**: the completed space `Â(Ω, ℍ)` of `A(Ω, ℍ)` with
`⟨f̂, ĝ⟩_Â = lim ⟨fₙ, gₙ⟩` and `‖f̂‖_Â = lim ‖fₙ‖`, for Cauchy sequences `fₙ ∈ A_{kₙ}`,
`gₙ ∈ A_{lₙ}` with classes `f̂`, `ĝ`, is a Hilbert space containing `A` as a dense subspace. -/
theorem section_4_completion {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {kk ll : ℕ → ℕ}
    {F G : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hG : ∀ n, IsQuaternionBergman (ll n) Ω (G n)) {f g : Completion (QuaternionBergmanUnion hΩ)}
    (hf : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 f))
    (hg : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hG n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 g)) :
    (Tendsto (fun n => quaternionBergmanInner (max (kk n) (ll n)) Ω (F n) (G n)) atTop
        (𝓝 (QuaternionFunctionalCompletion.completionQuaternionInner f g)) ∧
      Tendsto (fun n => quaternionBergmanNorm (kk n) Ω (F n)) atTop (𝓝 ‖f‖)) ∧
    CompleteSpace (Completion (QuaternionBergmanUnion hΩ)) ∧
      DenseRange ((↑) : QuaternionBergmanUnion hΩ → Completion (QuaternionBergmanUnion hΩ)) :=
  ⟨QuaternionFunctionalCompletion.tendsto_quaternionBergmanInner hF hG hf hg, inferInstance,
    Completion.denseRange_coe⟩

/-- **[Bra74, Definition 4.1], p. 571**: a Cauchy sequence `f = (fₙ)` of `A` generates the function
`f_r(y) = lim fₙ(y)`, `y ∈ Ω₀`, of `A_r(Ω, ℍ)`, and `A_r = {f_r : f ∈ Â which generates f_r}`. -/
theorem definition_4_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ (kk : ℕ → ℕ) (F : ℕ → EuclideanPoint 4 → ℍ), (∀ n, IsQuaternionBergman (kk n) Ω (F n)) →
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) →
      ∃ f_r : QuaternionFunctionalCompletion hΩ, ∀ y : quaternionOmegaZero Ω,
        Tendsto (fun n => F n y) atTop (𝓝 (f_r y))) ∧
    ∀ f_r : QuaternionFunctionalCompletion hΩ, ∃ (kk : ℕ → ℕ) (F : ℕ → EuclideanPoint 4 → ℍ),
      (∀ n, IsQuaternionBergman (kk n) Ω (F n)) ∧ (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) ∧
      ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y) atTop (𝓝 (f_r y)) :=
  ⟨fun _ _ hF hC => QuaternionFunctionalCompletion.exists_tendsto_of_cauchy hF hC,
    QuaternionFunctionalCompletion.exists_cauchy_tendsto⟩

/-- **[Bra74, Lemma 4.3], p. 571**: the subspace `L` of `Â`, the Cauchy sequences with
`lim fₙ(t) = 0` for all `t ∈ Ω₀`, is closed in `Â`. -/
theorem lemma_4_3 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {kk : ℕ → ℕ}
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    {f : Completion (QuaternionBergmanUnion hΩ)}
    (hf : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 f)) :
    (f ∈ FunctionalCompletion.nullSpace (quaternionEval hΩ) ↔
      ∀ t : quaternionOmegaZero Ω, Tendsto (fun n => F n t) atTop (𝓝 0)) ∧
    IsClosed (FunctionalCompletion.nullSpace (quaternionEval hΩ) :
      Set (Completion (QuaternionBergmanUnion hΩ))) :=
  ⟨QuaternionFunctionalCompletion.mem_nullSpace_iff_tendsto hF hf,
    FunctionalCompletion.isClosed_nullSpace _⟩

/-- **[Bra74, Corollary 4.3], p. 571**: each `f ∈ Â` has a unique decomposition `f = Qf + Pf`,
`Qf ∈ L`, `Pf ∈ L^⊥`. -/
theorem corollary_4_3 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (f : Completion (QuaternionBergmanUnion hΩ)) :
    ∃! p : Completion (QuaternionBergmanUnion hΩ) × Completion (QuaternionBergmanUnion hΩ),
      p.1 ∈ FunctionalCompletion.nullSpace (quaternionEval hΩ) ∧
        p.2 ∈ (FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ ∧ f = p.1 + p.2 :=
  FunctionalCompletion.existsUnique_add_mem_nullSpace _ f

/-- **[Bra74, Lemma 4.4], pp. 571–572**: two Cauchy sequences `f` and `g` of `A` generate the same
function in `A_r` iff `f − g ∈ L`. -/
theorem lemma_4_4 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {kk ll : ℕ → ℕ}
    {F G : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hG : ∀ n, IsQuaternionBergman (ll n) Ω (G n)) {f g : Completion (QuaternionBergmanUnion hΩ)}
    (hf : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 f))
    (hg : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hG n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 g)) :
    (∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y - G n y) atTop (𝓝 0)) ↔
      f - g ∈ FunctionalCompletion.nullSpace (quaternionEval hΩ) :=
  QuaternionFunctionalCompletion.tendsto_sub_iff_sub_mem_nullSpace hF hG hf hg

/-- **[Bra74, Definition 4.2], p. 572**: if `f` (resp. `g`) generates `f_r` (resp. `g_r`),
`⟨f_r, g_r⟩_r = ⟨Pf, Pg⟩_Â` and `‖f_r‖_r = ‖Pf‖_Â`; these are an inner product and its norm. -/
theorem definition_4_2 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (f g : Completion (QuaternionBergmanUnion hΩ)) :
    QuaternionFunctionalCompletion.quaternionInner
        (FunctionalCompletion.ofCompletion (quaternionEval hΩ) f)
        (FunctionalCompletion.ofCompletion (quaternionEval hΩ) g) =
      QuaternionFunctionalCompletion.completionQuaternionInner
        ((FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ.starProjection f)
        ((FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ.starProjection g) ∧
    ‖FunctionalCompletion.ofCompletion (quaternionEval hΩ) f‖ =
      ‖(FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ.starProjection f‖ :=
  ⟨rfl, rfl⟩

/-- **[Bra74, Theorem 4.1], p. 572**: `A_r(Ω, ℍ)` is complete. -/
theorem theorem_4_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    CompleteSpace (QuaternionFunctionalCompletion hΩ) :=
  inferInstance

/-- **[Bra74, Theorem 4.2], p. 573**: `K_∞(x, t)` is the reproducing kernel of `A_r(Ω, ℍ)`: for
`t ∈ Ω₀`, `K_∞(·, t) ∈ A_r` and `⟨K_∞(x, t), f_r(x)⟩_r = f_r(t)` for every `f_r ∈ A_r`. -/
theorem theorem_4_2 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω) :
    ∃ K : QuaternionFunctionalCompletion hΩ,
      (∀ x : quaternionOmegaZero Ω, K x = quaternionBergmanKernelLim Ω x t) ∧
      ∀ f_r : QuaternionFunctionalCompletion hΩ,
        QuaternionFunctionalCompletion.quaternionInner K f_r = f_r t :=
  ⟨_, fun x => QuaternionFunctionalCompletion.kernelLim_apply t x,
    QuaternionFunctionalCompletion.quaternionInner_kernelLim t⟩

/-- **[Bra74, Theorem 4.2], proof, p. 573**: the reproducing kernel is unique: an element `K` of
`A_r(Ω, ℍ)` with `⟨K(x), f_r(x)⟩_r = f_r(t)` for every `f_r ∈ A_r` is `K_∞(·, t)` on `Ω₀`. -/
theorem theorem_4_2_unique {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω)
    {K : QuaternionFunctionalCompletion hΩ}
    (hK : ∀ f_r : QuaternionFunctionalCompletion hΩ,
      QuaternionFunctionalCompletion.quaternionInner K f_r = f_r t) :
    ∀ x : quaternionOmegaZero Ω, K x = quaternionBergmanKernelLim Ω x t := fun x => by
  rw [QuaternionFunctionalCompletion.eq_kernelLim_of_quaternionInner t hK,
    QuaternionFunctionalCompletion.kernelLim_apply]

/-- **[Bra74, Theorem 4.3], p. 573**: `A₀(Ω, ℍ) = {f₀ : ∃ f ∈ A(Ω, ℍ), f(x) = f₀(x), x ∈ Ω₀}` is a
dense subspace of `A_r(Ω, ℍ)`. -/
theorem theorem_4_3 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    (∀ (k : ℕ) (f : EuclideanPoint 4 → ℍ), IsQuaternionBergman k Ω f →
      ∃ f₀ : QuaternionFunctionalCompletion hΩ, ∀ x : quaternionOmegaZero Ω, f₀ x = f x) ∧
    ∀ (f_r : QuaternionFunctionalCompletion hΩ), ∀ ε > 0, ∃ (k : ℕ) (f : EuclideanPoint 4 → ℍ),
      IsQuaternionBergman k Ω f ∧ ∃ f₀ : QuaternionFunctionalCompletion hΩ,
        (∀ x : quaternionOmegaZero Ω, f₀ x = f x) ∧ ‖f_r - f₀‖ < ε :=
  ⟨fun _ _ hf => QuaternionFunctionalCompletion.exists_eq_restrict hf,
    fun g _ hε => QuaternionFunctionalCompletion.exists_restrict_norm_sub_lt g hε⟩

/-- **[Bra74, Theorem 4.4], p. 574**: `A_r(Ω, ℍ)` is separable. -/
theorem theorem_4_4 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) :
    TopologicalSpace.SeparableSpace (QuaternionFunctionalCompletion hΩ) :=
  inferInstance

end CliffordAnalysis.Bra74
