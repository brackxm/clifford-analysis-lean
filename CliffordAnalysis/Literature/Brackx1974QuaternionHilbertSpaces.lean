/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanInductiveLimit
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanSeparable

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
* not stated, because they need the completion of
  `A(Ω, ℍ)` by classes of Cauchy sequences: Definitions 4.1–4.2, Lemmas 4.3–4.4, Corollary 4.3 and
  Theorems 4.1–4.4 (the functional-completed space `A_r(Ω, ℍ)` with reproducing kernel `K_∞`).

Each declaration's docstring gives the page. This file is [Bra74]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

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

end CliffordAnalysis.Bra74
