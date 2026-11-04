/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionBergmanKernel

/-!
# The inductive limit of the spaces `A_k(Ω, ℍ)`

[Bra74] for `f : ℝ⁴ → ℍ`: the spaces `A_k(Ω, ℍ)` increase with `k`, each closed in the next with
the same norm ([Bra74, Lemmas 2.1–2.2], from [BraHM, Lemma 6.4]); on their union `A(Ω, ℍ)` the
inner product `⟨f, g⟩ = ⟨f, g⟩_k`, `f, g ∈ A_k`, does not depend on `k`, and
`‖f‖ ≤ ∑ᵢ ‖fᵢ‖_{kᵢ}` for every finite decomposition `f = ∑ᵢ fᵢ` ([Bra74, §3, Lemma 3.1]).

The reproducing kernels `K_k(x, t)` (`quaternionBergmanKernel`, from [BraHM, §5]) satisfy
`K_k(t, t) = ‖K_k(·, t)‖_k²` and `|f(t)| ≤ K_k(t, t)^{1/2} ‖f‖_k`; `K_k(t, t)` increases with `k`,
and `‖K_m(·, t) − K_n(·, t)‖_m² = K_m(t, t) − K_n(t, t)` for `m ≥ n` ([Bra74, Lemma 4.5]).  On the
set `Ω₀` where `K_k(t, t)` stays bounded, `|f(t)| ≤ C_t ‖f‖` on `A(Ω, ℍ)` ([Bra74, Lemma 4.1]).

The paper's own statements: `Literature/Brackx1974QuaternionHilbertSpaces.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

/-! ## The kernels `K_k` -/

open scoped Classical in
/-- **The reproducing kernel `K_k(x, t)` of `A_k(Ω, ℍ)`** [BraHM, §5], `0` unless `k ≥ 1` and `Ω` is
open. -/
def quaternionBergmanKernel (k : ℕ) (Ω : Set (EuclideanPoint 4)) :
    EuclideanPoint 4 → EuclideanPoint 4 → ℍ :=
  if h : 0 < k ∧ IsOpen Ω then (exists_quaternionBergmanKernel h.1 h.2).choose else fun _ _ => 0

theorem quaternionBergmanKernel_spec (hk : 0 < k) (hΩ : IsOpen Ω) :
    (∀ t ∈ Ω, IsQuaternionBergman k Ω (fun x => quaternionBergmanKernel k Ω x t)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ω, star (quaternionBergmanKernel k Ω x t) = quaternionBergmanKernel k Ω t x) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ t ∈ Ω,
        f t = quaternionBergmanInner k Ω (fun x => quaternionBergmanKernel k Ω x t) f := by
  have h : 0 < k ∧ IsOpen Ω := ⟨hk, hΩ⟩
  rw [quaternionBergmanKernel, dite_eq_left h]
  exact (exists_quaternionBergmanKernel hk hΩ).choose_spec

theorem quaternionBergmanKernel_mem (hk : 0 < k) (hΩ : IsOpen Ω) {t : EuclideanPoint 4}
    (ht : t ∈ Ω) : IsQuaternionBergman k Ω (fun x => quaternionBergmanKernel k Ω x t) :=
  (quaternionBergmanKernel_spec hk hΩ).1 t ht

theorem eq_quaternionBergmanInner_kernel (hk : 0 < k) (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) {t : EuclideanPoint 4} (ht : t ∈ Ω) :
    f t = quaternionBergmanInner k Ω (fun x => quaternionBergmanKernel k Ω x t) f :=
  (quaternionBergmanKernel_spec hk hΩ).2.2 f hf t ht

/-- **`K_k(t, t) = ‖K_k(·, t)‖_k²`**. -/
theorem quaternionBergmanKernel_self (hk : 0 < k) (hΩ : IsOpen Ω) {t : EuclideanPoint 4}
    (ht : t ∈ Ω) : quaternionBergmanKernel k Ω t t =
      ((quaternionBergmanNorm k Ω (fun x => quaternionBergmanKernel k Ω x t) ^ 2 : ℝ) : ℍ) := by
  rw [eq_quaternionBergmanInner_kernel hk hΩ (quaternionBergmanKernel_mem hk hΩ ht) ht,
    quaternionBergmanInner_self (quaternionBergmanKernel_mem hk hΩ ht)]

/-- **`|f(t)| ≤ ‖K_k(·, t)‖_k ‖f‖_k = K_k(t, t)^{1/2} ‖f‖_k`**. -/
theorem norm_le_kernel_mul (hk : 0 < k) (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) {t : EuclideanPoint 4} (ht : t ∈ Ω) :
    ‖f t‖ ≤ quaternionBergmanNorm k Ω (fun x => quaternionBergmanKernel k Ω x t) *
      quaternionBergmanNorm k Ω f := by
  rw [eq_quaternionBergmanInner_kernel hk hΩ hf ht]
  exact norm_quaternionBergmanInner_le hΩ (quaternionBergmanKernel_mem hk hΩ ht) hf

/-- **`K_k(t, t)` increases with `k`**: `‖K_k(·, t)‖_k ≤ ‖K_m(·, t)‖_m` for `1 ≤ k ≤ m`. -/
theorem quaternionBergmanNorm_kernel_mono (hk : 0 < k) {m : ℕ} (hkm : k ≤ m) (hΩ : IsOpen Ω)
    {t : EuclideanPoint 4} (ht : t ∈ Ω) :
    quaternionBergmanNorm k Ω (fun x => quaternionBergmanKernel k Ω x t) ≤
      quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t) := by
  have hm : 0 < m := hk.trans_le hkm
  have hKk := quaternionBergmanKernel_mem hk hΩ ht
  set a := quaternionBergmanNorm k Ω (fun x => quaternionBergmanKernel k Ω x t)
  set b := quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t)
  have ha0 : 0 ≤ a := quaternionBergmanNorm_nonneg _
  have hb0 : 0 ≤ b := quaternionBergmanNorm_nonneg _
  -- `a² = K_k(t, t) = ⟨K_m(·, t), K_k(·, t)⟩_m`, at most `b a`
  have h1 : a ^ 2 ≤ b * a := by
    have h := norm_le_kernel_mul hm hΩ (hKk.mono hΩ hkm) ht
    rw [quaternionBergmanNorm_eq_of_le hΩ hkm hKk, quaternionBergmanKernel_self hk hΩ ht,
      Quaternion.norm_coe, Real.norm_of_nonneg (sq_nonneg _)] at h
    exact h
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hb0
  · nlinarith

/-! ## [Bra74, Lemma 4.5] -/

theorem norm_sub_sq_quaternion (a b : ℍ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  ring

theorem integral_re_quaternion {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℍ}
    (hF : Integrable F μ) : ∫ a, (F a).re ∂μ = (∫ a, F a ∂μ).re :=
  ((QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap).integral_comp_comm hF

/-- **`‖f − g‖_k² = ‖f‖_k² + ‖g‖_k² − 2 Re ⟨f, g⟩_k`**. -/
theorem quaternionBergmanNorm_sub_sq_eq (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x - g x) ^ 2 = quaternionBergmanNorm k Ω f ^ 2 +
      quaternionBergmanNorm k Ω g ^ 2 - 2 * (quaternionBergmanInner k Ω f g).re := by
  rw [quaternionBergmanNorm_sub_sq hΩ hf hg, quaternionBergmanNorm_sq, quaternionBergmanNorm_sq,
    quaternionBergmanInner, ← integral_re_quaternion (hf.integrable_sum_star_mul hΩ hg)]
  have hA := hf.integrable_sum_sq
  have hB := hg.integrable_sum_sq
  have hC : Integrable (fun x => 2 * (∑ j ∈ Finset.range k,
      star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x).re) (volume.restrict Ω) :=
    (((QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap).integrable_comp
      (hf.integrable_sum_star_mul hΩ hg)).const_mul 2
  have e := integral_sub (hA.add hB) hC
  simp only [Pi.add_apply] at e
  rw [← integral_add hA hB, ← integral_const_mul, ← e]
  have hre : ∀ (s : Finset ℕ) (F : ℕ → ℍ), (∑ i ∈ s, F i).re = ∑ i ∈ s, (F i).re := fun s F =>
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) F s
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hre, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    norm_sub_sq_quaternion]

/-- **[Bra74, Lemma 4.5]**: `‖K_m(·, t) − K_n(·, t)‖_m² = K_m(t, t) − K_n(t, t)` for `1 ≤ n ≤ m`. -/
theorem quaternionBergmanNorm_kernel_sub_sq {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hΩ : IsOpen Ω)
    {t : EuclideanPoint 4} (ht : t ∈ Ω) :
    quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t -
        quaternionBergmanKernel n Ω x t) ^ 2 =
      quaternionBergmanNorm m Ω (fun x => quaternionBergmanKernel m Ω x t) ^ 2 -
        quaternionBergmanNorm n Ω (fun x => quaternionBergmanKernel n Ω x t) ^ 2 := by
  have hm : 0 < m := hn.trans_le hnm
  have hKn := quaternionBergmanKernel_mem hn hΩ ht
  have hKm := quaternionBergmanKernel_mem hm hΩ ht
  have hinner : quaternionBergmanInner m Ω (fun x => quaternionBergmanKernel m Ω x t)
      (fun x => quaternionBergmanKernel n Ω x t) =
      ((quaternionBergmanNorm n Ω (fun x => quaternionBergmanKernel n Ω x t) ^ 2 : ℝ) : ℍ) := by
    rw [← eq_quaternionBergmanInner_kernel hm hΩ (hKn.mono hΩ hnm) ht,
      quaternionBergmanKernel_self hn hΩ ht]
  rw [quaternionBergmanNorm_sub_sq_eq hΩ hKm (hKn.mono hΩ hnm), hinner, Quaternion.re_coe,
    quaternionBergmanNorm_eq_of_le hΩ hnm hKn]
  ring

/-! ## [Bra74, §3]: the union `A(Ω, ℍ)` -/

/-- **[Bra74, Lemma 3.1]**: for a finite decomposition `f = ∑ᵢ fᵢ`, `fᵢ ∈ A_{kᵢ}`, and `N ≥ kᵢ`,
`‖f‖_N ≤ ∑ᵢ ‖fᵢ‖_{kᵢ}`. -/
theorem quaternionBergmanNorm_sum_le (hΩ : IsOpen Ω) {N : ℕ} (m : ℕ) {kk : ℕ → ℕ}
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ i < m, IsQuaternionBergman (kk i) Ω (F i))
    (hN : ∀ i < m, kk i ≤ N) :
    IsQuaternionBergman N Ω (fun x => ∑ i ∈ Finset.range m, F i x) ∧
      quaternionBergmanNorm N Ω (fun x => ∑ i ∈ Finset.range m, F i x) ≤
        ∑ i ∈ Finset.range m, quaternionBergmanNorm (kk i) Ω (F i) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨isQuaternionBergman_zero, le_of_eq ?_⟩
    have h0 : ∀ j, quaternionDirac^[j] (fun _ : EuclideanPoint 4 => (0 : ℍ)) = fun _ => 0 :=
      fun j => Function.iterate_fixed (by funext _; simp [quaternionDirac, quaternionPartial]) j
    simp [quaternionBergmanNorm, h0]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hF i (by omega)) (fun i hi => hN i (by omega))
    have hm : IsQuaternionBergman N Ω (F m) := (hF m (by omega)).mono hΩ (hN m (by omega))
    simp only [Finset.sum_range_succ]
    refine ⟨h1.add hΩ hm, (quaternionBergmanNorm_add_le hΩ h1 hm).trans ?_⟩
    rw [quaternionBergmanNorm_eq_of_le hΩ (hN m (by omega)) (hF m (by omega))]
    linarith

/-! ## [Bra74, §4]: the set `Ω₀` -/

/-- `K_k(t, t)`, real, increases with `k` (and `K₀ = 0`). -/
theorem monotone_quaternionBergmanKernel_re (hΩ : IsOpen Ω) {t : EuclideanPoint 4}
    (ht : t ∈ Ω) : Monotone fun k => (quaternionBergmanKernel k Ω t t).re := by
  have hval : ∀ k, 0 < k → (quaternionBergmanKernel k Ω t t).re =
      quaternionBergmanNorm k Ω (fun x => quaternionBergmanKernel k Ω x t) ^ 2 := fun k hk => by
    rw [quaternionBergmanKernel_self hk hΩ ht, Quaternion.re_coe]
  refine monotone_nat_of_le_succ fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : quaternionBergmanKernel 0 Ω t t = 0 := by
      simp [quaternionBergmanKernel]
    rw [h0, Quaternion.re_zero, hval 1 one_pos]
    exact sq_nonneg _
  · rw [hval k hk, hval (k + 1) (Nat.succ_pos k)]
    exact pow_le_pow_left₀ (quaternionBergmanNorm_nonneg _)
      (quaternionBergmanNorm_kernel_mono hk (Nat.le_succ k) hΩ ht) 2

/-- **[Bra74, Lemma 4.1]**: for `t ∈ Ω₀`, `lim_k K_k(t, t) = C_t² < ∞`, and `f ∈ A_k(Ω, ℍ)`,
`|f(t)| ≤ C_t ‖f‖_k`. -/
theorem norm_le_sqrt_mul_of_tendsto (hΩ : IsOpen Ω) {t : EuclideanPoint 4} (ht : t ∈ Ω) {c : ℝ}
    (hc : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 c)) (hk : 0 < k)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    ‖f t‖ ≤ √c * quaternionBergmanNorm k Ω f := by
  have hle := (monotone_quaternionBergmanKernel_re hΩ ht).ge_of_tendsto hc k
  rw [quaternionBergmanKernel_self hk hΩ ht, Quaternion.re_coe] at hle
  refine (norm_le_kernel_mul hk hΩ hf ht).trans
    (mul_le_mul_of_nonneg_right ?_ (quaternionBergmanNorm_nonneg _))
  rw [← Real.sqrt_sq (quaternionBergmanNorm_nonneg (k := k) (Ω := Ω)
    (fun x => quaternionBergmanKernel k Ω x t))]
  exact Real.sqrt_le_sqrt hle

/-- **[Bra74, Lemma 4.2]**: the values at `t ∈ Ω₀` of a Cauchy sequence of `A(Ω, ℍ)` converge. -/
theorem exists_tendsto_apply_of_cauchy (hΩ : IsOpen Ω) {t : EuclideanPoint 4} (ht : t ∈ Ω)
    {c : ℝ} (hc : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 c))
    {kk : ℕ → ℕ} (hkk : ∀ n, 0 < kk n) {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) :
    ∃ L : ℍ, Tendsto (fun n => F n t) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hC (ε / (√c + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmem : IsQuaternionBergman (max (kk m) (kk n)) Ω (fun x => F m x - F n x) :=
    ((hF m).mono hΩ (le_max_left _ _)).sub hΩ ((hF n).mono hΩ (le_max_right _ _))
  have h1 := norm_le_sqrt_mul_of_tendsto hΩ ht hc ((hkk m).trans_le (le_max_left _ _)) hmem
  rw [dist_eq_norm]
  calc ‖F m t - F n t‖ ≤ √c * quaternionBergmanNorm (max (kk m) (kk n)) Ω
        (fun x => F m x - F n x) := h1
    _ ≤ √c * (ε / (√c + 1)) := mul_le_mul_of_nonneg_left (hN m hm n hn).le (Real.sqrt_nonneg _)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg c]

/-- **[Bra74, Lemma 4.5]**: for `t ∈ Ω₀`, the reproducing kernels `K_k(·, t)` form a Cauchy
sequence of `A(Ω, ℍ)`. -/
theorem cauchy_quaternionBergmanKernel (hΩ : IsOpen Ω) {t : EuclideanPoint 4} (ht : t ∈ Ω)
    {d : ℝ} (hct : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 d)) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, quaternionBergmanNorm (max (m + 1) (n + 1)) Ω
      (fun y => quaternionBergmanKernel (m + 1) Ω y t - quaternionBergmanKernel (n + 1) Ω y t) < ε := by
  intro ε hε
  have hval : ∀ k, 0 < k → (quaternionBergmanKernel k Ω t t).re =
      quaternionBergmanNorm k Ω (fun y => quaternionBergmanKernel k Ω y t) ^ 2 := fun k hk => by
    rw [quaternionBergmanKernel_self hk hΩ ht, Quaternion.re_coe]
  have hcauchy := (hct.comp (tendsto_add_atTop_nat 1)).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  -- `‖K_{m+1} − K_{n+1}‖² = |K_{m+1}(t, t) − K_{n+1}(t, t)| < ε²`
  have hsq : ∀ a b : ℕ, b ≤ a → quaternionBergmanNorm (a + 1) Ω
      (fun y => quaternionBergmanKernel (a + 1) Ω y t - quaternionBergmanKernel (b + 1) Ω y t) ^ 2 =
      (quaternionBergmanKernel (a + 1) Ω t t).re - (quaternionBergmanKernel (b + 1) Ω t t).re :=
    fun a b hab => by
      rw [quaternionBergmanNorm_kernel_sub_sq (Nat.succ_pos b) (by omega) hΩ ht,
        hval _ (Nat.succ_pos a), hval _ (Nat.succ_pos b)]
  have hd := hN m hm n hn
  rw [Real.dist_eq] at hd
  simp only [Function.comp_apply] at hd
  rcases le_total n m with hnm | hmn
  · rw [max_eq_left (by omega : n + 1 ≤ m + 1)]
    have h := hsq m n hnm
    have h0 : 0 ≤ quaternionBergmanNorm (m + 1) Ω (fun y => quaternionBergmanKernel (m + 1) Ω y t -
        quaternionBergmanKernel (n + 1) Ω y t) := quaternionBergmanNorm_nonneg _
    nlinarith [le_abs_self ((quaternionBergmanKernel (m + 1) Ω t t).re -
      (quaternionBergmanKernel (n + 1) Ω t t).re)]
  · rw [max_eq_right (by omega : m + 1 ≤ n + 1)]
    have h := hsq n m hmn
    rw [quaternionBergmanNorm_sub_comm hΩ (quaternionBergmanKernel_mem (Nat.succ_pos m) hΩ ht
      |>.mono hΩ (by omega)) (quaternionBergmanKernel_mem (Nat.succ_pos n) hΩ ht)]
    have h0 : 0 ≤ quaternionBergmanNorm (n + 1) Ω (fun y => quaternionBergmanKernel (n + 1) Ω y t -
        quaternionBergmanKernel (m + 1) Ω y t) := quaternionBergmanNorm_nonneg _
    nlinarith [neg_abs_le ((quaternionBergmanKernel (m + 1) Ω t t).re -
      (quaternionBergmanKernel (n + 1) Ω t t).re)]

/-- **[Bra74, Definition 4.3]**: for `x, t ∈ Ω₀`, `K_∞(x, t) = lim_k K_k(x, t)` exists, by
Lemmas 4.5 and 4.2. -/
theorem exists_tendsto_quaternionBergmanKernel (hΩ : IsOpen Ω) {x t : EuclideanPoint 4}
    (hx : x ∈ Ω) (ht : t ∈ Ω) {c d : ℝ}
    (hcx : Tendsto (fun k => (quaternionBergmanKernel k Ω x x).re) atTop (𝓝 c))
    (hct : Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 d)) :
    ∃ L : ℍ, Tendsto (fun k => quaternionBergmanKernel (k + 1) Ω x t) atTop (𝓝 L) :=
  exists_tendsto_apply_of_cauchy hΩ hx hcx (kk := fun k => k + 1) (fun k => Nat.succ_pos k)
    (fun k => quaternionBergmanKernel_mem (Nat.succ_pos k) hΩ ht)
    (cauchy_quaternionBergmanKernel hΩ ht hct)

end CliffordAnalysis
