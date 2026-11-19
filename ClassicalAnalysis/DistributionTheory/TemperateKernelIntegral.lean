/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Integrals of Schwartz functions against kernels of temperate growth

Clifford-free.  Let `E` be a finite-dimensional real inner product space with its Lebesgue
measure, `B : G →L[ℝ] H →L[ℝ] K` a continuous bilinear map, `k : E × E → G` a kernel of
temperate growth and `f` a Schwartz function `E → H`.  The kernel integral

  `kernelIntegral B k f ξ = ∫ x, B (k (x, ξ)) (f x)`

converges absolutely for every `ξ`, is smooth in `ξ` with the derivatives obtained by
differentiating the kernel under the integral sign, and `∂/∂x` moves from `f` onto the kernel
with a minus sign.

## Main results

* `integrable_kernel` — the integrand is integrable, being bounded by
  `‖B‖ C (1 + ‖ξ‖)ᴺ (1 + ‖x‖)ᴺ ‖f x‖` (`norm_kernel_integrand_le`, with the bound
  `exists_norm_iteratedFDeriv_kernel_le` on the kernel and its derivatives and
  `SchwartzMap.integrable_one_add_norm_pow_mul`).
* `hasTemperateGrowth_fderiv_apply` — `p ↦ k′(p) v` again has temperate growth (on any real
  normed space).
* `hasFDerivAt_kernelIntegral` — **differentiation under the integral sign**, dominated on the
  ball of radius `1` around `ξ`; `fderiv_kernelIntegral_apply`, the directional derivative
  `∂_v (kernelIntegral B k f) = kernelIntegral B (p ↦ k′(p)(0, v)) f`;
  `differentiable_kernelIntegral`, `continuous_kernelIntegral` and `contDiff_kernelIntegral`,
  the kernel integral is `C^∞`, by induction through `contDiff_succ_iff_fderiv_apply`.
* `kernelIntegral_lineDeriv` — **integration by parts in `x`**:
  `∫ B (k (x, ξ)) (f′(x) v) = −∫ B (k′(x, ξ)(v, 0)) (f x)`.
* `kernelIntegral_add_kernel`, `kernelIntegral_smul_kernel`, `kernelIntegral_sum_kernel`,
  `kernelIntegral_smul_left_fun` — linearity in the kernel.
* `hasTemperateGrowth_fst`, `hasTemperateGrowth_snd`, `hasTemperateGrowth_bilinear_prod`,
  `hasTemperateGrowth_inner_prod`, `hasTemperateGrowth_norm_sq_mul_norm_sq` — elementary kernels
  on `E × E` of temperate growth.
* `ofLp_dotProduct_ofLp` — `x ⬝ᵥ y = ⟪x, y⟫` on `ℝᵐ`; `inner_integral_left_eq_integral_inner` —
  `⟪∫ F, w⟫ = ∫ ⟪F, w⟫`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Function

open scoped ContDiff

namespace ClassicalAnalysis

variable {E G H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-! ### Elementary kernels of temperate growth -/

/-- The first projection `E × E → E` has temperate growth. -/
theorem hasTemperateGrowth_fst : (fun p : E × E => p.1).HasTemperateGrowth :=
  (ContinuousLinearMap.fst ℝ E E).hasTemperateGrowth

/-- The second projection `E × E → E` has temperate growth. -/
theorem hasTemperateGrowth_snd : (fun p : E × E => p.2).HasTemperateGrowth :=
  (ContinuousLinearMap.snd ℝ E E).hasTemperateGrowth

/-- A continuous bilinear form `L` gives the kernel `(x, ξ) ↦ L x ξ` of temperate growth. -/
theorem hasTemperateGrowth_bilinear_prod (L : E →L[ℝ] E →L[ℝ] G) :
    (fun p : E × E => L p.1 p.2).HasTemperateGrowth :=
  L.bilinear_hasTemperateGrowth hasTemperateGrowth_fst hasTemperateGrowth_snd

/-- The kernel `(x, ξ) ↦ ⟨x, ξ⟩` has temperate growth. -/
theorem hasTemperateGrowth_inner_prod : (fun p : E × E => inner ℝ p.1 p.2).HasTemperateGrowth :=
  hasTemperateGrowth_bilinear_prod (innerSL ℝ (E := E))

/-- The kernel `(x, ξ) ↦ ‖x‖² ‖ξ‖²` has temperate growth. -/
theorem hasTemperateGrowth_norm_sq_mul_norm_sq :
    (fun p : E × E => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2).HasTemperateGrowth :=
  ((hasTemperateGrowth_norm_sq E).comp hasTemperateGrowth_fst).mul
    ((hasTemperateGrowth_norm_sq E).comp hasTemperateGrowth_snd)

/-- The derivative of a function of temperate growth in a fixed direction `v` has temperate
growth. -/
theorem hasTemperateGrowth_fderiv_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {k : D → G} (hk : k.HasTemperateGrowth) (v : D) :
    (fun p => fderiv ℝ k p v).HasTemperateGrowth := by
  have hk' : (fderiv ℝ k).HasTemperateGrowth := by
    refine ⟨hk.1.fderiv_right (by simp), fun n => ?_⟩
    obtain ⟨N, C, h⟩ := hk.2 (n + 1)
    exact ⟨N, C, fun p => by rw [norm_iteratedFDeriv_fderiv]; exact h p⟩
  exact (ContinuousLinearMap.apply ℝ G v).hasTemperateGrowth.comp hk'

/-! ### Bounds -/

/-- A kernel of temperate growth on `E × E` and its derivatives of order `≤ n` are bounded by
`C (1 + ‖x‖)ᴺ (1 + ‖ξ‖)ᴺ`. -/
theorem exists_norm_iteratedFDeriv_kernel_le {k : E × E → G} (hk : k.HasTemperateGrowth)
    (n : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i ≤ n, ∀ x ξ : E,
      ‖iteratedFDeriv ℝ i k (x, ξ)‖ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N := by
  obtain ⟨N, C, hC, h⟩ := hk.norm_iteratedFDeriv_le_uniform n
  refine ⟨N, C, hC, fun i hi x ξ => (h i hi (x, ξ)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  have hx := norm_nonneg x
  have hξ := norm_nonneg ξ
  rw [Prod.norm_def]
  rcases max_cases ‖x‖ ‖ξ‖ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> nlinarith

/-- The kernel itself is bounded by `C (1 + ‖x‖)ᴺ (1 + ‖ξ‖)ᴺ`. -/
theorem exists_norm_kernel_le {k : E × E → G} (hk : k.HasTemperateGrowth) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : E, ‖k (x, ξ)‖ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N := by
  obtain ⟨N, C, hC, h⟩ := exists_norm_iteratedFDeriv_kernel_le hk 0
  exact ⟨N, C, hC, fun x ξ => by simpa using h 0 le_rfl x ξ⟩

/-- The derivative of the kernel is bounded by `C (1 + ‖x‖)ᴺ (1 + ‖ξ‖)ᴺ`. -/
theorem exists_norm_fderiv_kernel_le {k : E × E → G} (hk : k.HasTemperateGrowth) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : E,
      ‖fderiv ℝ k (x, ξ)‖ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N := by
  obtain ⟨N, C, hC, h⟩ := exists_norm_iteratedFDeriv_kernel_le hk 1
  exact ⟨N, C, hC, fun x ξ => by simpa using h 1 le_rfl x ξ⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A Schwartz function times `(1 + ‖x‖)ᴺ` is integrable. -/
theorem _root_.SchwartzMap.integrable_one_add_norm_pow_mul (f : SchwartzMap E H) (N : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ N * ‖f x‖) := by
  have : (fun x => (1 + ‖x‖) ^ N * ‖f x‖) =
      fun x => ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (‖x‖ ^ i * ‖f x‖) := by
    funext x
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one]
    ring
  rw [this]
  exact integrable_finsetSum _ fun i _ => (f.integrable_pow_mul volume i).const_mul _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The integrand of the kernel integral is bounded by `‖B‖ C (1 + ‖ξ‖)ᴺ (1 + ‖x‖)ᴺ ‖f x‖`. -/
theorem norm_kernel_integrand_le (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G} {N : ℕ} {C : ℝ}
    (hC : ∀ x ξ : E, ‖k (x, ξ)‖ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N) (f : E → H) (x ξ : E) :
    ‖B (k (x, ξ)) (f x)‖ ≤ ‖B‖ * C * (1 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) := by
  calc ‖B (k (x, ξ)) (f x)‖ ≤ ‖B‖ * ‖k (x, ξ)‖ * ‖f x‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N) * ‖f x‖ := by gcongr; exact hC x ξ
    _ = _ := by ring

/-! ### The kernel integral -/

/-- **The kernel integral** `ξ ↦ ∫ x, B (k (x, ξ)) (f x)`. -/
def kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) (k : E × E → G) (f : E → H) (ξ : E) : K :=
  ∫ x, B (k (x, ξ)) (f x)

/-- For a kernel of temperate growth and a Schwartz function the integrand of the kernel integral
is integrable. -/
theorem integrable_kernel (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G} (hk : k.HasTemperateGrowth)
    (f : SchwartzMap E H) (ξ : E) : Integrable (fun x => B (k (x, ξ)) (f x)) := by
  obtain ⟨N, C, -, hC⟩ := exists_norm_kernel_le hk
  have hcont : Continuous fun x => B (k (x, ξ)) (f x) :=
    B.continuous₂.comp ((hk.1.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      f.continuous)
  exact ((f.integrable_one_add_norm_pow_mul N).const_mul (‖B‖ * C * (1 + ‖ξ‖) ^ N)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      norm_kernel_integrand_le B hC f x ξ)

/-- The kernel integral is additive in the kernel. -/
theorem kernelIntegral_add_kernel (B : G →L[ℝ] H →L[ℝ] K) {k₁ k₂ : E × E → G}
    (hk₁ : k₁.HasTemperateGrowth) (hk₂ : k₂.HasTemperateGrowth) (f : SchwartzMap E H) (ξ : E) :
    kernelIntegral B (k₁ + k₂) f ξ = kernelIntegral B k₁ f ξ + kernelIntegral B k₂ f ξ := by
  simp only [kernelIntegral, Pi.add_apply, map_add, _root_.add_apply]
  exact integral_add (integrable_kernel B hk₁ f ξ) (integrable_kernel B hk₂ f ξ)

/-- The kernel integral is homogeneous in the kernel. -/
theorem kernelIntegral_smul_kernel (B : G →L[ℝ] H →L[ℝ] K) (c : ℝ) (k : E × E → G) (f : E → H)
    (ξ : E) : kernelIntegral B (c • k) f ξ = c • kernelIntegral B k f ξ := by
  simp only [kernelIntegral, Pi.smul_apply, map_smul, _root_.smul_apply]
  exact integral_smul c _

/-- The kernel integral commutes with finite sums of kernels. -/
theorem kernelIntegral_sum_kernel {ι : Type*} (B : G →L[ℝ] H →L[ℝ] K) (s : Finset ι)
    {k : ι → E × E → G} (hk : ∀ i ∈ s, (k i).HasTemperateGrowth) (f : SchwartzMap E H) (ξ : E) :
    kernelIntegral B (∑ i ∈ s, k i) f ξ = ∑ i ∈ s, kernelIntegral B (k i) f ξ := by
  simp only [kernelIntegral, Finset.sum_apply, map_sum, FunLike.coe_sum]
  exact integral_finsetSum s fun i hi => integrable_kernel B (hk i hi) f ξ

/-- A scalar factor depending only on `ξ` comes out of the kernel integral. -/
theorem kernelIntegral_smul_left_fun (B : G →L[ℝ] H →L[ℝ] K) (c : E → ℝ) (k : E × E → G)
    (f : E → H) (ξ : E) :
    kernelIntegral B (fun p => c p.2 • k p) f ξ = c ξ • kernelIntegral B k f ξ := by
  simp only [kernelIntegral, map_smul, _root_.smul_apply]
  exact integral_smul (c ξ) _

/-! ### Differentiation under the integral sign -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the integrand of the kernel integral in `ξ` is bounded by
`‖B‖ C (1 + ‖ξ‖)ᴺ (1 + ‖x‖)ᴺ ‖f x‖` when `‖k′‖` is bounded by `C (1 + ‖x‖)ᴺ (1 + ‖ξ‖)ᴺ`. -/
theorem norm_kernel_integrand_fderiv_le (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G} {N : ℕ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x ξ : E, ‖fderiv ℝ k (x, ξ)‖ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N)
    (f : E → H) (x ξ : E) :
    ‖(B.flip (f x)).comp ((fderiv ℝ k (x, ξ)).comp (ContinuousLinearMap.inr ℝ E E))‖ ≤
      ‖B‖ * C * (1 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.flip_apply]
  calc ‖B (fderiv ℝ k (x, ξ) (0, v)) (f x)‖
      ≤ ‖B‖ * ‖fderiv ℝ k (x, ξ) (0, v)‖ * ‖f x‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (‖fderiv ℝ k (x, ξ)‖ * ‖v‖) * ‖f x‖ := by
        gcongr
        calc ‖fderiv ℝ k (x, ξ) (0, v)‖ ≤ ‖fderiv ℝ k (x, ξ)‖ * ‖((0 : E), v)‖ :=
              (fderiv ℝ k (x, ξ)).le_opNorm _
          _ = ‖fderiv ℝ k (x, ξ)‖ * ‖v‖ := by simp [Prod.norm_def]
    _ ≤ ‖B‖ * (C * (1 + ‖x‖) ^ N * (1 + ‖ξ‖) ^ N * ‖v‖) * ‖f x‖ := by gcongr; exact hC x ξ
    _ = _ := by ring

/-- The derivative of the integrand of the kernel integral in `ξ` is integrable. -/
theorem integrable_kernel_fderiv (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) (ξ : E) :
    Integrable (fun x =>
      (B.flip (f x)).comp ((fderiv ℝ k (x, ξ)).comp (ContinuousLinearMap.inr ℝ E E))) := by
  obtain ⟨N, C, hC0, hC⟩ := exists_norm_fderiv_kernel_le hk
  have hcont : Continuous fun x =>
      (B.flip (f x)).comp ((fderiv ℝ k (x, ξ)).comp (ContinuousLinearMap.inr ℝ E E)) :=
    (B.flip.continuous.comp f.continuous).clm_comp
      (((hk.1.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
  exact ((f.integrable_one_add_norm_pow_mul N).const_mul (‖B‖ * C * (1 + ‖ξ‖) ^ N)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      norm_kernel_integrand_fderiv_le B hC0 hC f x ξ)

/-- **Differentiation under the integral sign**: the kernel integral has the derivative
`∫ x, (v ↦ B (k′(x, ξ)(0, v)) (f x))`. -/
theorem hasFDerivAt_kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) (ξ : E) :
    HasFDerivAt (kernelIntegral B k f)
      (∫ x, (B.flip (f x)).comp ((fderiv ℝ k (x, ξ)).comp (ContinuousLinearMap.inr ℝ E E))) ξ := by
  obtain ⟨N, C, hC0, hC⟩ := exists_norm_fderiv_kernel_le hk
  have hball : ∀ ξ' ∈ ball ξ 1, 1 + ‖ξ'‖ ≤ 2 + ‖ξ‖ := fun ξ' hξ' => by
    have h1 : ‖ξ' - ξ‖ < 1 := mem_ball_iff_norm.1 hξ'
    have h2 := norm_le_norm_add_norm_sub' ξ' ξ
    linarith
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds ξ one_pos)
    (F := fun ξ' x => B (k (x, ξ')) (f x))
    (F' := fun ξ' x =>
      (B.flip (f x)).comp ((fderiv ℝ k (x, ξ')).comp (ContinuousLinearMap.inr ℝ E E)))
    (bound := fun x => ‖B‖ * C * (2 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖))
    (Filter.Eventually.of_forall fun ξ' => (integrable_kernel B hk f ξ').aestronglyMeasurable)
    (integrable_kernel B hk f ξ) (integrable_kernel_fderiv B hk f ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ξ' hξ' => ?_)
    ((f.integrable_one_add_norm_pow_mul N).const_mul _)
    (Filter.Eventually.of_forall fun x ξ' _ => ?_)
  · refine (norm_kernel_integrand_fderiv_le B hC0 hC f x ξ').trans ?_
    have := hball ξ' hξ'
    have : 0 ≤ 1 + ‖ξ'‖ := by positivity
    gcongr
  · have h1 : HasFDerivAt (fun ξ'' => k (x, ξ''))
        ((fderiv ℝ k (x, ξ')).comp (ContinuousLinearMap.inr ℝ E E)) ξ' :=
      ((hk.1.differentiable (by simp)) (x, ξ')).hasFDerivAt.comp ξ'
        (hasFDerivAt_prodMk_right x ξ')
    convert (B.flip (f x)).hasFDerivAt.comp ξ' h1 using 1
    funext ξ''
    simp

/-- The kernel integral is differentiable. -/
theorem differentiable_kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) : Differentiable ℝ (kernelIntegral B k f) :=
  fun ξ => (hasFDerivAt_kernelIntegral B hk f ξ).differentiableAt

/-- The kernel integral is continuous. -/
theorem continuous_kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) : Continuous (kernelIntegral B k f) :=
  (differentiable_kernelIntegral B hk f).continuous

/-- The directional derivative of the kernel integral is the kernel integral of the directional
derivative `p ↦ k′(p)(0, v)` of the kernel in `ξ`. -/
theorem fderiv_kernelIntegral_apply (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) (ξ v : E) :
    fderiv ℝ (kernelIntegral B k f) ξ v = kernelIntegral B (fun p => fderiv ℝ k p (0, v)) f ξ := by
  rw [(hasFDerivAt_kernelIntegral B hk f ξ).fderiv,
    ContinuousLinearMap.integral_apply (integrable_kernel_fderiv B hk f ξ)]
  simp [kernelIntegral]

/-- The kernel integral is `C^n` for every finite `n`. -/
theorem contDiff_nat_kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) (f : SchwartzMap E H) (n : ℕ) :
    ∀ {k : E × E → G}, k.HasTemperateGrowth → ContDiff ℝ n (kernelIntegral B k f) := by
  induction n with
  | zero => exact fun hk => contDiff_zero.2 (continuous_kernelIntegral B hk f)
  | succ n ih =>
    intro k hk
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨differentiable_kernelIntegral B hk f, fun h => by simp at h, fun v => ?_⟩
    simp_rw [fderiv_kernelIntegral_apply B hk f]
    exact ih (hasTemperateGrowth_fderiv_apply hk (0, v))

/-- **The kernel integral is smooth.** -/
theorem contDiff_kernelIntegral (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) :
    ContDiff ℝ ∞ (kernelIntegral B k f) :=
  contDiff_infty.2 fun n => contDiff_nat_kernelIntegral B f n hk

/-! ### Integration by parts in `x` -/

/-- **Integration by parts in `x`**: `∫ B (k (x, ξ)) (f′(x) v) = −∫ B (k′(x, ξ)(v, 0)) (f x)`. -/
theorem kernelIntegral_lineDeriv (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) (ξ v : E) :
    ∫ x, B (k (x, ξ)) (fderiv ℝ f x v) = -∫ x, B (fderiv ℝ k (x, ξ) (v, 0)) (f x) := by
  have hf : ∀ x, HasFDerivAt (fun y => k (y, ξ))
      ((fderiv ℝ k (x, ξ)).comp (ContinuousLinearMap.inl ℝ E E)) x := fun x =>
    ((hk.1.differentiable (by simp)) (x, ξ)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x ξ)
  have h1 := integrable_kernel B (hasTemperateGrowth_fderiv_apply hk (v, 0)) f ξ
  have h2 := integrable_kernel B hk (LineDeriv.lineDerivOp v f) ξ
  have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun y => k (y, ξ)) (g := f) (g' := fderiv ℝ f) (v := v) (B := B)
    (by simpa using h1) h2 (integrable_kernel B hk f ξ) (fun x _ => hf x)
    (fun x _ => f.differentiableAt.hasFDerivAt)
  simpa using key

/-- The dot product of the coordinates of `x, y ∈ ℝᵐ` is their inner product. -/
theorem ofLp_dotProduct_ofLp {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = inner ℝ x y := by
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- `⟪∫ F, w⟫ = ∫ ⟪F, w⟫` in a complex inner product space, the left-hand counterpart of
mathlib's `integral_inner`. -/
theorem inner_integral_left_eq_integral_inner {X V : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {F : X → V} (hF : Integrable F μ) (w : V) :
    inner ℂ (∫ x, F x ∂μ) w = ∫ x, inner ℂ (F x) w ∂μ := by
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  simp only [inner_conj_symm]

end ClassicalAnalysis
