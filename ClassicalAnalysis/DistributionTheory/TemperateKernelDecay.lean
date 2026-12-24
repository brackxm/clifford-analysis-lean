/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TemperateKernelIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivative bounds and decay for kernel integrals of temperate growth

Clifford-free.  [DBDS11, §6].  For a kernel `k` of temperate growth on `E × E` and a Schwartz
function `f`, the kernel integral `ξ ↦ ∫ B (k (x, ξ)) (f x) dx` of
`ClassicalAnalysis/DistributionTheory/TemperateKernelIntegral.lean` has derivatives of polynomial
growth, uniformly in `f` through the weighted `L¹` norm `∫ (1 + ‖x‖)ᴺ ‖f x‖`; a function which,
after multiplication by every power `(1 + ‖ξ‖²)ᵃ`, keeps derivative bounds of one fixed polynomial
growth decays rapidly with all its derivatives.  These are the two halves of the proof that the
transforms of the class of Clifford–Fourier transforms of [DBDS11] map `𝓢(ℝᵐ)` to itself
(Theorem 6.3).

## Main results

* `kernelDerivBilinear`, `fderiv_kernelIntegral_eq` — the derivative of a kernel integral is a
  kernel integral, with the kernel `fderiv k` and a bilinear map of operator values.
* `exists_norm_iteratedFDeriv_kernelIntegral_le` — `‖Dⁿ ∫ B (k (x, ξ)) (f x)‖ ≤
  C (1 + ‖ξ‖)ᴺ ∫ (1 + ‖x‖)ᴺ ‖f x‖`, the constants independent of `f`.
* `exists_integral_one_add_norm_pow_mul_le` — the weighted `L¹` norm is bounded by finitely many
  Schwartz seminorms.
* `norm_iteratedFDeriv_one_add_norm_sq_zpow_le` — `‖Dⁿ (1 + ‖ξ‖²)^{−a}‖ ≤
  C (1 + ‖ξ‖)^{2n} / (1 + ‖ξ‖)^{2a}`, by Faà di Bruno.
* `norm_pow_mul_iteratedFDeriv_le_of_weight` — **the decay**: if `g = (1 + ‖ξ‖²)^{−a} h` with
  `‖Dʲ h‖ ≤ C (1 + ‖ξ‖)ᴺ` for `j ≤ n` and `k + 2n + N ≤ 2a`, then `‖ξ‖ᵏ ‖Dⁿ g‖ ≤ C' C`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Function Finset
open scoped ContDiff Nat

namespace ClassicalAnalysis

universe u

section KernelDerivatives

variable {E H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The bilinear map `(L, h) ↦ (v ↦ B (L (0, v)) h)` carrying the derivative of a kernel
integral. -/
def kernelDerivBilinear {G K : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : G →L[ℝ] H →L[ℝ] K) :
    (E × E →L[ℝ] G) →L[ℝ] H →L[ℝ] (E →L[ℝ] K) :=
  (((ContinuousLinearMap.compL ℝ E G K).comp B.flip).flip).comp
    ((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernelDerivBilinear_apply {G K : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : G →L[ℝ] H →L[ℝ] K) (L : E × E →L[ℝ] G)
    (h : H) :
    kernelDerivBilinear B L h = (B.flip h).comp (L.comp (ContinuousLinearMap.inr ℝ E E)) :=
  rfl

/-- The derivative of a kernel of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_fderiv {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : D → G} (hk : k.HasTemperateGrowth) :
    (fderiv ℝ k).HasTemperateGrowth := by
  refine ⟨hk.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨N, C, h⟩ := hk.2 (n + 1)
  exact ⟨N, C, fun p => by rw [norm_iteratedFDeriv_fderiv]; exact h p⟩

/-- **The derivative of a kernel integral is a kernel integral**, with the kernel `fderiv k`. -/
theorem fderiv_kernelIntegral_eq {G K : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}
    (hk : k.HasTemperateGrowth) (f : SchwartzMap E H) :
    fderiv ℝ (kernelIntegral B k f) = kernelIntegral (kernelDerivBilinear B) (fderiv ℝ k) f :=
  funext fun ξ => (hasFDerivAt_kernelIntegral B hk f ξ).fderiv

/-- **The derivatives of a kernel integral grow polynomially**, uniformly in `f`:
`‖Dⁿ ∫ B (k (x, ξ)) (f x) dx‖ ≤ C (1 + ‖ξ‖)ᴺ ∫ (1 + ‖x‖)ᴺ ‖f x‖ dx`. -/
theorem exists_norm_iteratedFDeriv_kernelIntegral_le (n : ℕ) :
    ∀ {G K : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
      [NormedSpace ℝ K] (B : G →L[ℝ] H →L[ℝ] K) {k : E × E → G}, k.HasTemperateGrowth →
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : SchwartzMap E H) (ξ : E),
        ‖iteratedFDeriv ℝ n (kernelIntegral B k f) ξ‖ ≤
          C * (1 + ‖ξ‖) ^ N * ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ := by
  induction n with
  | zero =>
    intro G K _ _ _ _ B k hk
    obtain ⟨N, C, hC0, hC⟩ := exists_norm_kernel_le hk
    refine ⟨N, ‖B‖ * C, by positivity, fun f ξ => ?_⟩
    rw [norm_iteratedFDeriv_zero, kernelIntegral]
    calc ‖∫ x, B (k (x, ξ)) (f x)‖
        ≤ ∫ x, ‖B‖ * C * (1 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) :=
          norm_integral_le_of_norm_le ((f.integrable_one_add_norm_pow_mul N).const_mul _)
            (Filter.Eventually.of_forall fun x => norm_kernel_integrand_le B hC f x ξ)
      _ = _ := by rw [integral_const_mul]
  | succ n ih =>
    intro G K _ _ _ _ B k hk
    obtain ⟨N, C, hC0, hC⟩ := ih (kernelDerivBilinear B) (hasTemperateGrowth_fderiv hk)
    refine ⟨N, C, hC0, fun f ξ => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_kernelIntegral_eq B hk f]
    exact hC f ξ

/-- Increasing the exponents weakens the bound of `exists_norm_iteratedFDeriv_kernelIntegral_le`. -/
theorem kernel_bound_mono {C C' : ℝ} {N N' : ℕ} (hC : 0 ≤ C) (hCC : C ≤ C') (hN : N ≤ N')
    (f : SchwartzMap E H) (ξ : E) :
    C * (1 + ‖ξ‖) ^ N * ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤
      C' * (1 + ‖ξ‖) ^ N' * ∫ x, (1 + ‖x‖) ^ N' * ‖f x‖ := by
  have h1 : ∀ x : E, (1 : ℝ) ≤ 1 + ‖x‖ := fun x => by linarith [norm_nonneg x]
  have hI : ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤ ∫ x, (1 + ‖x‖) ^ N' * ‖f x‖ :=
    integral_mono (f.integrable_one_add_norm_pow_mul N) (f.integrable_one_add_norm_pow_mul N')
      fun x => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h1 x) hN) (norm_nonneg _)
  have hI0 : 0 ≤ ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ := integral_nonneg fun x => by positivity
  exact mul_le_mul (mul_le_mul hCC (pow_le_pow_right₀ (h1 ξ) hN) (by positivity)
    (hC.trans hCC)) hI hI0 (mul_nonneg (hC.trans hCC) (by positivity))

/-- `exists_norm_iteratedFDeriv_kernelIntegral_le` for all orders `j ≤ n` at once. -/
theorem exists_norm_iteratedFDeriv_kernelIntegral_le_of_le {G K : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (B : G →L[ℝ] H →L[ℝ] K)
    {k : E × E → G} (hk : k.HasTemperateGrowth) (n : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j ≤ n, ∀ (f : SchwartzMap E H) (ξ : E),
      ‖iteratedFDeriv ℝ j (kernelIntegral B k f) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ N * ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ := by
  induction n with
  | zero =>
    obtain ⟨N, C, hC0, hC⟩ := exists_norm_iteratedFDeriv_kernelIntegral_le 0 B hk
    exact ⟨N, C, hC0, fun j hj f ξ => by rw [Nat.le_zero.1 hj]; exact hC f ξ⟩
  | succ n ih =>
    obtain ⟨N₁, C₁, hC₁, h₁⟩ := ih
    obtain ⟨N₂, C₂, hC₂, h₂⟩ := exists_norm_iteratedFDeriv_kernelIntegral_le (n + 1) B hk
    refine ⟨max N₁ N₂, max C₁ C₂, hC₁.trans (le_max_left _ _), fun j hj f ξ => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (h₁ j (Nat.lt_succ_iff.1 hlt) f ξ).trans
        (kernel_bound_mono hC₁ (le_max_left _ _) (le_max_left _ _) f ξ)
    · rw [le_antisymm hj hge]
      exact (h₂ f ξ).trans (kernel_bound_mono hC₂ (le_max_right _ _) (le_max_right _ _) f ξ)

end KernelDerivatives

section Seminorms

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `(1 + a)ᴺ ≤ 2ᴺ (1 + aᴺ)` for `a ≥ 0`. -/
theorem one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (1 + a) ^ N ≤ 2 ^ N * (1 + a ^ N) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + a ^ N) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + a) ^ N ≤ (2 * a) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * a ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + a ^ N) := by gcongr; linarith

/-- **The weighted `L¹` norm `∫ (1 + ‖x‖)ᴺ ‖f x‖` is bounded by finitely many Schwartz
seminorms.** -/
theorem exists_integral_one_add_norm_pow_mul_le (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 H]
    [SMulCommClass ℝ 𝕜 H] (N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : SchwartzMap E H,
      ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤ C * s.sup (schwartzSeminormFamily 𝕜 E H) f := by
  set μ : Measure E := volume
  set D := μ.integrablePower
  set I := ∫ x, (1 + ‖x‖) ^ (-(D : ℝ)) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  set s : Finset (ℕ × ℕ) := {(0, 0), (D, 0), (N + D, 0)}
  refine ⟨s, 2 ^ N * (4 * (2 ^ D * I)), by positivity, fun f => ?_⟩
  have hk : ∀ k, ∫ x, ‖x‖ ^ k * ‖f x‖ ≤ 2 ^ D * I *
      (SchwartzMap.seminorm 𝕜 0 0 f + SchwartzMap.seminorm 𝕜 (k + D) 0 f) := fun k => by
    have := SchwartzMap.integral_pow_mul_iteratedFDeriv_le 𝕜 μ f k 0
    simpa only [norm_iteratedFDeriv_zero] using this
  have hle : ∀ i ∈ s, SchwartzMap.seminorm 𝕜 i.1 i.2 f ≤
      s.sup (schwartzSeminormFamily 𝕜 E H) f := fun i hi =>
    (Finset.le_sup (f := schwartzSeminormFamily 𝕜 E H) hi :
      schwartzSeminormFamily 𝕜 E H i ≤ _) f
  have h0 := hle (0, 0) (by simp [s])
  have hD := hle (D, 0) (by simp [s])
  have hND := hle (N + D, 0) (by simp [s])
  have hint0 := f.integrable_pow_mul μ 0
  have hintN := f.integrable_pow_mul μ N
  calc ∫ x, (1 + ‖x‖) ^ N * ‖f x‖
      ≤ ∫ x, 2 ^ N * (‖x‖ ^ 0 * ‖f x‖ + ‖x‖ ^ N * ‖f x‖) := by
        refine integral_mono (f.integrable_one_add_norm_pow_mul N)
          ((hint0.add hintN).const_mul _) fun x => ?_
        have := one_add_pow_le_two_pow_mul (norm_nonneg x) N
        have hf := norm_nonneg (f x)
        simp only [pow_zero, one_mul]
        nlinarith
    _ = 2 ^ N * ((∫ x, ‖x‖ ^ 0 * ‖f x‖) + ∫ x, ‖x‖ ^ N * ‖f x‖) := by
        rw [integral_const_mul, integral_add hint0 hintN]
    _ ≤ 2 ^ N * (2 ^ D * I * (SchwartzMap.seminorm 𝕜 0 0 f + SchwartzMap.seminorm 𝕜 (0 + D) 0 f) +
          2 ^ D * I * (SchwartzMap.seminorm 𝕜 0 0 f + SchwartzMap.seminorm 𝕜 (N + D) 0 f)) := by
        gcongr
        · exact hk 0
        · exact hk N
    _ ≤ 2 ^ N * (2 ^ D * I * (s.sup (schwartzSeminormFamily 𝕜 E H) f +
          s.sup (schwartzSeminormFamily 𝕜 E H) f) + 2 ^ D * I *
          (s.sup (schwartzSeminormFamily 𝕜 E H) f + s.sup (schwartzSeminormFamily 𝕜 E H) f)) := by
        rw [zero_add]
        gcongr
    _ = 2 ^ N * (4 * (2 ^ D * I)) * s.sup (schwartzSeminormFamily 𝕜 E H) f := by ring

end Seminorms


section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖Dʲ id‖ ≤ 1 + ‖y‖`. -/
theorem norm_iteratedFDeriv_id_le (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (id : E → E) y‖ ≤ 1 + ‖y‖ := by
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]; simp
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_id
    rw [h]
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact (ContinuousLinearMap.norm_id_le).trans (by linarith [norm_nonneg y])
    · rw [iteratedFDeriv_const_of_ne (by simp), Pi.zero_apply, norm_zero]; positivity

/-- `‖Dⁱ (1 + ‖y‖²)‖ ≤ (2 (1 + ‖y‖)²)ⁱ` for `i ≥ 1`. -/
theorem norm_iteratedFDeriv_one_add_norm_sq_le {i : ℕ} (hi : 1 ≤ i) (y : E) :
    ‖iteratedFDeriv ℝ i (fun y : E => 1 + ‖y‖ ^ 2) y‖ ≤ (2 * (1 + ‖y‖) ^ 2) ^ i := by
  have hfun : (fun y : E => 1 + ‖y‖ ^ 2) =
      (fun _ : E => (1 : ℝ)) + fun y => innerSL ℝ (id y) (id y) := by
    funext y; simp
  have hB : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [innerSL_apply_norm, one_mul]
  have hq : ContDiff ℝ ∞ (fun y : E => innerSL ℝ (id y) (id y)) :=
    (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hc : ContDiff ℝ ∞ (fun _ : E => (1 : ℝ)) := contDiff_const
  rw [hfun, iteratedFDeriv_add_apply (contDiff_infty.1 hc i).contDiffAt
    (contDiff_infty.1 hq i).contDiffAt,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
  have h1 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (f := id) (g := id) contDiff_id contDiff_id y (n := i) (N := ∞) (by exact_mod_cast le_top) hB
  refine h1.trans ?_
  have hy := norm_nonneg y
  calc ∑ j ∈ range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (id : E → E) y‖ *
        ‖iteratedFDeriv ℝ (i - j) (id : E → E) y‖
      ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) * (1 + ‖y‖) * (1 + ‖y‖) := by
        gcongr with j
        · exact norm_iteratedFDeriv_id_le j y
        · exact norm_iteratedFDeriv_id_le _ y
    _ = 2 ^ i * (1 + ‖y‖) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := Nat.sum_range_choose i
        rw [show (∑ j ∈ range (i + 1), (i.choose j : ℝ)) = 2 ^ i by exact_mod_cast this]
        ring
    _ ≤ 2 ^ i * ((1 + ‖y‖) ^ 2) ^ i := by
        gcongr
        exact le_self_pow₀ (one_le_pow₀ (by linarith)) (by omega)
    _ = (2 * (1 + ‖y‖) ^ 2) ^ i := by rw [mul_pow]

omit [InnerProductSpace ℝ E] in
/-- `((1 + ‖y‖²)ᵃ)⁻¹ ≤ 2ᵃ ((1 + ‖y‖)^{2a})⁻¹`. -/
theorem inv_one_add_norm_sq_pow_le (a : ℕ) (y : E) :
    ((1 + ‖y‖ ^ 2) ^ a)⁻¹ ≤ 2 ^ a * ((1 + ‖y‖) ^ (2 * a))⁻¹ := by
  have hy := norm_nonneg y
  have h : (1 + ‖y‖) ^ (2 * a) ≤ 2 ^ a * (1 + ‖y‖ ^ 2) ^ a := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖y‖ - 1)]) a
  have h1 : 0 < (1 + ‖y‖) ^ (2 * a) := by positivity
  have h2 : 0 < (1 + ‖y‖ ^ 2) ^ a := by positivity
  have h3 : (0 : ℝ) < 2 ^ a := by positivity
  calc ((1 + ‖y‖ ^ 2) ^ a)⁻¹ = 2 ^ a * (2 ^ a * (1 + ‖y‖ ^ 2) ^ a)⁻¹ := by
        field_simp
    _ ≤ 2 ^ a * ((1 + ‖y‖) ^ (2 * a))⁻¹ := by
        gcongr

/-- The constant of `norm_iteratedFDeriv_one_add_norm_sq_zpow_le`. -/
def weightDerivConst (a n : ℕ) : ℝ := n ! * ((a + n + 1 : ℕ) : ℝ) ^ n * 2 ^ a * 2 ^ n

theorem weightDerivConst_nonneg (a n : ℕ) : 0 ≤ weightDerivConst a n := by
  unfold weightDerivConst; positivity

/-- **The derivatives of `(1 + ‖y‖²)^{−a}`**: `‖Dⁿ (1 + ‖y‖²)^{−a}‖ ≤
C (1 + ‖y‖)^{2n} ((1 + ‖y‖)^{2a})⁻¹`, by Faà di Bruno. -/
theorem norm_iteratedFDeriv_one_add_norm_sq_zpow_le (a n : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ n (fun y : E => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ))) y‖ ≤
      weightDerivConst a n * (1 + ‖y‖) ^ (2 * n) * ((1 + ‖y‖) ^ (2 * a))⁻¹ := by
  set p : E → ℝ := fun y => 1 + ‖y‖ ^ 2
  set q : ℝ → ℝ := fun r => r ^ (-(a : ℤ))
  have hp : ContDiff ℝ ∞ p := contDiff_const.add (contDiff_norm_sq ℝ)
  have hq : ContDiffOn ℝ ∞ q (Set.Ioi 0) := by
    have : q = fun r => (r ^ a)⁻¹ := funext fun r => by simp [q, zpow_neg, zpow_natCast]
    rw [this]
    exact (contDiff_id.pow a).contDiffOn.inv fun r hr => pow_ne_zero _ (ne_of_gt hr)
  have hrange : Set.range p ⊆ Set.Ioi 0 := by
    rintro _ ⟨z, rfl⟩; simp only [Set.mem_Ioi, p]; positivity
  have hpy : 1 ≤ p y := by simp only [p]; nlinarith [norm_nonneg y]
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i q (Set.Ioi 0) (p y)‖ ≤
      ((a + n + 1 : ℕ) : ℝ) ^ n * ((p y) ^ a)⁻¹ := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hrange ⟨y, rfl⟩),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
    simp only [q]
    rw [iter_deriv_zpow, norm_mul, norm_prod]
    have hr : 0 < p y := by linarith
    have h1 : ∏ j ∈ range i, ‖((-(a : ℤ) : ℤ) : ℝ) - (j : ℝ)‖ ≤ ((a + n + 1 : ℕ) : ℝ) ^ n := by
      calc ∏ j ∈ range i, ‖((-(a : ℤ) : ℤ) : ℝ) - (j : ℝ)‖
          ≤ ∏ _j ∈ range i, ((a + n + 1 : ℕ) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
            have hj' : j < i := Finset.mem_range.1 hj
            rw [Real.norm_eq_abs]
            push_cast
            rw [abs_le]
            constructor <;> nlinarith [(Nat.cast_le (α := ℝ)).2 hi,
              (Nat.cast_lt (α := ℝ)).2 hj', (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
              (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        _ = ((a + n + 1 : ℕ) : ℝ) ^ i := by rw [Finset.prod_const, card_range]
        _ ≤ ((a + n + 1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ (by norm_cast; omega) hi
    have h2 : ‖p y ^ (-(a : ℤ) - (i : ℤ))‖ ≤ ((p y) ^ a)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hr _), zpow_sub₀ hr.ne', zpow_neg,
        zpow_natCast, zpow_natCast]
      exact div_le_self (by positivity) (one_le_pow₀ hpy)
    exact mul_le_mul (by simpa using h1) (by simpa using h2) (norm_nonneg _) (by positivity)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i p y‖ ≤ (2 * (1 + ‖y‖) ^ 2) ^ i :=
    fun i hi _ => norm_iteratedFDeriv_one_add_norm_sq_le hi y
  have key := norm_iteratedFDeriv_comp_le' hrange isOpen_Ioi.uniqueDiffOn hq hp
    (n := n) (by exact_mod_cast le_top) y hC hD
  have hw := inv_one_add_norm_sq_pow_le a y
  have hcomp : (fun y : E => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ))) = q ∘ p := rfl
  rw [hcomp]
  refine key.trans ?_
  rw [mul_pow, ← pow_mul, weightDerivConst]
  have hy := norm_nonneg y
  calc (n ! : ℝ) * (((a + n + 1 : ℕ) : ℝ) ^ n * ((p y) ^ a)⁻¹) * (2 ^ n * (1 + ‖y‖) ^ (2 * n))
      ≤ (n ! : ℝ) * (((a + n + 1 : ℕ) : ℝ) ^ n * (2 ^ a * ((1 + ‖y‖) ^ (2 * a))⁻¹)) *
          (2 ^ n * (1 + ‖y‖) ^ (2 * n)) := by gcongr
    _ = _ := by ring

end Weight

section Decay

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K]
  [NormedSpace ℝ K]

/-- **Rapid decay from weighted bounds**: if `g = (1 + ‖y‖²)^{−a} h` with `‖Dʲ h‖ ≤ C (1 + ‖y‖)ᴺ`
for `j ≤ n` and `k + 2n + N ≤ 2a`, then `‖y‖ᵏ ‖Dⁿ g y‖ ≤ (∑ᵢ (n choose i) Wᵢ) C`. -/
theorem norm_pow_mul_iteratedFDeriv_le_of_weight {g h : E → K} {a n k N : ℕ}
    (hka : k + 2 * n + N ≤ 2 * a) (hh : ContDiff ℝ ∞ h)
    (hgh : g = fun y => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ)) • h y) {C : ℝ}
    (hC : ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j h y‖ ≤ C * (1 + ‖y‖) ^ N) (y : E) :
    ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g y‖ ≤
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * weightDerivConst a i) * C := by
  have hy := norm_nonneg y
  have hy1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) y)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hψ : ContDiff ℝ ∞ (fun y : E => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ))) := by
    have : (fun y : E => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ))) = fun y => ((1 + ‖y‖ ^ 2) ^ a)⁻¹ :=
      funext fun y => by simp [zpow_neg, zpow_natCast]
    rw [this]
    exact ((contDiff_const.add (contDiff_norm_sq ℝ)).pow a).inv fun y => by positivity
  subst hgh
  have hL := norm_iteratedFDeriv_smul_le hψ hh y (n := n) (by exact_mod_cast le_top)
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (1 + ‖y‖ ^ 2) ^ (-(a : ℤ)) • h y) y‖
      ≤ (1 + ‖y‖) ^ k * ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
          (weightDerivConst a i * (1 + ‖y‖) ^ (2 * i) * ((1 + ‖y‖) ^ (2 * a))⁻¹) *
            (C * (1 + ‖y‖) ^ N) := by
        refine mul_le_mul (pow_le_pow_left₀ hy (by linarith) k) (hL.trans ?_) (norm_nonneg _)
          (by positivity)
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_one_add_norm_sq_zpow_le a i y) (by positivity))
          (hC _ (Nat.sub_le n i) y) (norm_nonneg _)
          (mul_nonneg (by positivity) (by have := weightDerivConst_nonneg a i; positivity))
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * weightDerivConst a i * C := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hW := weightDerivConst_nonneg a i
        have hpow : (1 + ‖y‖) ^ k * (1 + ‖y‖) ^ (2 * i) * (1 + ‖y‖) ^ N ≤
            (1 + ‖y‖) ^ (2 * a) := by
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ hy1 (by omega)
        have hpos : 0 < (1 + ‖y‖) ^ (2 * a) := by positivity
        calc (1 + ‖y‖) ^ k * ((n.choose i : ℝ) * (weightDerivConst a i * (1 + ‖y‖) ^ (2 * i) *
              ((1 + ‖y‖) ^ (2 * a))⁻¹) * (C * (1 + ‖y‖) ^ N))
            = (n.choose i : ℝ) * weightDerivConst a i * C *
              ((1 + ‖y‖) ^ k * (1 + ‖y‖) ^ (2 * i) * (1 + ‖y‖) ^ N * ((1 + ‖y‖) ^ (2 * a))⁻¹) := by
              ring
          _ ≤ (n.choose i : ℝ) * weightDerivConst a i * C * 1 := by
              gcongr
              rw [mul_inv_le_iff₀ hpos, one_mul]
              exact hpow
          _ = _ := mul_one _
    _ = _ := by rw [Finset.sum_mul]

end Decay

end ClassicalAnalysis
