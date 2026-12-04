/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterScePositivePower

/-!
# The plane wave decomposition of the monogenic monomials of negative order

[DDG23, Remark 5.5, p. 16], every `k = j + 1`. The derivatives `∂₀ʲ E` of the Cauchy kernel `E =
x̄/|x|^{n+1}`, the source's `P^{(−k)}` up to normalization, are near every axis point `t₀ ≠ 0` the
generalized CK extensions of `sgn(x₀)^{n+1} ∏_{i<j}(−n − i) x₀^{−n−j}`
(`GeneralizedPower/GeneralizedCKCauchyKernel.lean`, `GeneralizedPower/GeneralizedCKKelvin.lean`), so
the plane wave decomposition of the generalized CK extension of a holomorphic function
(`GeneralizedPower/GeneralizedCKCauchyPlaneWave.lean`) gives

`∏_{i<j}(−n − i) ∫_{S^{n−1}} (x₀ + ⟨x, ω⟩ ω)^{−n−j} dσ(ω) = sgn(t₀)^{n+1} σ(S^{n−1}) ∂₀ʲ E`
(`integral_planeWave_iterate_ckCauchyKernel`),

`(x₀ + ⟨x, ω⟩ ω)^{−n−j}` read as `ψ_ω((x₀ − i⟨x, ω⟩)^{−n−j})`. For `j = 0` this is
`integral_planeWave_ckCauchyKernel`. The same argument gives the plane wave form of the Fueter–Sce
map [DDG23, Theorem 5.3] with `f⁽²ᵐ⁾` itself on the plane waves, for odd `n`,
`γ_m ∫ f⁽²ᵐ⁾(x₀ + ⟨x, ω⟩ ω) dσ(ω) = σ Δᵐ [f(x₀ + x)]`
(`smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate`), the derivatives of an
intrinsic function being real on the real axis (`im_iteratedDeriv_eq_zero_of_intrinsic`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The plane wave decomposition of `P^{(−k)}`** [DDG23, Remark 5.5, p. 16], `k = j + 1`, `n ≥ 1`:
near every axis point `t₀ ≠ 0`,
`∏_{i<j}(−n − i) ∫ ψ_ω((x₀ − i⟨x, ω⟩)^{−n−j}) dσ(ω) = sgn(t₀)^{n+1} σ(S^{n−1}) ∂₀ʲ (x̄/|x|^{n+1})`,
in coordinates. -/
theorem integral_planeWave_iterate_ckCauchyKernel (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (j : ℕ) :
    ∃ ε > 0, ∀ p ∈ axialDomain n (Metric.ball (t₀, 0) ε),
      (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
        ∫ η, 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^
          (-(n : ℤ) - j))) ∂sphereMeasure n =
        (SignType.sign t₀ : ℝ) ^ (n + 1) • (sphereMeasure n).real univ •
          𝔈 ((smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p) := by
  set e : ℝ := (SignType.sign t₀ : ℝ) ^ (n + 1)
  set B : ℝ := ∏ i ∈ Finset.range j, (-(n : ℝ) - i)
  have he : e * e = 1 := by
    rw [← mul_pow]
    rcases lt_or_gt_of_ne ht₀ with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  set c : ℝ := e * B
  set f : ℂ → ℂ := fun z => (c : ℂ) * z ^ (-(n : ℤ) - j)
  have hR : 0 < |t₀| := abs_pos.2 ht₀
  have hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) |t₀|) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs] at hz
      exact lt_irrefl _ hz
    exact ((differentiableAt_zpow.2 (Or.inl hz0)).const_mul _).differentiableWithinAt
  have hiter : ∀ k, deriv^[k] f =
      fun z => (c : ℂ) * deriv^[k] (fun y : ℂ => y ^ (-(n : ℤ) - j)) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deriv_const_mul_field']
  have hre : ∀ k, (iteratedDeriv k f t₀).im = 0 := by
    intro k
    rw [iteratedDeriv_eq_iterate, hiter]
    dsimp only
    rw [iter_deriv_zpow]
    convert Complex.ofReal_im (c * ((∏ i ∈ Finset.range k, (-(n : ℝ) - j - i)) *
      t₀ ^ (-(n : ℤ) - j - k))) using 2
    push_cast
    ring
  obtain ⟨ε₂, hε₂, h₂⟩ := eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel (n := n) hn ht₀ j
  refine ⟨min ε₂ (generalizedCKRadius |t₀|), lt_min hε₂ (generalizedCKRadius_pos hR),
      fun p hp => ?_⟩
  have hp₂ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₂) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpR := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  have hint := integral_planeWave_holomorphic_eq_generalizedCKAnalytic hn hf hre hpR
  -- the axis values of `∂₀ʲ E` are those of `Re f`
  have haxis : (fun s : ℝ => (f s).re • 𝔈 1) =ᶠ[𝓝 p.1]
      deriv^[j] fun s => 𝔈 (ckCauchyKernel n (s, 0)) := by
    have hp1 : |p.1 - t₀| < |t₀| :=
      lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpR
    have hopen : IsOpen {s : ℝ | |s - t₀| < |t₀|} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hp1] with s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_sub, abs_neg] at hs
      exact lt_irrefl _ hs
    have hsign : SignType.sign s = SignType.sign t₀ := by
      rcases lt_or_gt_of_ne ht₀ with h0 | h0
      · have : s < 0 := by
          rw [abs_of_neg h0] at hs
          linarith [le_abs_self (s - t₀)]
        rw [sign_neg h0, sign_neg this]
      · have : 0 < s := by
          rw [abs_of_pos h0] at hs
          linarith [neg_abs_le (s - t₀)]
        rw [sign_pos h0, sign_pos this]
    rw [iterate_deriv_ckCauchyKernel_axis hs0, hsign]
    simp only [f, c, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  rw [generalizedCKAnalytic_congr haxis, ← h₂ hp₂] at hint
  have hsmul : ∀ η : unitSphere n,
      𝔈 (planeWaveHom η (f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) =
        c • 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^
          (-(n : ℤ) - j))) := by
    intro η
    have hc : planeWaveHom η (c : ℂ) = algebraMap ℝ _ c := (planeWaveHom η).commutes c
    simp only [f]
    rw [map_mul, hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  simp_rw [hsmul, integral_smul] at hint
  rw [← hint, smul_smul, show e * c = B by simp only [c]; rw [← mul_assoc, he, one_mul]]

/-! ## The plane wave form of the Fueter–Sce map, directly -/

/-- **The derivatives of an intrinsic holomorphic function are real on the real axis**: for `f`
holomorphic on an open `D` with `f(z̄) = f(z)‾`, `Im f⁽ᵏ⁾(t) = 0` for real `t ∈ D`. -/
theorem im_iteratedDeriv_eq_zero_of_intrinsic {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ D) : (iteratedDeriv k f t).im = 0 := by
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    have h := hint _ ht
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  | succ k ih =>
    rw [iteratedDeriv_succ]
    set G := iteratedDeriv k f
    have hG : DifferentiableAt ℂ G t := by
      have := han.iterated_deriv k
      rw [← iteratedDeriv_eq_iterate] at this
      exact (this _ ht).differentiableAt
    have h1 : HasDerivAt (fun y : ℝ => G y) (deriv G t) t := hG.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => (G y).im) (deriv G t).im t := by
      exact (Complex.imCLM.hasFDerivAt (x := G t)).comp_hasDerivAt t h1
    have hO : IsOpen {y : ℝ | (y : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
    have h3 : HasDerivAt (fun y : ℝ => (G y).im) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds ht) fun y hy => ih hy)
    exact h2.unique h3

/-- **The derivatives of the real restriction**: for `F` holomorphic on an open `D`,
`∂ʲ [Re F|_ℝ](t) = Re F⁽ʲ⁾(t)` at the real points of `D`. -/
theorem iteratedDeriv_re_ofReal {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F D) (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ D) :
    iteratedDeriv k (fun s : ℝ => (F s).re) t = (iteratedDeriv k F t).re := by
  have han : AnalyticOnNhd ℂ F D := hF.analyticOnNhd hD
  have hO : IsOpen {y : ℝ | (y : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hG : DifferentiableAt ℂ (iteratedDeriv k F) t := by
      have := han.iterated_deriv k
      rw [← iteratedDeriv_eq_iterate] at this
      exact (this _ ht).differentiableAt
    have hev : iteratedDeriv k (fun s : ℝ => (F s).re) =ᶠ[𝓝 t]
        fun s : ℝ => (iteratedDeriv k F s).re :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun y hy => ih hy
    rw [hev.deriv_eq]
    exact hG.hasDerivAt.real_of_complex.deriv

/-- **The plane wave form of the Fueter–Sce map** [DDG23, Theorem 5.3, p. 16], `n = 2m + 1`: for
`f` holomorphic on an open `D` with `f(z̄) = f(z)‾`, near every real point `t₀` of `D`,
`γ_m ∫ ψ_ω(f⁽²ᵐ⁾(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) Δᵐ [f(x₀ + x)]`, in coordinates, with
`ψ_ω(f⁽²ᵐ⁾(x₀ − i⟨x, ω⟩)) = f⁽²ᵐ⁾(x₀ + ⟨x, ω⟩ ω)`. -/
theorem smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate (m : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
      fueterSceConst m • ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
        (planeWaveHom η (iteratedDeriv (2 * m) f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I)))
          ∂sphereMeasure (2 * m + 1) =
        (sphereMeasure (2 * m + 1)).real univ • euclideanCliffordCoordinateEquiv (2 * m + 1)
          ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) := by
  set N := 2 * m + 1
  set g := iteratedDeriv (2 * m) f
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  have hg : DifferentiableOn ℂ g (Metric.ball (t₀ : ℂ) R) := by
    have := han.iterated_deriv (2 * m)
    rw [← iteratedDeriv_eq_iterate] at this
    exact fun z hz => (this z (hball hz)).differentiableAt.differentiableWithinAt
  have hre : ∀ k, (iteratedDeriv k g t₀).im = 0 := by
    intro k
    show (iteratedDeriv k (iteratedDeriv (2 * m) f) t₀).im = 0
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact im_iteratedDeriv_eq_zero_of_intrinsic hD hf hint _ ht₀
  obtain ⟨ε₁, hε₁, h₁⟩ := eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD hf
      hint ht₀
  refine ⟨min ε₁ (generalizedCKRadius R), lt_min hε₁ (generalizedCKRadius_pos hR), fun p hp => ?_⟩
  have hp₁ : p ∈ axialDomain N (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpR := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  have hint' := integral_planeWave_holomorphic_eq_generalizedCKAnalytic (n := N) (by omega)
      hg hre hpR
  have hG : generalizedCKAnalytic (fun t : ℝ => (fueterSceConst m * (g t).re) •
      euclideanCliffordCoordinateEquiv N 1) p =
      fueterSceConst m •
        generalizedCKAnalytic (fun s : ℝ => (g s).re • euclideanCliffordCoordinateEquiv N 1) p := by
    rw [← generalizedCKAnalytic_const_smul]
    congr 1
    funext t
    rw [smul_smul]
  have hL := h₁ hp₁
  rw [hL, hG, map_smul, hint', smul_comm]

end CliffordAnalysis
